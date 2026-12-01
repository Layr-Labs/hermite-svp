import Mathlib

/-!
# The register machine interpreted by the submitted Turing machine

A tiny accumulator machine. Memory is addressed by pairs `(region, index)` with
a small region number and `index : ℤ`; it is stored as an append-only log, newest entry
first. Unbound cells read as zero.
-/

namespace HermiteSVP.Candidate

inductive Op
  | load | store | add | sub | get | put | half | one
  | jz | jneg | jmpf | jmpb | label | insym | outsym | halt | call | ret
  deriving DecidableEq, Repr

structure Instr where
  op : Op
  arg : ℕ
  deriving DecidableEq, Repr

structure Entry where
  val : ℤ
  reg : ℕ
  idx : ℤ
  deriving DecidableEq, Repr

/-- Value of cell `(r, i)`: the newest matching entry, or zero. -/
def lookup : List Entry → ℕ → ℤ → ℤ
  | [], _, _ => 0
  | e :: es, r, i => if e.reg = r ∧ e.idx = i then e.val else lookup es r i

structure VState where
  pc : ℕ
  acc : ℤ
  log : List Entry
  inp : List Bool
  out : List Bool
  /-- Return address of the one active leaf call, if any. A `ret` only returns
  backwards (to an address not after itself). -/
  ret : Option ℕ
  deriving Repr

/-- Index just after the first `label l` strictly after position `pc`. -/
def fwdTarget (prog : List Instr) (pc l : ℕ) : Option ℕ :=
  ((List.range prog.length).find? fun j => pc < j ∧ prog[j]? = some ⟨.label, l⟩).map (· + 1)

/-- Index just after the last `label l` strictly before position `pc`. -/
def bwdTarget (prog : List Instr) (pc l : ℕ) : Option ℕ :=
  ((List.range pc).reverse.find? fun j => prog[j]? = some ⟨.label, l⟩).map (· + 1)

/-- The index register used by `put`. -/
def idxReg : ℕ := 0

/-- One instruction. `none` when halted or stuck. -/
def vstep (prog : List Instr) (s : VState) : Option VState :=
  match prog[s.pc]? with
  | none => none
  | some ⟨op, a⟩ =>
    match op with
    | .load => some { s with pc := s.pc + 1, acc := lookup s.log a 0 }
    | .store => some { s with pc := s.pc + 1, log := ⟨s.acc, a, 0⟩ :: s.log }
    | .add => some { s with pc := s.pc + 1, acc := s.acc + lookup s.log a 0 }
    | .sub => some { s with pc := s.pc + 1, acc := s.acc - lookup s.log a 0 }
    | .get => some { s with pc := s.pc + 1, acc := lookup s.log a s.acc }
    | .put =>
      some { s with pc := s.pc + 1, acc := lookup s.log idxReg 0,
                    log := ⟨s.acc, a, lookup s.log idxReg 0⟩ :: s.log }
    | .half => some { s with pc := s.pc + 1, acc := s.acc / 2 }
    | .one => some { s with pc := s.pc + 1, acc := 1 }
    | .jz =>
      if s.acc = 0 then (fwdTarget prog s.pc a).map fun t => { s with pc := t }
      else some { s with pc := s.pc + 1 }
    | .jneg =>
      if s.acc < 0 then (fwdTarget prog s.pc a).map fun t => { s with pc := t }
      else some { s with pc := s.pc + 1 }
    | .jmpf => (fwdTarget prog s.pc a).map fun t => { s with pc := t }
    | .jmpb => (bwdTarget prog s.pc a).map fun t => { s with pc := t }
    | .label => some { s with pc := s.pc + 1 }
    | .insym =>
      match s.inp with
      | [] => none
      | b :: rest => some { s with pc := s.pc + 1, acc := if b then 1 else 0, inp := rest }
    | .outsym => some { s with pc := s.pc + 1, out := s.out ++ [decide (s.acc ≠ 0)] }
    | .halt => none
    | .call =>
      match s.ret with
      | some _ => none
      | none => (fwdTarget prog s.pc a).map fun t => { s with pc := t, ret := some (s.pc + 1) }
    | .ret =>
      match s.ret with
      | none => none
      | some t => if t ≤ s.pc then some { s with pc := t, ret := none } else none

/-- The machine sits on a `halt` instruction. -/
def VHalted (prog : List Instr) (s : VState) : Prop :=
  ∃ a, prog[s.pc]? = some ⟨.halt, a⟩

/-- `s` reaches `s'` in exactly `t` instructions. -/
def VRuns (prog : List Instr) : ℕ → VState → VState → Prop
  | 0, s, s' => s = s'
  | t + 1, s, s' => ∃ m, vstep prog s = some m ∧ VRuns prog t m s'

def vinit (inp : List Bool) : VState :=
  { pc := 0, acc := 0, log := [], inp := inp, out := [], ret := none }

end HermiteSVP.Candidate
