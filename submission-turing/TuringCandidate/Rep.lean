import Challenge
import TuringCandidate.Interp
import TuringCandidate.MicroCompile

/-!
# How the tapes represent a register-machine state

`RepAt prog s τ P c off` : the tapes `τ` hold the register-machine state `s`,
with the program text starting at cell `P` of tape 0, `c` input symbols already
consumed, and the head of tape 0 displaced by `off` cells from the start of the
current instruction (`off = 0` between instructions, `off = 3` after decoding).
-/

namespace HermiteSVP.Candidate

open HermiteSVP

/-- Cells `a, a+1, …` spell `l`. -/
def Seg (τ : ℤ → Symbol) (a : ℤ) (l : List Symbol) : Prop :=
  ∀ i (h : i < l.length), τ (a + i) = l[i]

/-- Cells `a, a-1, …` spell `l`. -/
def SegL (τ : ℤ → Symbol) (a : ℤ) (l : List Symbol) : Prop :=
  ∀ i (h : i < l.length), τ (a - i) = l[i]

def boolSym (b : Bool) : Symbol := if b then .one else .zero

def symBool : Symbol → Bool
  | .one => true
  | _ => false

/-- The entry every log starts with on tape: cell `(0, 0)` holds zero. -/
def dummyEntry : Entry := ⟨0, 0, 0⟩

/-- The log as written on tape 2 from cell 1: oldest entry first, after the dummy. -/
def logCells (log : List Entry) : List Symbol :=
  encodeEntry dummyEntry ++ log.reverse.flatMap encodeEntry

/-- The program text; during a call the first symbol of the calling
instruction (number `r - 1`, where `r` is the return address) is blanked. -/
def textCells (prog : List Instr) : Option ℕ → List Symbol
  | none => encodeText prog
  | some r => (encodeText prog).set (7 * (r - 1)) .blank

structure RepAt (prog : List Instr) (s : VState) (τ : Tapes) (P : ℤ) (c : ℕ) (off : ℤ) : Prop where
  text : Seg (τ.tapes 0) P (textCells prog s.ret)
  head0 : τ.heads 0 = P + 7 * s.pc + off
  out : Seg (τ.tapes 1) 0 (s.out.map boolSym)
  outEnd : ∀ p : ℤ, (s.out.length : ℤ) ≤ p → τ.tapes 1 p = .blank
  gap : τ.tapes 1 (-1) = .blank
  acc : SegL (τ.tapes 1) (-2) (canon s.acc)
  accEnd : ∀ p : ℤ, p < -1 - ((canon s.acc).length : ℤ) → τ.tapes 1 p = .blank
  head1 : τ.heads 1 = -2
  zero2 : τ.tapes 2 0 = .blank
  neg2 : τ.tapes 2 (-1) = .blank
  consumed : ∀ p : ℤ, -1 - (c : ℤ) ≤ p → p ≤ -2 → τ.tapes 2 p = .blank
  inp : SegL (τ.tapes 2) (-2 - (c : ℤ)) (s.inp.map boolSym)
  inpEnd : ∀ p : ℤ, p < -1 - (c : ℤ) - (s.inp.length : ℤ) → τ.tapes 2 p = .blank
  log : Seg (τ.tapes 2) 1 (logCells s.log)
  logEnd : ∀ p : ℤ, 1 + ((logCells s.log).length : ℤ) ≤ p → τ.tapes 2 p = .blank
  head2 : τ.heads 2 = 1 + ((logCells s.log).length : ℤ)

/-- Number of tape cells in use: what one instruction may have to traverse. -/
def extent (prog : List Instr) (s : VState) (c : ℕ) : ℕ :=
  7 * prog.length + (canon s.acc).length + s.out.length + c + s.inp.length +
    (logCells s.log).length + 16

/-- The machine's initial tapes for an input symbol string. -/
def inputTapes (inp : List Symbol) : Tapes where
  heads := fun _ => 0
  tapes := fun k => if k = 0 then tapeOf inp else fun _ => .blank

/-- The tapes are in the state the challenge calls successful for `out`:
tape 1 is exactly the output from cell 0, blank elsewhere. -/
def FinalTapes (τ : Tapes) (out : List Bool) : Prop :=
  τ.tapes 1 = tapeOf (out.map boolSym)

end HermiteSVP.Candidate
