import Machine
import Mathlib

/-!
# Structured microcode for the three-tape machine

A small structured language whose programs compile to transition tables.
Every construct costs whole machine steps: `act` is one transition, the tests
of `ite` and `while` are one (non-moving, non-writing) transition each, and
`auto` embeds a finite automaton directly.
-/

namespace HermiteSVP.Candidate

open HermiteSVP

/-- The three scanned symbols (tapes 0, 1, 2). -/
structure Sym3 where
  a : Symbol
  b : Symbol
  c : Symbol
  deriving DecidableEq, Repr

/-- What one transition does to the three tapes. -/
structure Act where
  w0 : Symbol
  w1 : Symbol
  w2 : Symbol
  m0 : Move
  m1 : Move
  m2 : Move
  deriving DecidableEq, Repr

/-- Write the scanned symbols back and do not move. -/
def Act.noop (s : Sym3) : Act := ⟨s.a, s.b, s.c, .stay, .stay, .stay⟩

inductive MStmt
  | act (f : Sym3 → Act)
  | seq (a b : MStmt)
  | ite (p : Sym3 → Bool) (a b : MStmt)
  | while (p : Sym3 → Bool) (body : MStmt)
  | auto (k : ℕ) (δ : ℕ → Sym3 → Act × Option ℕ)

infixr:60 (name := mstmtSeq) " ;; " => MStmt.seq

/-- Number of control states used. -/
def MStmt.size : MStmt → ℕ
  | .act _ => 1
  | .seq a b => a.size + b.size
  | .ite _ a b => 1 + a.size + b.size
  | .while _ b => 1 + b.size
  | .auto k _ => k

/-! ## Compilation to a packed transition table -/

def symCode : Symbol → ℕ
  | .blank => 0
  | .zero => 1
  | .one => 2

def moveCode : Move → ℕ
  | .left => 0
  | .stay => 1
  | .right => 2

def codeSym : ℕ → Symbol
  | 0 => .blank
  | 1 => .zero
  | _ => .one

/-- The scanned triple with rule index `9*s₀ + 3*s₁ + s₂`. -/
def tripleOf (i : ℕ) : Sym3 := ⟨codeSym (i / 9), codeSym (i / 3 % 3), codeSym (i % 3)⟩

/-- Same packing as the verifier's artifact generator. -/
def packRule (r : Act × Option ℕ) : ℕ :=
  (match r.2 with | none => 0 | some q => q + 1) +
    4097 * ((symCode r.1.w0 + 3 * symCode r.1.w1 + 9 * symCode r.1.w2) +
      27 * (moveCode r.1.m0 + 3 * moveCode r.1.m1 + 9 * moveCode r.1.m2))

/-- One control state: its 27 packed rules. -/
def packState (g : Sym3 → Act × Option ℕ) : List ℕ :=
  (List.range 27).map fun i => packRule (g (tripleOf i))

/-- States of `s`, placed at `base`, continuing at `cont` (`none` halts). -/
def compileM : MStmt → ℕ → Option ℕ → List (Sym3 → Act × Option ℕ)
  | .act f, _, cont => [fun tr => (f tr, cont)]
  | .seq a b, base, cont =>
    compileM a base (some (base + a.size)) ++ compileM b (base + a.size) cont
  | .ite p a b, base, cont =>
    (fun tr => (Act.noop tr, some (if p tr then base + 1 else base + 1 + a.size))) ::
      (compileM a (base + 1) cont ++ compileM b (base + 1 + a.size) cont)
  | .while p body, base, cont =>
    (fun tr => (Act.noop tr, if p tr then some (base + 1) else cont)) ::
      compileM body (base + 1) (some base)
  | .auto k δ, base, cont =>
    (List.range k).map fun q tr =>
      ((δ q tr).1, match (δ q tr).2 with | none => cont | some q' => some (base + q'))

/-- The packed table of a whole microprogram. -/
def packedTable (s : MStmt) : List ℕ :=
  (compileM s 0 none).flatMap packState

def codeMove : ℕ → Move
  | 0 => .left
  | 1 => .stay
  | _ => .right

/-- Same decoding as the verifier's generated artifact module. -/
def unpackRule (packed : ℕ) : Rule where
  next := if packed % 4097 = 0 then none else some (packed % 4097 - 1)
  write := fun index => codeSym ((packed / 4097 / 3 ^ index.val) % 3)
  move := fun index => codeMove ((packed / (4097 * 27) / 3 ^ index.val) % 3)

/-- The machine program of a microprogram. -/
def tableProgram (s : MStmt) : Program :=
  (packedTable s).map unpackRule

/-! ## Semantics -/

/-- Heads and tape contents (a configuration without its control state). -/
structure Tapes where
  heads : Fin 3 → ℤ
  tapes : Fin 3 → ℤ → Symbol

def Tapes.scan (τ : Tapes) : Sym3 :=
  ⟨τ.tapes 0 (τ.heads 0), τ.tapes 1 (τ.heads 1), τ.tapes 2 (τ.heads 2)⟩

def Act.write (a : Act) : Fin 3 → Symbol
  | 0 => a.w0
  | 1 => a.w1
  | 2 => a.w2

def Act.move (a : Act) : Fin 3 → Move
  | 0 => a.m0
  | 1 => a.m1
  | 2 => a.m2

def Tapes.apply (τ : Tapes) (a : Act) : Tapes where
  heads := fun k => τ.heads k + (a.move k).offset
  tapes := fun k pos => if pos = τ.heads k then a.write k else τ.tapes k pos

/-- Runs of an embedded automaton from state `q`. -/
inductive AutoRun (k : ℕ) (δ : ℕ → Sym3 → Act × Option ℕ) : ℕ → Tapes → Tapes → ℕ → Prop
  | exit {q : ℕ} {τ : Tapes} : q < k → (δ q τ.scan).2 = none →
      AutoRun k δ q τ (τ.apply (δ q τ.scan).1) 1
  | step {q q' : ℕ} {τ τ' : Tapes} {t : ℕ} : q < k → (δ q τ.scan).2 = some q' →
      AutoRun k δ q' (τ.apply (δ q τ.scan).1) τ' t → AutoRun k δ q τ τ' (t + 1)

/-- `MExec s τ τ' t`: microprogram `s` takes `τ` to `τ'` in exactly `t` steps. -/
inductive MExec : MStmt → Tapes → Tapes → ℕ → Prop
  | act (f : Sym3 → Act) (τ : Tapes) : MExec (.act f) τ (τ.apply (f τ.scan)) 1
  | seq {a b : MStmt} {τ τ₁ τ₂ : Tapes} {t₁ t₂ : ℕ} :
      MExec a τ τ₁ t₁ → MExec b τ₁ τ₂ t₂ → MExec (.seq a b) τ τ₂ (t₁ + t₂)
  | ite_true {p : Sym3 → Bool} {a b : MStmt} {τ τ' : Tapes} {t : ℕ} :
      p τ.scan = true → MExec a τ τ' t → MExec (.ite p a b) τ τ' (t + 1)
  | ite_false {p : Sym3 → Bool} {a b : MStmt} {τ τ' : Tapes} {t : ℕ} :
      p τ.scan = false → MExec b τ τ' t → MExec (.ite p a b) τ τ' (t + 1)
  | while_done {p : Sym3 → Bool} {body : MStmt} {τ : Tapes} :
      p τ.scan = false → MExec (.while p body) τ τ 1
  | while_step {p : Sym3 → Bool} {body : MStmt} {τ τ₁ τ₂ : Tapes} {t₁ t₂ : ℕ} :
      p τ.scan = true → MExec body τ τ₁ t₁ → MExec (.while p body) τ₁ τ₂ t₂ →
      MExec (.while p body) τ τ₂ (t₁ + t₂ + 1)
  | auto {k : ℕ} {δ : ℕ → Sym3 → Act × Option ℕ} {τ τ' : Tapes} {t : ℕ} :
      AutoRun k δ 0 τ τ' t → MExec (.auto k δ) τ τ' t

/-- Every automaton transition stays inside the automaton. -/
def MStmt.Closed : MStmt → Prop
  | .act _ => True
  | .seq a b => a.Closed ∧ b.Closed
  | .ite _ a b => a.Closed ∧ b.Closed
  | .while _ b => b.Closed
  | .auto k δ => 0 < k ∧ ∀ q < k, ∀ tr q', (δ q tr).2 = some q' → q' < k

/-- The configuration with the given control state. -/
def Tapes.config (τ : Tapes) (c : Control) : Configuration :=
  { control := c, heads := τ.heads, tapes := τ.tapes }

end HermiteSVP.Candidate
