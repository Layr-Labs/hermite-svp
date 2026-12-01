import TuringCandidate.Lang

/-!
# Big-step semantics of the structured language

`Exec procs s σ σ' t` : statement `s` takes memory `σ` to `σ'`, and its compiled
code runs exactly `t` register-machine instructions. A loop's entry label is
charged at loop exit.
-/

namespace HermiteSVP.Candidate

structure LState where
  mem : ℕ → ℤ → ℤ
  inp : List Bool
  out : List Bool

/-- A variable is cell zero of its region. -/
def LState.get (s : LState) (x : ℕ) : ℤ := s.mem x 0

def LState.set (s : LState) (r : ℕ) (i v : ℤ) : LState :=
  { s with mem := fun r' i' => if r' = r ∧ i' = i then v else s.mem r' i' }

def Cond.holds : Cond → LState → Prop
  | .nz x, s => s.get x ≠ 0
  | .neg x, s => s.get x < 0

instance (c : Cond) (s : LState) : Decidable (c.holds s) := by
  cases c <;> unfold Cond.holds <;> infer_instance

/-- Instructions executed by a failing loop test, plus the entry label. -/
def Cond.exitCost : Cond → ℕ
  | .nz _ => 3
  | .neg _ => 4

inductive Exec (procs : List Stmt) : Stmt → LState → LState → ℕ → Prop
  | skip (s : LState) : Exec procs .skip s s 0
  | assign (s : LState) (x y : ℕ) : Exec procs (.assign x y) s (s.set x 0 (s.get y)) 2
  | const1 (s : LState) (x : ℕ) : Exec procs (.const1 x) s (s.set x 0 1) 2
  | add (s : LState) (x y z : ℕ) : Exec procs (.add x y z) s (s.set x 0 (s.get y + s.get z)) 3
  | sub (s : LState) (x y z : ℕ) : Exec procs (.sub x y z) s (s.set x 0 (s.get y - s.get z)) 3
  | half (s : LState) (x y : ℕ) : Exec procs (.half x y) s (s.set x 0 (s.get y / 2)) 3
  | get (s : LState) (x r y : ℕ) : Exec procs (.get x r y) s (s.set x 0 (s.mem r (s.get y))) 3
  | put (s : LState) (r y z : ℕ) :
      Exec procs (.put r y z) s
        ((s.set idxReg 0 (s.get y)).set r (s.get y) ((s.set idxReg 0 (s.get y)).get z)) 4
  | inp (s : LState) (x : ℕ) (b : Bool) (rest : List Bool) (h : s.inp = b :: rest) :
      Exec procs (.inp x) s (({ s with inp := rest } : LState).set x 0 (if b then 1 else 0)) 2
  | out (s : LState) (x : ℕ) :
      Exec procs (.out x) s { s with out := s.out ++ [decide (s.get x ≠ 0)] } 2
  | seq {a b : Stmt} {s s₁ s₂ : LState} {t₁ t₂ : ℕ} :
      Exec procs a s s₁ t₁ → Exec procs b s₁ s₂ t₂ → Exec procs (.seq a b) s s₂ (t₁ + t₂)
  | ite_true {c : Cond} {a b : Stmt} {s s' : LState} {t : ℕ} :
      c.holds s → Exec procs a s s' t → Exec procs (.ite c a b) s s' (t + 3)
  | ite_false {c : Cond} {a b : Stmt} {s s' : LState} {t : ℕ} :
      ¬ c.holds s → Exec procs b s s' t → Exec procs (.ite c a b) s s' (t + 3)
  | while_done {c : Cond} {body : Stmt} {s : LState} :
      ¬ c.holds s → Exec procs (.while c body) s s c.exitCost
  | while_step {c : Cond} {body : Stmt} {s s₁ s₂ : LState} {t₁ t₂ : ℕ} :
      c.holds s → Exec procs body s s₁ t₁ → Exec procs (.while c body) s₁ s₂ t₂ →
      Exec procs (.while c body) s s₂ (t₁ + t₂ + 3)
  | call {p : ℕ} {body : Stmt} {s s' : LState} {t : ℕ} :
      procs[p]? = some body → Exec procs body s s' t → Exec procs (.call p) s s' (t + 2)

/-- Initial memory: all cells zero, the input symbols pending. -/
def linit (inp : List Bool) : LState :=
  { mem := fun _ _ => 0, inp := inp, out := [] }

/-- The register machine's memory, input and output match a language state. -/
def Agrees (v : VState) (s : LState) : Prop :=
  (∀ r i, lookup v.log r i = s.mem r i) ∧ v.inp = s.inp ∧ v.out = s.out

end HermiteSVP.Candidate
