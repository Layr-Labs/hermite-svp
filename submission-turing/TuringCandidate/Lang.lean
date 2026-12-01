import TuringCandidate.Vm

/-!
# A structured language compiled to the register machine

Variables are regions read at index zero. Arrays are regions indexed by a
variable. Labels are allotted by nesting depth, three per level, and jumps use
the nearest matching label in their direction. Procedures are leaf routines
placed after the main code; a call may not occur inside a procedure.
-/

namespace HermiteSVP.Candidate

inductive Cond
  | nz (x : ℕ)
  | neg (x : ℕ)
  deriving DecidableEq, Repr

inductive Stmt
  | skip
  | assign (x y : ℕ)
  | const1 (x : ℕ)
  | add (x y z : ℕ)
  | sub (x y z : ℕ)
  | half (x y : ℕ)
  | get (x r y : ℕ)
  | put (r y z : ℕ)
  | inp (x : ℕ)
  | out (x : ℕ)
  | seq (a b : Stmt)
  | ite (c : Cond) (a b : Stmt)
  | while (c : Cond) (body : Stmt)
  | call (p : ℕ)
  deriving Repr

infixr:60 (name := stmtSeq) " ;; " => Stmt.seq

/-- Entry label of procedure `p`. -/
def procLabel (p : ℕ) : ℕ := 70 + p

/-- Code for a statement at nesting depth `d`. -/
def compile : Stmt → ℕ → List Instr
  | .skip, _ => []
  | .assign x y, _ => [⟨.load, y⟩, ⟨.store, x⟩]
  | .const1 x, _ => [⟨.one, 0⟩, ⟨.store, x⟩]
  | .add x y z, _ => [⟨.load, y⟩, ⟨.add, z⟩, ⟨.store, x⟩]
  | .sub x y z, _ => [⟨.load, y⟩, ⟨.sub, z⟩, ⟨.store, x⟩]
  | .half x y, _ => [⟨.load, y⟩, ⟨.half, 0⟩, ⟨.store, x⟩]
  | .get x r y, _ => [⟨.load, y⟩, ⟨.get, r⟩, ⟨.store, x⟩]
  | .put r y z, _ => [⟨.load, y⟩, ⟨.store, idxReg⟩, ⟨.load, z⟩, ⟨.put, r⟩]
  | .inp x, _ => [⟨.insym, 0⟩, ⟨.store, x⟩]
  | .out x, _ => [⟨.load, x⟩, ⟨.outsym, 0⟩]
  | .seq a b, d => compile a d ++ compile b d
  | .ite (.nz x) a b, d =>
    [⟨.load, x⟩, ⟨.jz, 3 * d⟩] ++ compile a (d + 1) ++ [⟨.jmpf, 3 * d + 1⟩, ⟨.label, 3 * d⟩] ++
      compile b (d + 1) ++ [⟨.label, 3 * d + 1⟩]
  | .ite (.neg x) a b, d =>
    [⟨.load, x⟩, ⟨.jneg, 3 * d⟩] ++ compile b (d + 1) ++ [⟨.jmpf, 3 * d + 1⟩, ⟨.label, 3 * d⟩] ++
      compile a (d + 1) ++ [⟨.label, 3 * d + 1⟩]
  | .while (.nz x) body, d =>
    [⟨.label, 3 * d⟩, ⟨.load, x⟩, ⟨.jz, 3 * d + 1⟩] ++ compile body (d + 1) ++
      [⟨.jmpb, 3 * d⟩, ⟨.label, 3 * d + 1⟩]
  | .while (.neg x) body, d =>
    [⟨.label, 3 * d⟩, ⟨.load, x⟩, ⟨.jneg, 3 * d + 2⟩, ⟨.jmpf, 3 * d + 1⟩, ⟨.label, 3 * d + 2⟩] ++
      compile body (d + 1) ++ [⟨.jmpb, 3 * d⟩, ⟨.label, 3 * d + 1⟩]
  | .call p, _ => [⟨.call, procLabel p⟩]

/-- Code of procedure number `p`. -/
def compileProc (p : ℕ) (body : Stmt) : List Instr :=
  [⟨.label, procLabel p⟩] ++ compile body 0 ++ [⟨.ret, 0⟩]

/-- Procedures `p, p+1, …` laid out one after another. -/
def compileProcs : ℕ → List Stmt → List Instr
  | _, [] => []
  | p, body :: rest => compileProc p body ++ compileProcs (p + 1) rest

/-- A whole program: the main statement, `halt`, then the procedures. -/
def compileProgram (main : Stmt) (procs : List Stmt) : List Instr :=
  compile main 0 ++ [⟨.halt, 0⟩] ++ compileProcs 0 procs

end HermiteSVP.Candidate
