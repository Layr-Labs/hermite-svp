import RiscvCandidate.Program

/-!
Replay representative inputs through the protected executor:

  lake env lean --run submission-riscv/RiscvCandidate/ProgramSmoke.lean

These are executable regression checks, not the universal submission proof.
The program's successful runs must still receive a complete refinement and
worst-case cycle certificate before a score can be claimed.
-/

open HermiteSVP HermiteSVP.Riscv

private def check {n : Nat} (name : String) (basis : Basis n)
    (fuel : Nat) (expected : List Int) : IO Unit := do
  let result := execute RiscvCandidate.Program.image fuel
    (riscvInitial RiscvCandidate.Program.image basis)
  let output := List.ofFn (riscvOutput (n := n) result.state)
  if result.exit != .success || output != expected then
    throw (IO.userError s!"{name}: {repr result.exit}, output {repr output}")
  IO.println s!"{name}: success, {result.cycles} cycles, output {repr output}"

def main : IO Unit := do
  check "negative input extreme" (n := 1) (fun _ _ => -65535) 20 [-65535]
  check "positive input extreme" (n := 1) (fun _ _ => 65535) 20 [65535]
  check "identity" !![1, 0; 0, 1] 5000 [1, 0]
  check "skew unimodular" !![7, 8; 6, 7] 23000 [0, -1]
  check "positive rounding tie" !![2, 3; 0, 1] 30000 [-1, 1]
  check "negative rounding tie" !![2, -3; 0, 1] 30000 [-1, 1]
