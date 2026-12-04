import RiscvCandidate.Execution
namespace HermiteSVP.RiscvCandidate
open Riscv RiscvZkvm.Rv64

/-- Compose a counted loop while carrying its invariant to the exit. -/
theorem runs_counted_loop (image : Image) (step : State → State)
    (iterate : Nat → State → State) (zero : ∀ s, iterate 0 s = s)
    (succ : ∀ n s, iterate (n + 1) s = iterate n (step s))
    (steps cycles : Nat) (ready : Nat → State → Prop)
    (one : ∀ n s, ready (n + 1) s →
      Runs image s (step s) steps cycles ∧ ready n (step s))
    (count : Nat) (state : State) (initial : ready count state) :
    Runs image state (iterate count state) (steps * count) (cycles * count) ∧
      ready 0 (iterate count state) := by
  induction count generalizing state with
  | zero => simpa only [zero, Nat.mul_zero] using And.intro (Runs.zero image state) initial
  | succ count ih =>
    obtain ⟨first, next⟩ := one count state initial
    obtain ⟨rest, done⟩ := ih (step state) next
    refine ⟨?_, ?_⟩
    · rw [succ]
      simpa only [Nat.mul_succ, Nat.add_comm] using @Runs.thenDo image state (step state) (iterate count (step state)) steps cycles (steps * count) (cycles * count) first rest
    · simpa only [succ] using done
theorem counted_loop_pointer (step : State → State)
    (iterate : Nat → State → State) (zero : ∀ s, iterate 0 s = s)
    (succ : ∀ n s, iterate (n + 1) s = iterate n (step s))
    (get : State → BitVec 64) (stride : Nat)
    (advance : ∀ s, get (step s) = get s + BitVec.ofNat 64 stride)
    (count : Nat) (state : State) :
    get (iterate count state) = get state + BitVec.ofNat 64 (stride * count) := by
  induction count generalizing state with
  | zero => simp [zero]
  | succ count ih =>
    rw [succ, ih, advance, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    simp [Nat.mul_succ, Nat.add_comm]

end HermiteSVP.RiscvCandidate
