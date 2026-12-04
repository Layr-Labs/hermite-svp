import RiscvCandidate.LimbRowCorrectness

namespace HermiteSVP.RiscvCandidate

open Riscv RiscvZkvm.Rv64

theorem limbAddress_offset (pointer : BitVec 64) (first second : Nat) :
    pointer + BitVec.ofNat 64 (8 * first) + BitVec.ofNat 64 (8 * second) =
      pointer + BitVec.ofNat 64 (8 * (first + second)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

theorem limbAddress_next (pointer : BitVec 64) (count : Nat) :
    pointer + 8 + BitVec.ofNat 64 (8 * count) =
      pointer + BitVec.ofNat 64 (8 * (count + 1)) :=
  limb_pointer_succ pointer count

theorem limbMemoryValue_append (state : State) (pointer : BitVec 64) (first second : Nat) :
    limbMemoryValue state pointer (first + second) =
      limbMemoryValue state pointer first +
        limbBase ^ first * limbMemoryValue state
          (pointer + BitVec.ofNat 64 (8 * first)) second := by
  induction first generalizing pointer with
  | zero => simp [limbMemoryValue]
  | succ first ih =>
    rw [Nat.succ_add, limbMemoryValue, limbMemoryValue, ih, limbAddress_next]
    rw [Nat.pow_succ]
    ring

theorem limbMemoryValue_zero (state : State) (pointer : BitVec 64) (count : Nat)
    (cells : ∀ i < count, state.getMem (pointer + BitVec.ofNat 64 (8 * i)) = 0) :
    limbMemoryValue state pointer count = 0 := by
  induction count generalizing pointer with
  | zero => rfl
  | succ count ih =>
    have first : (state.getMem pointer).toNat = 0 := by
      have cell := cells 0 (by omega)
      simp only [Nat.mul_zero, BitVec.add_zero] at cell
      rw [cell]
      rfl
    rw [limbMemoryValue, first, ih (pointer + 8) (fun i hi => by
      rw [limbAddress_next]
      exact cells (i + 1) (by omega))]
    omega

theorem limbMemoryValue_bound (state : State) (pointer : BitVec 64) (count : Nat)
    (cells : ∀ i < count, (state.getMem (pointer + BitVec.ofNat 64 (8 * i))).toNat < limbBase) :
    limbMemoryValue state pointer count < limbBase ^ count := by
  induction count generalizing pointer with
  | zero => simp [limbMemoryValue]
  | succ count ih =>
    have first : (state.getMem pointer).toNat < limbBase := by
      simpa using cells 0 (by omega)
    have rest := ih (pointer + 8) (fun i hi => by
      rw [limbAddress_next]
      exact cells (i + 1) (by omega))
    rw [limbMemoryValue, Nat.pow_succ]
    nlinarith [show 0 < limbBase by decide]

/-- Updating one contiguous slice changes the whole represented integer by its
place value. Prefix and suffix equality are explicit, so this also applies to
machine-memory updates with a proved frame. -/
theorem limbMemoryValue_slice (before after : State) (pointer : BitVec 64)
    (prefixCount width suffix increment : Nat)
    (prefixFrame : limbMemoryValue after pointer prefixCount = limbMemoryValue before pointer prefixCount)
    (suffixFrame :
      limbMemoryValue after (pointer + BitVec.ofNat 64 (8 * (prefixCount + width))) suffix =
        limbMemoryValue before (pointer + BitVec.ofNat 64 (8 * (prefixCount + width))) suffix)
    (slice :
      limbMemoryValue after (pointer + BitVec.ofNat 64 (8 * prefixCount)) width =
        limbMemoryValue before (pointer + BitVec.ofNat 64 (8 * prefixCount)) width + increment) :
    limbMemoryValue after pointer (prefixCount + width + suffix) =
      limbMemoryValue before pointer (prefixCount + width + suffix) + limbBase ^ prefixCount * increment := by
  rw [Nat.add_assoc, limbMemoryValue_append after pointer prefixCount,
    limbMemoryValue_append before pointer prefixCount,
    limbMemoryValue_append after _ width, limbMemoryValue_append before _ width,
    limbAddress_offset, prefixFrame, suffixFrame, slice]
  ring

end HermiteSVP.RiscvCandidate
