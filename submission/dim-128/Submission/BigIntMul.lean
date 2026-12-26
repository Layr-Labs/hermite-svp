import Submission.BigIntLeaf2

/-!
# Shared Multi-Limb Multiplication & Frame Helpers

Defines `IsCalleeSaved`, `MemExcept`, `InRange`, `HdrOk`, and pure `getU` limb-update helpers
used by `BigIntMulS` (`5×5` register-held Baugh–Wooley `bi_mul_s`) and all higher FP modules.
-/

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Callee-saved registers preserved by every non-leaf `bi_*` routine: `ra, s0..s11`. -/
def IsCalleeSaved (r : Reg) : Prop :=
  r = .x1 ∨ r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨
  r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27

/-- Generalized memory frame: agrees between `s` and `s'` outside predicate `P`. -/
def MemExcept (s s' : State) (P : Nat → Prop) : Prop :=
  ∀ a : Nat, a < 2 ^ 64 → ¬P a → rdW s' a = rdW s a

theorem MemExcept.refl (s : State) (P : Nat → Prop) : MemExcept s s P := fun _ _ _ => rfl

theorem MemExcept.of_mem_eq {s s' : State} (h : s'.mem = s.mem) (P : Nat → Prop) :
    MemExcept s s' P := fun a _ _ => by simp [rdW, MachineState.getMem, h]

theorem MemExcept.of_memOnlyIn {s s' : State} {lo hi : Nat} {P : Nat → Prop}
    (h : MemOnlyIn s s' lo hi) (hsub : ∀ a, lo ≤ a → a < hi → P a) : MemExcept s s' P :=
  fun a ha hnot => h a ha (by by_contra h' ; push Not at h'; exact hnot (hsub a h'.1 h'.2))

theorem MemExcept.trans {s0 s1 s2 : State} {P : Nat → Prop}
    (h1 : MemExcept s0 s1 P) (h2 : MemExcept s1 s2 P) : MemExcept s0 s2 P :=
  fun a ha hnot => (h2 a ha hnot).trans (h1 a ha hnot)

theorem MemExcept.mono {s s' : State} {P Q : Nat → Prop}
    (h : MemExcept s s' P) (hsub : ∀ a, P a → Q a) : MemExcept s s' Q :=
  fun a ha hnot => h a ha (fun hp => hnot (hsub a hp))

theorem MemExcept.getU_eq {s s' : State} {P : Nat → Prop} {ptr L : Nat}
    (h : MemExcept s s' P) (hptr : ptr + 8 * L ≤ 2 ^ 64)
    (hdisj : ∀ j, j < L → ¬P (ptr + 8 * j)) : getU s' ptr L = getU s ptr L :=
  getU_congr fun j hj => h (ptr + 8 * j) (by omega) (hdisj j hj)

theorem MemExcept.getS_eq {s s' : State} {P : Nat → Prop} {ptr L : Nat}
    (h : MemExcept s s' P) (hptr : ptr + 8 * L ≤ 2 ^ 64)
    (hdisj : ∀ j, j < L → ¬P (ptr + 8 * j)) : getS s' ptr L = getS s ptr L := by
  unfold getS; rw [h.getU_eq hptr hdisj]

/-- Common globals frame for `Gen` routines (`sb`, `temps_base`, `stride_d`). -/
def InRange (a lo hi : Nat) : Prop := lo ≤ a ∧ a < hi

/-- `sb` header is writable (32 doublewords = 256 bytes). -/
abbrev HdrOk (regions : MemoryRegions) (sb : Nat) : Prop :=
  BufOk regions sb 32 true

theorem bv64_slli1 {n : Nat} (hn : n < 2 ^ 63) :
    BitVec.ofNat 64 n <<< (1 : BitVec 6).toNat = BitVec.ofNat 64 (2 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (1 : BitVec 6).toNat = 1 by decide, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem bv64_srli63_msb (w : BitVec 64) :
    w >>> (63 : BitVec 6).toNat = (if w.toNat < 2 ^ 63 then 0#64 else 1#64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, show (63 : BitVec 6).toNat = 63 by decide, Nat.shiftRight_eq_div_pow]
  have hw := w.isLt
  split_ifs with h <;> (norm_num; omega)

/-- Helper: `getU` of `dst` updated at limb `k` (`k < M`) increases by `(w_new - w_old) * 2^(64*k)`. -/
theorem getU_update_limb {s s' : State} {dst M k : Nat} (hk : k < M)
    (hother : ∀ j, j < M → j ≠ k → rdW s' (dst + 8 * j) = rdW s (dst + 8 * j)) :
    getU s' dst M + (rdW s (dst + 8 * k)).toNat * 2 ^ (64 * k) =
      getU s dst M + (rdW s' (dst + 8 * k)).toNat * 2 ^ (64 * k) := by
  unfold getU
  have hmem : k ∈ Finset.range M := Finset.mem_range.mpr hk
  rw [← Finset.add_sum_erase (Finset.range M) (fun i => (rdW s' (dst + 8 * i)).toNat * 2 ^ (64 * i)) hmem,
      ← Finset.add_sum_erase (Finset.range M) (fun i => (rdW s (dst + 8 * i)).toNat * 2 ^ (64 * i)) hmem]
  have heq : ∑ i ∈ (Finset.range M).erase k, (rdW s' (dst + 8 * i)).toNat * 2 ^ (64 * i) =
      ∑ i ∈ (Finset.range M).erase k, (rdW s (dst + 8 * i)).toNat * 2 ^ (64 * i) :=
    Finset.sum_congr rfl fun i hi => by
      have ⟨hne, hm⟩ := Finset.mem_erase.mp hi
      rw [hother i (Finset.mem_range.mp hm) hne]
  rw [heq]; omega

/-- Helper: exact unsigned partial sum after completing outer iterations `0..i-1` of schoolbook mul. -/
theorem mul_outer_eq (s0 : State) (pa pb i L : Nat) :
    getU s0 pa (i + 1) * getU s0 pb L =
      getU s0 pa i * getU s0 pb L + (rdW s0 (pa + 8 * i)).toNat * getU s0 pb L * 2 ^ (64 * i) := by
  rw [getU_succ]; ring

end HermiteSVP.Gen
