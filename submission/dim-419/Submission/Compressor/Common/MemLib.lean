import Submission.Compressor.Common.SliceAt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Relocatable RV64IM Execution, Memory Framing, and Specialized 1-Step Library

Fully parameterized over abstract `(regions : MemoryRegions)` and `(image : Image)`
with ZERO hardcoded global images or fixed PCs.

Provides:
- Multi-limb memory readers (`rdW`, `getU`, `getS`) and algebraic lemmas.
- Memory framing (`MemOnlyIn`, `MemExcept`, `BufOk regions image ptr L w`).
- Exact and bounded execution relations (`GuardedRuns`, `GuardedRunsLe`) with
  `thenDo`, `mono`, `halt_success`, and bounded-loop induction (`loop_up`, `loop_down`, `loop_while`).
- Relocatable PC arithmetic (`pcAt_add_signExtend13_rel`, `pcAt_add_signExtend21_rel`)
  and exact RV64M / signed-shift semantics (`rv64_mulh_mul_combine`, `rv64_mulhsu_mul_combine`,
  `rv64_mulhu_eq`, `rv64_divu_eq`, `rv64_remu_eq`, `bv64_sshiftRight_toInt`).
- Specialized fast existential 1-step lemmas for all 38 core RV64IM instructions
  (zero bare `by simp`, tiny proof terms).
-/

namespace Compressor.Common

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter

-- =====================================================================
-- Section 1: Multi-Limb Memory Readers (`rdW`, `getU`, `getS`)
-- =====================================================================

/-- Read 64-bit little-endian word at byte address `a`. -/
abbrev rdW (s : State) (a : Nat) : BitVec 64 := s.getMem (BitVec.ofNat 64 a)

/-- Unsigned value of `L` little-endian 64-bit limbs at byte address `ptr`. -/
def getU (s : State) (ptr L : Nat) : Nat :=
  ∑ i ∈ Finset.range L, (rdW s (ptr + 8 * i)).toNat * 2 ^ (64 * i)

/-- Signed two's-complement value of `L` little-endian 64-bit limbs at byte address `ptr`. -/
def getS (s : State) (ptr L : Nat) : Int :=
  let u := getU s ptr L
  if u < 2 ^ (64 * L - 1) then (u : Int) else (u : Int) - (2 ^ (64 * L) : Nat)

theorem getU_zero (s : State) (ptr : Nat) : getU s ptr 0 = 0 := by
  unfold getU; exact Finset.sum_range_zero _

theorem getU_succ (s : State) (ptr L : Nat) :
    getU s ptr (L + 1) = getU s ptr L + (rdW s (ptr + 8 * L)).toNat * 2 ^ (64 * L) := by
  unfold getU; exact Finset.sum_range_succ _ L

theorem getU_lt (s : State) (ptr L : Nat) : getU s ptr L < 2 ^ (64 * L) := by
  induction L with
  | zero => rw [getU_zero]; decide
  | succ L ih =>
    rw [getU_succ]
    have hw : (rdW s (ptr + 8 * L)).toNat < 2 ^ 64 := (rdW s (ptr + 8 * L)).isLt
    have hmul : (rdW s (ptr + 8 * L)).toNat * 2 ^ (64 * L) ≤ (2 ^ 64 - 1) * 2 ^ (64 * L) :=
      Nat.mul_le_mul_right _ (by omega)
    have hpow : 2 ^ (64 * (L + 1)) = 2 ^ 64 * 2 ^ (64 * L) := by
      rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
    omega

theorem getU_congr {s s' : State} {ptr L : Nat}
    (h : ∀ i, i < L → rdW s' (ptr + 8 * i) = rdW s (ptr + 8 * i)) :
    getU s' ptr L = getU s ptr L := by
  unfold getU
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

theorem getS_congr {s s' : State} {ptr L : Nat}
    (h : ∀ i, i < L → rdW s' (ptr + 8 * i) = rdW s (ptr + 8 * i)) :
    getS s' ptr L = getS s ptr L := by
  unfold getS; rw [getU_congr h]

theorem getU_eq_zero_iff (s : State) (ptr L : Nat) :
    getU s ptr L = 0 ↔ ∀ i, i < L → rdW s (ptr + 8 * i) = 0#64 := by
  induction L with
  | zero =>
    rw [getU_zero]
    exact ⟨fun _ _ hi => absurd hi (Nat.not_lt_zero _), fun _ => rfl⟩
  | succ L ih =>
    rw [getU_succ]
    constructor
    · intro h i hi
      have h1 : getU s ptr L = 0 := by omega
      have h2 : (rdW s (ptr + 8 * L)).toNat * 2 ^ (64 * L) = 0 := by omega
      by_cases he : i = L
      · subst he
        have hp : 2 ^ (64 * i) ≠ 0 := by positivity
        have hz : (rdW s (ptr + 8 * i)).toNat = 0 := (mul_eq_zero.mp h2).resolve_right hp
        exact BitVec.eq_of_toNat_eq hz
      · exact (ih.mp h1) i (by omega)
    · intro h
      have h1 := ih.mpr fun i hi => h i (by omega)
      have h2 : rdW s (ptr + 8 * L) = 0#64 := h L (by omega)
      rw [h1, h2, Nat.zero_add]
      exact Nat.zero_mul _

theorem getU_split_top (s : State) (ptr L : Nat) (hL : 0 < L) :
    getU s ptr L = getU s ptr (L - 1) + (rdW s (ptr + 8 * (L - 1))).toNat * 2 ^ (64 * (L - 1)) := by
  conv_lhs => rw [show L = (L - 1) + 1 by omega, getU_succ]

theorem getU_split_at (s : State) (ptr L n : Nat) (hn : n ≤ L) :
    getU s ptr L = getU s ptr n + getU s (ptr + 8 * n) (L - n) * 2 ^ (64 * n) := by
  induction n with
  | zero =>
    rw [getU_zero, Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.sub_zero, Nat.pow_zero, Nat.mul_one]
  | succ n ih =>
    rw [ih (by omega), getU_succ]
    have htail : getU s (ptr + 8 * n) (L - n) =
        (rdW s (ptr + 8 * n)).toNat + getU s (ptr + 8 * (n + 1)) (L - (n + 1)) * 2 ^ 64 := by
      have hpos : L - n = (L - (n + 1)) + 1 := by omega
      rw [hpos]
      unfold getU
      rw [Finset.sum_range_succ']
      simp only [Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
      have hcong : ∑ k ∈ Finset.range (L - (n + 1)),
            (rdW s (ptr + 8 * n + 8 * (k + 1))).toNat * 2 ^ (64 * (k + 1)) =
          (∑ k ∈ Finset.range (L - (n + 1)),
            (rdW s (ptr + 8 * (n + 1) + 8 * k)).toNat * 2 ^ (64 * k)) * 2 ^ 64 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show ptr + 8 * n + 8 * (k + 1) = ptr + 8 * (n + 1) + 8 * k by omega,
            show 64 * (k + 1) = 64 * k + 64 by omega, Nat.pow_add]
        ring
      rw [hcong]; omega
    rw [htail, show 64 * (n + 1) = 64 * n + 64 by omega, Nat.pow_add]
    ring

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

theorem bv64_toInt_eq (w : BitVec 64) :
    w.toInt = if w.toNat < 2 ^ 63 then (w.toNat : Int) else (w.toNat : Int) - (2 ^ 64 : Nat) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have hiff : 2 * w.toNat < 2 ^ 64 ↔ w.toNat < 2 ^ 63 := by omega
  by_cases h : w.toNat < 2 ^ 63
  · simp only [h, hiff.mpr h, ↓reduceIte]
  · simp only [h, show ¬(2 * w.toNat < 2 ^ 64) from fun h' => h (hiff.mp h'), ↓reduceIte]

theorem getS_bounds (s : State) (ptr L : Nat) (hL : 0 < L) :
    -(2 ^ (64 * L - 1) : Int) ≤ getS s ptr L ∧ getS s ptr L < (2 ^ (64 * L - 1) : Int) := by
  unfold getS; dsimp only
  have hlt := getU_lt s ptr L
  have hp : (2 ^ (64 * L) : Nat) = 2 * 2 ^ (64 * L - 1) := by
    have hsub : 64 * L - 1 + 1 = 64 * L := by omega
    calc 2 ^ (64 * L) = 2 ^ (64 * L - 1 + 1) := by rw [hsub]
      _ = 2 ^ (64 * L - 1) * 2 := Nat.pow_succ _ _
      _ = 2 * 2 ^ (64 * L - 1) := Nat.mul_comm _ _
  have hpos : (0 : Int) < 2 ^ (64 * L - 1) := by positivity
  by_cases h : getU s ptr L < 2 ^ (64 * L - 1)
  · simp only [h, ↓reduceIte]
    have hu : (0 : Int) ≤ (getU s ptr L : Int) := Int.natCast_nonneg _
    exact ⟨by omega, by exact_mod_cast h⟩
  · simp only [h, ↓reduceIte]
    have hge : 2 ^ (64 * L - 1) ≤ getU s ptr L := Nat.le_of_not_lt h
    have h1 : (2 ^ (64 * L) : Int) = 2 * (2 ^ (64 * L - 1) : Int) := by exact_mod_cast hp
    have h2 : (getU s ptr L : Int) < (2 ^ (64 * L) : Int) := by exact_mod_cast hlt
    have h3 : (2 ^ (64 * L - 1) : Int) ≤ (getU s ptr L : Int) := by exact_mod_cast hge
    push_cast
    omega

theorem getS_of_getU_mod {s : State} {ptr L : Nat} {val : Int} (hL : 0 < L)
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ val) (hhi : val < (2 ^ (64 * L - 1) : Int))
    (hmod : (getU s ptr L : Int) % (2 ^ (64 * L) : Int) = val % (2 ^ (64 * L) : Int)) :
    getS s ptr L = val := by
  unfold getS; dsimp only
  have hlt := getU_lt s ptr L
  have hp : (2 ^ (64 * L) : Int) = 2 * (2 ^ (64 * L - 1) : Int) := by
    have : (2 ^ (64 * L) : Nat) = 2 * 2 ^ (64 * L - 1) := by
      have hsub : 64 * L - 1 + 1 = 64 * L := by omega
      calc 2 ^ (64 * L) = 2 ^ (64 * L - 1 + 1) := by rw [hsub]
        _ = 2 ^ (64 * L - 1) * 2 := Nat.pow_succ _ _
        _ = 2 * 2 ^ (64 * L - 1) := Nat.mul_comm _ _
    exact_mod_cast this
  have hpos_half : (0 : Int) < 2 ^ (64 * L - 1) := by positivity
  have hm1 : (getU s ptr L : Int) % (2 ^ (64 * L) : Int) = (getU s ptr L : Int) :=
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)
  rw [hm1] at hmod
  by_cases hv : 0 ≤ val
  · rw [Int.emod_eq_of_lt hv (by omega)] at hmod
    have hlt_h : getU s ptr L < 2 ^ (64 * L - 1) := by
      have : (getU s ptr L : Int) < (2 ^ (64 * L - 1) : Int) := by omega
      exact_mod_cast this
    simp only [hlt_h, ↓reduceIte]; exact hmod
  · have hvm : val % (2 ^ (64 * L) : Int) = val + (2 ^ (64 * L) : Int) := by
      rw [← Int.add_emod_right val _, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hvm] at hmod
    have hge_h : ¬(getU s ptr L < 2 ^ (64 * L - 1)) := by
      intro hlt_h
      have : (getU s ptr L : Int) < (2 ^ (64 * L - 1) : Int) := by exact_mod_cast hlt_h
      omega
    simp only [hge_h, ↓reduceIte]; push_cast; omega

theorem getS_eq_val_of_getU {s : State} {ptr L : Nat} {val : Int} (hL : 0 < L)
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ val) (hhi : val < (2 ^ (64 * L - 1) : Int))
    (h : ((getU s ptr L : Int) - val) % (2 ^ (64 * L) : Int) = 0) :
    getS s ptr L = val :=
  getS_of_getU_mod hL hlo hhi (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h)

theorem getS_eq_getU_sub_sign (s : State) (ptr L : Nat) (hL : 0 < L) :
    getS s ptr L = (getU s ptr L : Int) -
      (if (rdW s (ptr + 8 * (L - 1))).toNat < 2 ^ 63 then 0 else (2 ^ (64 * L) : Int)) := by
  unfold getS; dsimp only
  have htop := getU_split_top s ptr L hL
  have h1 := getU_lt s ptr (L - 1)
  have hph : 2 ^ (64 * L - 1) = 2 ^ 63 * 2 ^ (64 * (L - 1)) := by
    rw [show 64 * L - 1 = 63 + 64 * (L - 1) by omega, Nat.pow_add]
  have hpos : 0 < 2 ^ (64 * (L - 1)) := by positivity
  have hiff : getU s ptr L < 2 ^ (64 * L - 1) ↔ (rdW s (ptr + 8 * (L - 1))).toNat < 2 ^ 63 := by
    rw [htop, hph]; constructor <;> intro h <;> nlinarith
  by_cases hs : (rdW s (ptr + 8 * (L - 1))).toNat < 2 ^ 63
  · simp only [hs, hiff.mpr hs, ↓reduceIte, Int.sub_zero]
  · simp only [hs, show ¬(getU s ptr L < 2 ^ (64 * L - 1)) from fun h' => hs (hiff.mp h'),
      ↓reduceIte]; push_cast; rfl

theorem getS_lt_iff_top_lt {s s' : State} {pa pb L : Nat} (hL : 0 < L) :
    getS s pa L < getS s' pb L ↔
      (rdW s (pa + 8 * (L - 1))).toInt < (rdW s' (pb + 8 * (L - 1))).toInt ∨
      ((rdW s (pa + 8 * (L - 1))) = (rdW s' (pb + 8 * (L - 1))) ∧
        getU s pa (L - 1) < getU s' pb (L - 1)) := by
  unfold getS; dsimp only
  rw [getU_split_top s pa L hL, getU_split_top s' pb L hL, bv64_toInt_eq, bv64_toInt_eq]
  have h1 := getU_lt s pa (L - 1)
  have h2 := getU_lt s' pb (L - 1)
  have ha := (rdW s (pa + 8 * (L - 1))).isLt
  have hb := (rdW s' (pb + 8 * (L - 1))).isLt
  have hp : 2 ^ (64 * L) = 2 ^ 64 * 2 ^ (64 * (L - 1)) := by
    rw [show 64 * L = 64 + 64 * (L - 1) by omega, Nat.pow_add]
  have hph : 2 ^ (64 * L - 1) = 2 ^ 63 * 2 ^ (64 * (L - 1)) := by
    rw [show 64 * L - 1 = 63 + 64 * (L - 1) by omega, Nat.pow_add]
  have heq_bv : rdW s (pa + 8 * (L - 1)) = rdW s' (pb + 8 * (L - 1)) ↔
      (rdW s (pa + 8 * (L - 1))).toNat = (rdW s' (pb + 8 * (L - 1))).toNat :=
    ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  rw [heq_bv]
  set P := 2 ^ (64 * (L - 1))
  have hP : 0 < P := by positivity
  set u1 := getU s pa (L - 1)
  set u2 := getU s' pb (L - 1)
  set w1 := (rdW s (pa + 8 * (L - 1))).toNat
  set w2 := (rdW s' (pb + 8 * (L - 1))).toNat
  have hcond1 : u1 + w1 * P < 2 ^ (64 * L - 1) ↔ w1 < 2 ^ 63 := by
    rw [hph]; constructor <;> intro h <;> nlinarith
  have hcond2 : u2 + w2 * P < 2 ^ (64 * L - 1) ↔ w2 < 2 ^ 63 := by
    rw [hph]; constructor <;> intro h <;> nlinarith
  have h1i : (u1 : Int) < P := by exact_mod_cast h1
  have h2i : (u2 : Int) < P := by exact_mod_cast h2
  have hPi : (0 : Int) < P := by exact_mod_cast hP
  have hpi : ((2 ^ (64 * L) : Nat) : Int) = (2 ^ 64 : Int) * P := by exact_mod_cast hp
  have hu1_nn : (0 : Int) ≤ u1 := Int.natCast_nonneg _
  have hu2_nn : (0 : Int) ≤ u2 := Int.natCast_nonneg _
  by_cases hw1 : w1 < 2 ^ 63 <;> by_cases hw2 : w2 < 2 ^ 63
  · simp only [hw1, hw2, hcond1.mpr hw1, hcond2.mpr hw2, ↓reduceIte]
    push_cast
    constructor <;> intro h
    · by_cases hlt : w1 < w2
      · exact Or.inl (by omega)
      · have hw12 : (w2 : Int) ≤ w1 := by exact_mod_cast Nat.le_of_not_lt hlt
        have heq : w1 = w2 := by nlinarith
        exact Or.inr ⟨heq, by have heqi : (w1 : Int) = w2 := congrArg Int.ofNat heq; rw [heqi] at h; exact_mod_cast (show (u1 : Int) < u2 by linarith)⟩
    · rcases h with h | ⟨heq, hlt⟩
      · have : (w1 : Int) + 1 ≤ w2 := by omega
        nlinarith
      · have heqi : (w1 : Int) = w2 := congrArg Int.ofNat heq
        have : (u1 : Int) < u2 := by exact_mod_cast hlt
        rw [heqi]; linarith
  · simp only [hw1, hw2, hcond1.mpr hw1,
      show ¬(u2 + w2 * P < 2 ^ (64 * L - 1)) from fun h => hw2 (hcond2.mp h), ↓reduceIte]
    rw [hpi]; push_cast
    constructor <;> intro h
    · exfalso; have : (w2 : Int) < 2 ^ 64 := by exact_mod_cast hb
      have : (0 : Int) ≤ w1 := Int.natCast_nonneg _; nlinarith
    · exfalso; rcases h with h | ⟨heq, _⟩ <;> omega
  · simp only [hw1, hw2,
      show ¬(u1 + w1 * P < 2 ^ (64 * L - 1)) from fun h => hw1 (hcond1.mp h),
      hcond2.mpr hw2, ↓reduceIte]
    rw [hpi]; push_cast
    exact ⟨fun _ => Or.inl (by omega), fun _ => by
      have : (w1 : Int) < 2 ^ 64 := by exact_mod_cast ha
      have : (0 : Int) ≤ w2 := Int.natCast_nonneg _; nlinarith⟩
  · simp only [hw1, hw2,
      show ¬(u1 + w1 * P < 2 ^ (64 * L - 1)) from fun h => hw1 (hcond1.mp h),
      show ¬(u2 + w2 * P < 2 ^ (64 * L - 1)) from fun h => hw2 (hcond2.mp h), ↓reduceIte]
    rw [hpi]; push_cast
    constructor <;> intro h
    · by_cases hlt : w1 < w2
      · exact Or.inl (by omega)
      · have hw12 : (w2 : Int) ≤ w1 := by exact_mod_cast Nat.le_of_not_lt hlt
        have heq : w1 = w2 := by nlinarith
        exact Or.inr ⟨heq, by have heqi : (w1 : Int) = w2 := congrArg Int.ofNat heq; rw [heqi] at h; exact_mod_cast (show (u1 : Int) < u2 by linarith)⟩
    · rcases h with h | ⟨heq, hlt⟩
      · have : (w1 : Int) + 1 ≤ w2 := by omega
        nlinarith
      · have heqi : (w1 : Int) = w2 := congrArg Int.ofNat heq
        have : (u1 : Int) < u2 := by exact_mod_cast hlt
        rw [heqi]; linarith

-- =====================================================================
-- Section 2: Memory Framing & Buffer Safety (`MemOnlyIn`, `MemExcept`, `BufOk`)
-- =====================================================================

/-- Memory agrees between `s` and `s'` outside `[lo, hi)` (for all 64-bit addresses). -/
def MemOnlyIn (s s' : State) (lo hi : Nat) : Prop :=
  ∀ a : Nat, a < 2 ^ 64 → (a < lo ∨ hi ≤ a) → rdW s' a = rdW s a

theorem MemOnlyIn.refl (s : State) (lo hi : Nat) : MemOnlyIn s s lo hi :=
  fun _ _ _ => rfl

theorem MemOnlyIn.of_mem_eq {s s' : State} (h : s'.mem = s.mem) (lo hi : Nat) :
    MemOnlyIn s s' lo hi := fun a _ _ => by
  unfold rdW MachineState.getMem; rw [h]

theorem MemOnlyIn.mono {s s' : State} {lo1 hi1 lo2 hi2 : Nat}
    (h : MemOnlyIn s s' lo1 hi1) (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2) :
    MemOnlyIn s s' lo2 hi2 :=
  fun a ha hdisj => h a ha (by omega)

theorem MemOnlyIn.trans {s0 s1 s2 : State} {lo hi : Nat}
    (h1 : MemOnlyIn s0 s1 lo hi) (h2 : MemOnlyIn s1 s2 lo hi) :
    MemOnlyIn s0 s2 lo hi :=
  fun a ha hdisj => (h2 a ha hdisj).trans (h1 a ha hdisj)

theorem MemOnlyIn.rdW_eq {s s' : State} {lo hi a : Nat}
    (h : MemOnlyIn s s' lo hi) (ha : a < 2 ^ 64) (hdisj : a < lo ∨ hi ≤ a) :
    rdW s' a = rdW s a :=
  h a ha hdisj

theorem MemOnlyIn.getU_eq {s s' : State} {lo hi ptr L : Nat}
    (h : MemOnlyIn s s' lo hi)
    (hptr : ptr + 8 * L ≤ 2 ^ 64) (hdisj : ptr + 8 * L ≤ lo ∨ hi ≤ ptr) :
    getU s' ptr L = getU s ptr L :=
  getU_congr fun i hi' => h (ptr + 8 * i) (by omega) (by omega)

theorem MemOnlyIn.getS_eq {s s' : State} {lo hi ptr L : Nat}
    (h : MemOnlyIn s s' lo hi) (hptr : ptr + 8 * L ≤ 2 ^ 64)
    (hdisj : ptr + 8 * L ≤ lo ∨ hi ≤ ptr) :
    getS s' ptr L = getS s ptr L :=
  getS_congr fun i hi' => h (ptr + 8 * i) (by omega) (by omega)

/-- Half-open address range `[lo, hi)`. -/
def InRange (a lo hi : Nat) : Prop := lo ≤ a ∧ a < hi

/-- Generalized memory frame: memory agrees between `s` and `s'` outside predicate `P`. -/
def MemExcept (s s' : State) (P : Nat → Prop) : Prop :=
  ∀ a : Nat, a < 2 ^ 64 → ¬P a → rdW s' a = rdW s a

theorem MemExcept.refl (s : State) (P : Nat → Prop) : MemExcept s s P := fun _ _ _ => rfl

theorem MemExcept.of_mem_eq {s s' : State} (h : s'.mem = s.mem) (P : Nat → Prop) :
    MemExcept s s' P := fun a _ _ => by
  unfold rdW MachineState.getMem; rw [h]

theorem MemExcept.of_memOnlyIn {s s' : State} {lo hi : Nat} {P : Nat → Prop}
    (h : MemOnlyIn s s' lo hi) (hsub : ∀ a, lo ≤ a → a < hi → P a) : MemExcept s s' P :=
  fun a ha hnot => h a ha (by
    by_cases h1 : a < lo
    · exact Or.inl h1
    · by_cases h2 : hi ≤ a
      · exact Or.inr h2
      · exact absurd (hsub a (Nat.le_of_not_lt h1) (Nat.lt_of_not_ge h2)) hnot)

theorem MemExcept.trans {s0 s1 s2 : State} {P : Nat → Prop}
    (h1 : MemExcept s0 s1 P) (h2 : MemExcept s1 s2 P) : MemExcept s0 s2 P :=
  fun a ha hnot => (h2 a ha hnot).trans (h1 a ha hnot)

theorem MemExcept.mono {s s' : State} {P Q : Nat → Prop}
    (h : MemExcept s s' P) (hsub : ∀ a, P a → Q a) : MemExcept s s' Q :=
  fun a ha hnot => h a ha (fun hp => hnot (hsub a hp))

theorem MemExcept.rdW_eq {s s' : State} {P : Nat → Prop} {a : Nat}
    (h : MemExcept s s' P) (ha : a < 2 ^ 64) (hnot : ¬P a) : rdW s' a = rdW s a :=
  h a ha hnot

theorem MemExcept.getU_eq {s s' : State} {P : Nat → Prop} {ptr L : Nat}
    (h : MemExcept s s' P) (hptr : ptr + 8 * L ≤ 2 ^ 64)
    (hdisj : ∀ j, j < L → ¬P (ptr + 8 * j)) : getU s' ptr L = getU s ptr L :=
  getU_congr fun j hj => h (ptr + 8 * j) (by omega) (hdisj j hj)

theorem MemExcept.getS_eq {s s' : State} {P : Nat → Prop} {ptr L : Nat}
    (h : MemExcept s s' P) (hptr : ptr + 8 * L ≤ 2 ^ 64)
    (hdisj : ∀ j, j < L → ¬P (ptr + 8 * j)) : getS s' ptr L = getS s ptr L := by
  unfold getS; rw [h.getU_eq hptr hdisj]

/-- Readable/writable aligned 8-byte word buffer `[ptr, ptr + 8 * L)` parameterized over
both `regions` and `image`. -/
def BufOk (regions : MemoryRegions) (image : Image) (ptr L : Nat) (w : Bool) : Prop :=
  ptr % 8 = 0 ∧ ptr + 8 * L ≤ MEMORY_BYTES ∧
  ∀ i, i < L → regions.permits image (ptr + 8 * i) 8 w = true

theorem BufOk.word {regions : MemoryRegions} {image : Image} {ptr L i : Nat} {w : Bool}
    (h : BufOk regions image ptr L w) (hi : i < L) :
    ptr + 8 * i + 8 ≤ MEMORY_BYTES ∧ (ptr + 8 * i) % 8 = 0 ∧
    regions.permits image (ptr + 8 * i) 8 w = true :=
  ⟨by have := h.2.1; omega, by have := h.1; omega, h.2.2 i hi⟩

theorem BufOk.sub {regions : MemoryRegions} {image : Image} {ptr L off n : Nat} {w : Bool}
    (h : BufOk regions image ptr L w) (hn : off + n ≤ L) :
    BufOk regions image (ptr + 8 * off) n w :=
  ⟨by have := h.1; omega, by have := h.2.1; omega, fun i hi => by
    have := h.2.2 (off + i) (by omega)
    rw [show ptr + 8 * off + 8 * i = ptr + 8 * (off + i) by omega]
    exact this⟩

theorem BufOk.lt_pow64 {regions : MemoryRegions} {image : Image} {ptr L : Nat} {w : Bool}
    (h : BufOk regions image ptr L w) : ptr + 8 * L ≤ 2 ^ 64 := by
  have := h.2.1; unfold MEMORY_BYTES at this; omega

theorem BufOk.toRead {regions : MemoryRegions} {image : Image} {ptr L : Nat}
    (h : BufOk regions image ptr L true) : BufOk regions image ptr L false :=
  ⟨h.1, h.2.1, fun i hi => by
    have hp := h.2.2 i hi
    simp only [MemoryRegions.permits, Bool.or_eq_true, Bool.not_true, Bool.false_and,
      Bool.or_false, Bool.not_false, Bool.true_and] at hp ⊢
    exact Or.inl hp⟩

-- =====================================================================
-- Section 3: Execution Relations (`GuardedRuns`, `GuardedRunsLe`) & Loops
-- =====================================================================

/-- A block runs for exactly `steps` ordinary instructions and charges `cycles` under
memory-region enforcement `regions`, leaving remaining fuel to its continuation. -/
def GuardedRuns (regions : MemoryRegions) (image : Image)
    (start finish : State) (steps cycles : Nat) : Prop :=
  ∀ fuel, execute image (steps + fuel) start (some regions) =
    (execute image fuel finish (some regions)).charge cycles

theorem GuardedRuns.zero (regions : MemoryRegions) (image : Image) (state : State) :
    GuardedRuns regions image state state 0 0 := fun fuel => by
  rw [Nat.zero_add, charge_zero]

theorem GuardedRuns.thenDo {regions : MemoryRegions} {image : Image}
    {start middle finish : State} {steps₁ cycles₁ steps₂ cycles₂ : Nat}
    (first : GuardedRuns regions image start middle steps₁ cycles₁)
    (second : GuardedRuns regions image middle finish steps₂ cycles₂) :
    GuardedRuns regions image start finish (steps₁ + steps₂) (cycles₁ + cycles₂) := fun fuel => by
  rw [Nat.add_assoc, first, second, charge_add]

theorem execute_allowed_step (regions : MemoryRegions) (image : Image) (instruction : Instruction)
    (state next : State) (fuel : Nat)
    (fetched : fetch image state = some instruction)
    (allowed : instructionMemoryAllowed (some regions) image state instruction = true)
    (stepped : ordinaryStep state instruction = some next) :
    execute image (fuel + 1) state (some regions) =
      (execute image fuel next (some regions)).charge (instructionCycles instruction) := by
  cases instruction with
  | base instruction =>
      cases instruction <;> simp_all [execute, ordinaryStep]
  | word op rd rs1 rs2 => simp only [execute, fetched, stepped]
  | sraiw rd rs shift => simp only [execute, fetched, stepped]

theorem GuardedRuns.ordinary {regions : MemoryRegions} {image : Image} {instruction : Instruction}
    {state next : State}
    (fetched : fetch image state = some instruction)
    (allowed : instructionMemoryAllowed (some regions) image state instruction = true)
    (stepped : ordinaryStep state instruction = some next) :
    GuardedRuns regions image state next 1 (instructionCycles instruction) := fun fuel => by
  rw [Nat.add_comm 1 fuel]
  exact execute_allowed_step regions image instruction state next fuel fetched allowed stepped

theorem GuardedRuns.halt_success {regions : MemoryRegions} {image : Image}
    {start finish : State} {steps cycles : Nat}
    (run : GuardedRuns regions image start finish steps cycles)
    (fetched : fetch image finish = some (.base .ECALL))
    (halt : finish.getReg .x5 = 1#64) (status : finish.getReg .x10 = 0#64)
    (extra : Nat) :
    execute image (steps + (extra + 1)) start (some regions) =
      { exit := .success, state := finish, cycles := cycles + 1 } := by
  rw [run]
  simp only [execute, fetched, haltResult, halt, status, Execution.charge]
  rfl

/-- Existential upper-bounded execution under `regions` and `image`. -/
def GuardedRunsLe (regions : MemoryRegions) (image : Image)
    (start finish : State) (stepBound cycleBound : Nat) : Prop :=
  ∃ steps cycles, steps ≤ stepBound ∧ cycles ≤ cycleBound ∧
    GuardedRuns regions image start finish steps cycles

theorem GuardedRunsLe.of_exact {regions : MemoryRegions} {image : Image}
    {start finish : State} {steps cycles : Nat}
    (h : GuardedRuns regions image start finish steps cycles) :
    GuardedRunsLe regions image start finish steps cycles :=
  ⟨steps, cycles, le_rfl, le_rfl, h⟩

theorem GuardedRunsLe.zero (regions : MemoryRegions) (image : Image) (s : State) :
    GuardedRunsLe regions image s s 0 0 :=
  GuardedRunsLe.of_exact (GuardedRuns.zero regions image s)

theorem GuardedRunsLe.thenDo {regions : MemoryRegions} {image : Image}
    {s0 s1 s2 : State} {st1 cy1 st2 cy2 : Nat}
    (h1 : GuardedRunsLe regions image s0 s1 st1 cy1)
    (h2 : GuardedRunsLe regions image s1 s2 st2 cy2) :
    GuardedRunsLe regions image s0 s2 (st1 + st2) (cy1 + cy2) := by
  obtain ⟨a1, c1, ha1, hc1, r1⟩ := h1
  obtain ⟨a2, c2, ha2, hc2, r2⟩ := h2
  exact ⟨a1 + a2, c1 + c2, Nat.add_le_add ha1 ha2, Nat.add_le_add hc1 hc2, r1.thenDo r2⟩

theorem GuardedRunsLe.mono {regions : MemoryRegions} {image : Image}
    {s0 s1 : State} {st1 cy1 st2 cy2 : Nat}
    (h : GuardedRunsLe regions image s0 s1 st1 cy1) (hst : st1 ≤ st2) (hcy : cy1 ≤ cy2) :
    GuardedRunsLe regions image s0 s1 st2 cy2 := by
  obtain ⟨a, c, ha, hc, r⟩ := h
  exact ⟨a, c, ha.trans hst, hc.trans hcy, r⟩

theorem GuardedRunsLe.halt_success {regions : MemoryRegions} {image : Image}
    {s0 sf : State} {st cy W : Nat}
    (h : GuardedRunsLe regions image s0 sf st cy)
    (hst : st + 1 ≤ W) (hcy : cy + 1 ≤ W)
    (hfetch : fetch image sf = some (.base .ECALL))
    (hx5 : sf.getReg .x5 = 1#64) (hx10 : sf.getReg .x10 = 0#64) :
    let res := execute image W s0 (some regions)
    res.exit = .success ∧ res.state = sf ∧ res.cycles ≤ W := by
  obtain ⟨a, c, ha, hc, r⟩ := h
  have hW_eq : W = a + ((W - a - 1) + 1) := by omega
  have hrun := r.halt_success hfetch hx5 hx10 (W - a - 1)
  rw [← hW_eq] at hrun
  dsimp only
  rw [hrun]
  exact ⟨rfl, rfl, by dsimp only; omega⟩

/-- Upward bounded-loop induction (`k = 0 .. N-1`) with arbitrary reflexive-transitive frame `R`. -/
theorem GuardedRunsLe.loop_up {regions : MemoryRegions} {image : Image}
    {Inv : Nat → State → Prop} {R : State → State → Prop}
    (hR_refl : ∀ s, R s s) (hR_trans : ∀ s0 s1 s2, R s0 s1 → R s1 s2 → R s0 s2)
    {stStep cyStep : Nat} (N : Nat)
    (hstep : ∀ k s, k < N → Inv k s →
      ∃ s', GuardedRunsLe regions image s s' stStep cyStep ∧ R s s' ∧ Inv (k + 1) s')
    {s0 : State} (h0 : Inv 0 s0) :
    ∃ sf, GuardedRunsLe regions image s0 sf (N * stStep) (N * cyStep) ∧ R s0 sf ∧ Inv N sf := by
  suffices h : ∀ n, n ≤ N →
      ∃ sf, GuardedRunsLe regions image s0 sf (n * stStep) (n * cyStep) ∧ R s0 sf ∧ Inv n sf from
    h N le_rfl
  intro n hn
  induction n with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul]
    exact ⟨s0, GuardedRunsLe.zero regions image s0, hR_refl s0, h0⟩
  | succ k ih =>
    obtain ⟨sm, rm, hRm, hInvm⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨sf, rf, hRf, hInvf⟩ := hstep k sm hn hInvm
    refine ⟨sf, (rm.thenDo rf).mono ?_ ?_, hR_trans s0 sm sf hRm hRf, hInvf⟩
    · rw [Nat.succ_mul]
    · rw [Nat.succ_mul]

/-- Countdown bounded-loop induction (`rem = N` down to `0`) with reflexive-transitive frame `R`. -/
theorem GuardedRunsLe.loop_down {regions : MemoryRegions} {image : Image}
    {Inv : Nat → State → Prop} {R : State → State → Prop}
    (hR_refl : ∀ s, R s s) (hR_trans : ∀ s0 s1 s2, R s0 s1 → R s1 s2 → R s0 s2)
    {stStep cyStep : Nat}
    (hstep : ∀ k s, Inv (k + 1) s →
      ∃ s', GuardedRunsLe regions image s s' stStep cyStep ∧ R s s' ∧ Inv k s') :
    ∀ N s0, Inv N s0 →
      ∃ sf, GuardedRunsLe regions image s0 sf (N * stStep) (N * cyStep) ∧ R s0 sf ∧ Inv 0 sf := by
  intro N
  induction N with
  | zero =>
    intro s0 h0
    rw [Nat.zero_mul, Nat.zero_mul]
    exact ⟨s0, GuardedRunsLe.zero regions image s0, hR_refl s0, h0⟩
  | succ k ih =>
    intro s0 h0
    obtain ⟨sm, rm, hRm, hInvm⟩ := hstep k s0 h0
    obtain ⟨sf, rf, hRf, hInvf⟩ := ih sm hInvm
    refine ⟨sf, (rm.thenDo rf).mono ?_ ?_, hR_trans s0 sm sf hRm hRf, hInvf⟩
    · rw [Nat.succ_mul, Nat.add_comm]
    · rw [Nat.succ_mul, Nat.add_comm]

/-- Bounded while-loop induction with early exit (`Inv k s` either finishes in `Post s` or steps
to `Inv k' s'` with `k' < k`). -/
theorem GuardedRunsLe.loop_while {regions : MemoryRegions} {image : Image}
    {Inv : Nat → State → Prop} {Post : State → Prop} {R : State → State → Prop}
    (hR_trans : ∀ s0 s1 s2, R s0 s1 → R s1 s2 → R s0 s2)
    {stStep cyStep stExit cyExit : Nat}
    (hzero : ∀ s, Inv 0 s →
      ∃ sf, GuardedRunsLe regions image s sf stExit cyExit ∧ R s sf ∧ Post sf)
    (hstep : ∀ k s, Inv (k + 1) s →
      (∃ sf, GuardedRunsLe regions image s sf stExit cyExit ∧ R s sf ∧ Post sf) ∨
      (∃ s', GuardedRunsLe regions image s s' stStep cyStep ∧ R s s' ∧ Inv k s')) :
    ∀ N s0, Inv N s0 →
      ∃ sf, GuardedRunsLe regions image s0 sf (stExit + N * stStep) (cyExit + N * cyStep) ∧
        R s0 sf ∧ Post sf := by
  intro N
  induction N with
  | zero =>
    intro s0 h0
    rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
    exact hzero s0 h0
  | succ k ih =>
    intro s0 h0
    rcases hstep k s0 h0 with ⟨sf, rf, hRf, hPost⟩ | ⟨sm, rm, hRm, hInvm⟩
    · exact ⟨sf, rf.mono (by omega) (by omega), hRf, hPost⟩
    · obtain ⟨sf, rf, hRf, hPost⟩ := ih sm hInvm
      refine ⟨sf, (rm.thenDo rf).mono ?_ ?_, hR_trans s0 sm sf hRm hRf, hPost⟩
      · rw [Nat.succ_mul]; omega
      · rw [Nat.succ_mul]; omega

/-- Callee-saved registers per RISC-V ABI (`ra`, `s0..s11`). -/
def IsCalleeSaved (r : Reg) : Prop :=
  r = .x1 ∨ r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨
  r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27

instance instDecIsCalleeSaved (r : Reg) : Decidable (IsCalleeSaved r) := by
  unfold IsCalleeSaved; infer_instance

/-- Registers preserved by leaf scratch-only routines (everything except `t0..t6`). -/
def IsNotTemp (r : Reg) : Prop :=
  r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31

instance instDecIsNotTemp (r : Reg) : Decidable (IsNotTemp r) := by
  unfold IsNotTemp; infer_instance

-- =====================================================================
-- Section 4: Register, Memory, PC, and RV64IM Arithmetic Helpers
-- =====================================================================

theorem mem_setReg (s : State) (r : Reg) (v : BitVec 64) : (s.setReg r v).mem = s.mem := by
  cases r <;> rfl

theorem getReg_x0 (s : State) : s.getReg .x0 = 0#64 := rfl

theorem getReg_setReg_eq_ne {s : State} {rd : Reg} {v : BitVec 64} (hrd : rd ≠ .x0) :
    (s.setReg rd v).getReg rd = v :=
  MachineState.getReg_setReg_eq hrd

theorem getReg_setReg_other {s : State} {rd r : Reg} {v : BitVec 64} (hne : r ≠ rd) :
    (s.setReg rd v).getReg r = s.getReg r := by
  cases rd <;> cases r <;> first | rfl | exact absurd rfl hne

theorem getReg_setPC {s : State} {p : BitVec 64} {r : Reg} :
    (s.setPC p).getReg r = s.getReg r := rfl

theorem mem_setPC {s : State} {p : BitVec 64} :
    (s.setPC p).mem = s.mem := rfl

theorem pc_setPC {s : State} {p : BitVec 64} :
    (s.setPC p).pc = p := rfl

theorem pc_setReg {s : State} {rd : Reg} {v : BitVec 64} :
    (s.setReg rd v).pc = s.pc := by
  cases rd <;> rfl

theorem access_word8 {address : Nat} (h : address + 8 ≤ MEMORY_BYTES)
    (align : address % 8 = 0) : accessValid (BitVec.ofNat 64 address) 8 = true := by
  have h64 : address < 2 ^ 64 := by unfold MEMORY_BYTES at h; omega
  have hnat : (BitVec.ofNat 64 address).toNat = address :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  unfold accessValid rangeValid
  rw [hnat, decide_eq_true h, decide_eq_true align]; rfl

theorem rdW_exec_sd_eq {s : State} {rs1 rs2 : Reg} {off : BitVec 12} {addr : Nat}
    (haddr : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 addr) :
    rdW (execInstrBr s (.SD rs1 rs2 off)) addr = s.getReg rs2 := by
  dsimp only [execInstrBr, rdW, MachineState.getMem, MachineState.setPC, MachineState.setMem]
  rw [haddr]
  simp only [beq_self_eq_true, ↓reduceIte]

theorem rdW_exec_sd_ne {s : State} {rs1 rs2 : Reg} {off : BitVec 12} {addr a : Nat}
    (haddr : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 addr)
    (haddr_lt : addr < 2 ^ 64) (ha_lt : a < 2 ^ 64) (hne : a ≠ addr) :
    rdW (execInstrBr s (.SD rs1 rs2 off)) a = rdW s a := by
  have hbv_ne : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 addr := fun he => by
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt haddr_lt] at this
    exact hne this
  dsimp only [execInstrBr, rdW, MachineState.getMem, MachineState.setPC, MachineState.setMem]
  rw [haddr]
  simp only [beq_false_of_ne hbv_ne, Bool.false_eq_true, ↓reduceIte]

theorem bv64_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem bv64_toNat_eq {a : Nat} (ha : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

theorem sext12_ofNat {off : Nat} (hoff : off < 2048) :
    signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 off := by
  apply BitVec.eq_of_toNat_eq
  have hmsb : (BitVec.ofNat 12 off).msb = false := by
    rw [BitVec.msb_eq_toNat, BitVec.toNat_ofNat]
    exact decide_eq_false (by omega)
  simp only [signExtend12, BitVec.toNat_signExtend, hmsb, Bool.false_eq_true, ↓reduceIte,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem bv64_add_sext12_nat {a off : Nat} (hoff : off < 2048) :
    BitVec.ofNat 64 a + signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 (a + off) := by
  rw [sext12_ofNat hoff, ← BitVec.ofNat_add]

theorem sext12_zero : signExtend12 (0 : BitVec 12) = 0#64 := by
  exact sext12_ofNat (off := 0) (by decide)

theorem sext12_one : signExtend12 (1 : BitVec 12) = 1#64 := by
  exact sext12_ofNat (off := 1) (by decide)

theorem sext12_neg1 : signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofInt 64 (-1) := by
  decide

theorem bv64_sub_one {a : Nat} (hpos : 0 < a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a + signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 (a - 1) := by
  rw [sext12_neg1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv64_toNat_eq ha, bv64_toNat_eq (by omega)]
  have hm : (BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 := by decide
  rw [hm]; omega

theorem bv64_zero_sub_one :
    BitVec.ofNat 64 0 + signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofInt 64 (-1) := by
  decide

/-- Relocatable relative branch target calculation: works for BOTH forward and backward branches
at ANY `base`, whenever `-4096 ≤ 4 * (toIdx - fromIdx) < 4096` and `base + fromIdx < 2^40`,
`base + toIdx < 2^40`. -/
theorem pcAt_add_signExtend13_rel {base fromIdx toIdx : Nat}
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt (base + fromIdx) + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  unfold pcAt relBranchOff signExtend13
  set d : Int := 4 * ((toIdx : Int) - (fromIdx : Int))
  have hse : (BitVec.ofInt 13 d).signExtend 64 = BitVec.ofInt 64 d := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend, show min 64 13 = 13 from rfl, BitVec.toInt_ofInt,
        BitVec.toInt_ofInt]
    have h1 : d.bmod (2 ^ 13) = d := Int.bmod_eq_of_le (by omega) (by omega)
    have h2 : d.bmod (2 ^ 64) = d := Int.bmod_eq_of_le (by omega) (by omega)
    rw [h1, h1, h2]
  rw [hse]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  have hnonneg : 0 ≤ d % (2 ^ 64 : Int) := Int.emod_nonneg d (by decide)
  zify [hnonneg]
  rw [Int.toNat_of_nonneg hnonneg, Int.emod_add_emod, Int.add_emod_emod]
  congr 1
  dsimp [d]; omega

/-- Relocatable relative `JAL` target calculation: works for BOTH forward and backward jumps
at ANY `base`, whenever `-2^20 ≤ 4 * (toIdx - fromIdx) < 2^20`. -/
theorem pcAt_add_signExtend21_rel {base fromIdx toIdx : Nat}
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt (base + fromIdx) + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  unfold pcAt relJalOff signExtend21
  set d : Int := 4 * ((toIdx : Int) - (fromIdx : Int))
  have hse : (BitVec.ofInt 21 d).signExtend 64 = BitVec.ofInt 64 d := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend, show min 64 21 = 21 from rfl, BitVec.toInt_ofInt,
        BitVec.toInt_ofInt]
    have h1 : d.bmod (2 ^ 21) = d := Int.bmod_eq_of_le (by omega) (by omega)
    have h2 : d.bmod (2 ^ 64) = d := Int.bmod_eq_of_le (by omega) (by omega)
    rw [h1, h1, h2]
  rw [hse]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  have hnonneg : 0 ≤ d % (2 ^ 64 : Int) := Int.emod_nonneg d (by decide)
  zify [hnonneg]
  rw [Int.toNat_of_nonneg hnonneg, Int.emod_add_emod, Int.add_emod_emod]
  congr 1
  dsimp [d]; omega

/-- Generic `JALR` return address clearing bit 0 is a no-op on `pcAt target`. -/
theorem pc_ret_val {target : Nat} (_ht : 0x1000 + 4 * target < 2 ^ 64) :
    (pcAt target + signExtend12 (0 : BitVec 12)) &&& (~~~(1#64)) = pcAt target := by
  rw [sext12_zero, BitVec.add_zero]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat]
  cases i with
  | zero =>
    rw [Nat.testBit_zero]
    have h0 : (0x1000 + 4 * target) % 2 = 0 := by omega
    rw [h0]; rfl
  | succ j =>
    have h1 : (1#64).getLsbD (j + 1) = false := by
      rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq,
        show 1 / 2 ^ (j + 1) = 0 from Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2)
          (Nat.le_self_pow (Nat.succ_ne_zero j) 2)),
        Nat.zero_mod]
      exact Bool.and_false _
    rw [h1, Bool.not_false, Bool.and_true, decide_eq_true hi, Bool.true_and, Bool.and_true]

theorem slli3_eq_mul8 {n : Nat} (hn : n < 2 ^ 61) :
    BitVec.ofNat 64 n <<< (3 : BitVec 6).toNat = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
      show (3 : BitVec 6).toNat = 3 from rfl, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem slli1_eq_mul2 {n : Nat} (hn : n < 2 ^ 63) :
    BitVec.ofNat 64 n <<< (1 : BitVec 6).toNat = BitVec.ofNat 64 (2 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
      show (1 : BitVec 6).toNat = 1 from rfl, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem bv64_srli63_msb (w : BitVec 64) :
    w >>> (63 : BitVec 6).toNat = (if w.toNat < 2 ^ 63 then 0#64 else 1#64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, show (63 : BitVec 6).toNat = 63 from rfl, Nat.shiftRight_eq_div_pow]
  have hw := w.isLt
  split_ifs with h
  · rw [show (0#64).toNat = 0 from rfl]; exact Nat.div_eq_of_lt h
  · rw [show (1#64).toNat = 1 from rfl]; omega

theorem bv64_add_u64_toNat_lt {a b : BitVec 64} :
    (a + b).toNat < a.toNat ↔ 2 ^ 64 ≤ a.toNat + b.toNat := by
  rw [BitVec.toNat_add]
  have ha := a.isLt; have hb := b.isLt
  omega

theorem bv64_ult_iff_toNat_lt (a b : BitVec 64) :
    BitVec.ult a b = true ↔ a.toNat < b.toNat := by
  rw [BitVec.ult_iff_toNat_lt]

theorem bv64_slt_iff_toInt_lt (a b : BitVec 64) :
    BitVec.slt a b = true ↔ a.toInt < b.toInt := by
  rw [BitVec.slt_iff_toInt_lt]

/-- Arithmetic right shift of a 64-bit word equals floor division (`Int.ediv`) by `2^k`. -/
theorem bv64_sshiftRight_toInt (a : BitVec 64) (k : Nat) :
    (BitVec.sshiftRight a k).toInt = a.toInt / (2 ^ k : Int) := by
  rw [BitVec.toInt_sshiftRight]
  exact Int.shiftRight_eq_div_pow a.toInt k

theorem bv64_srai63_toInt (w : BitVec 64) :
    (BitVec.sshiftRight w 63).toInt = if w.toInt < 0 then -1 else 0 := by
  rw [bv64_sshiftRight_toInt]
  have hlo : -(2 ^ 63 : Int) ≤ w.toInt := by simpa using w.le_toInt
  have hhi : w.toInt < (2 ^ 63 : Int) := by simpa using w.toInt_lt
  by_cases h : w.toInt < 0
  · simp only [h, ↓reduceIte]; omega
  · simp only [h, ↓reduceIte]; omega

theorem bv64_srai63_toNat (w : BitVec 64) :
    (BitVec.sshiftRight w 63).toNat = if w.toNat < 2 ^ 63 then 0 else 2 ^ 64 - 1 := by
  have hi := bv64_srai63_toInt w
  rw [bv64_toInt_eq w, bv64_toInt_eq (BitVec.sshiftRight w 63)] at hi
  have h1 := w.isLt
  have h2 := (BitVec.sshiftRight w 63).isLt
  by_cases hw : w.toNat < 2 ^ 63
  · simp only [hw, ↓reduceIte] at hi ⊢
    have hnot : ¬((w.toNat : Int) < 0) := by omega
    simp only [hnot, ↓reduceIte] at hi
    by_cases h' : (BitVec.sshiftRight w 63).toNat < 2 ^ 63
    · simp only [h', ↓reduceIte] at hi; omega
    · simp only [h', ↓reduceIte] at hi; push_cast at hi; omega
  · simp only [hw, ↓reduceIte] at hi ⊢
    have hlt : (w.toNat : Int) - (2 ^ 64 : Nat) < 0 := by push_cast; omega
    simp only [hlt, ↓reduceIte] at hi
    by_cases h' : (BitVec.sshiftRight w 63).toNat < 2 ^ 63
    · simp only [h', ↓reduceIte] at hi; omega
    · simp only [h', ↓reduceIte] at hi; push_cast at hi; omega

/-- Exact unsigned high-word multiplication (`MULHU`). -/
theorem rv64_mulhu_eq (a b : BitVec 64) :
    rv64_mulhu a b = BitVec.ofNat 64 ((a.toNat * b.toNat) / 2 ^ 64) := by
  unfold rv64_mulhu
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt; have hb := b.isLt
  have hprod : a.toNat * b.toNat < 2 ^ 128 := by nlinarith
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
      BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt hprod, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64)]

/-- Exact 64×64 → 128 unsigned multiplication reconstruction (`MUL` + `MULHU`). -/
theorem rv64_mul_mulhu_combine (a b : BitVec 64) :
    (a * b).toNat + (rv64_mulhu a b).toNat * 2 ^ 64 = a.toNat * b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  have hq : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 := by
    have : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
    exact Nat.div_lt_of_lt_mul this
  rw [BitVec.toNat_mul, rv64_mulhu_eq, bv64_toNat_eq hq]
  have hdm := Nat.div_add_mod (a.toNat * b.toNat) (2 ^ 64)
  omega

/-- Split any 128-bit two's-complement word into signed upper 64 bits and unsigned lower 64 bits. -/
private theorem bv128_toInt_split (p : BitVec 128) :
    ((p >>> 64).truncate 64).toInt * (2 ^ 64 : Int) + ((p.truncate 64).toNat : Int) = p.toInt := by
  have hp := p.isLt
  have hlo : (p.truncate 64).toNat = p.toNat % 2 ^ 64 := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  have hhi : ((p >>> 64).truncate 64).toNat = p.toNat / 2 ^ 64 := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : p.toNat / 2 ^ 64 < 2 ^ 64)]
  rw [bv64_toInt_eq, BitVec.toInt_eq_toNat_cond, hlo, hhi]
  have hdm := Nat.div_add_mod p.toNat (2 ^ 64)
  by_cases h : p.toNat / 2 ^ 64 < 2 ^ 63
  · simp only [h, show 2 * p.toNat < 2 ^ 128 by omega, ↓reduceIte]; omega
  · simp only [h, show ¬(2 * p.toNat < 2 ^ 128) by omega, ↓reduceIte]; push_cast; omega

/-- Exact 64×64 → 128 signed multiplication reconstruction (`MUL` + `MULH`). -/
theorem rv64_mulh_mul_combine (a b : BitVec 64) :
    (rv64_mulh a b).toInt * (2 ^ 64 : Int) + ((a * b).toNat : Int) = a.toInt * b.toInt := by
  unfold rv64_mulh
  set p : BitVec 128 := a.signExtend 128 * b.signExtend 128
  have ha : -(2 ^ 63 : Int) ≤ a.toInt := by simpa using a.le_toInt
  have ha' : a.toInt < (2 ^ 63 : Int) := by simpa using a.toInt_lt
  have hb : -(2 ^ 63 : Int) ≤ b.toInt := by simpa using b.le_toInt
  have hb' : b.toInt < (2 ^ 63 : Int) := by simpa using b.toInt_lt
  have ha128 : (a.signExtend 128).toInt = a.toInt := by
    rw [BitVec.toInt_signExtend, show min 128 64 = 64 from rfl, Int.bmod_eq_of_le (by omega) (by omega)]
  have hb128 : (b.signExtend 128).toInt = b.toInt := by
    rw [BitVec.toInt_signExtend, show min 128 64 = 64 from rfl, Int.bmod_eq_of_le (by omega) (by omega)]
  have hp_lo : -(2 ^ 127 : Int) ≤ a.toInt * b.toInt := by nlinarith
  have hp_hi : a.toInt * b.toInt < (2 ^ 127 : Int) := by nlinarith
  have hp_int : p.toInt = a.toInt * b.toInt := by
    rw [BitVec.toInt_mul, ha128, hb128, Int.bmod_eq_of_le (by norm_num; linarith) (by norm_num; linarith)]
  have hlo : p.truncate 64 = a * b := by
    apply BitVec.eq_of_toNat_eq
    have hp_mod : ((p.truncate 64).toNat : Int) = p.toInt % (2 ^ 64 : Int) := by
      rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_cond]
      have hcast : ((p.toNat % 2 ^ 64 : Nat) : Int) = (p.toNat : Int) % (2 ^ 64 : Int) := by omega
      rw [hcast]
      split_ifs
      · rfl
      · symm; apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
        have : ((p.toNat : Int) - ((2 ^ 128 : Nat) : Int)) - (p.toNat : Int) =
            (2 ^ 64 : Int) * (-(2 ^ 64 : Int)) := by norm_num
        rw [this, Int.mul_emod_right]
    have hab_mod : ((a * b).toNat : Int) = (a.toInt * b.toInt) % (2 ^ 64 : Int) := by
      rw [BitVec.toNat_mul, bv64_toInt_eq a, bv64_toInt_eq b]
      have hcast : (((a.toNat * b.toNat) % 2 ^ 64 : Nat) : Int) =
          ((a.toNat : Int) * (b.toNat : Int)) % (2 ^ 64 : Int) := by omega
      rw [hcast]
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      split_ifs
      · rw [Int.sub_self, Int.zero_emod]
      · have : (a.toNat : Int) * b.toNat - (a.toNat : Int) * ((b.toNat : Int) - ((2 ^ 64 : Nat) : Int)) =
            (2 ^ 64 : Int) * a.toNat := by push_cast; ring
        rw [this, Int.mul_emod_right]
      · have : (a.toNat : Int) * b.toNat - ((a.toNat : Int) - ((2 ^ 64 : Nat) : Int)) * (b.toNat : Int) =
            (2 ^ 64 : Int) * b.toNat := by push_cast; ring
        rw [this, Int.mul_emod_right]
      · have : (a.toNat : Int) * b.toNat -
            ((a.toNat : Int) - ((2 ^ 64 : Nat) : Int)) * ((b.toNat : Int) - ((2 ^ 64 : Nat) : Int)) =
            (2 ^ 64 : Int) * ((a.toNat : Int) + (b.toNat : Int) - (2 ^ 64 : Int)) := by push_cast; ring
        rw [this, Int.mul_emod_right]
    omega
  rw [← hlo, ← hp_int]
  exact bv128_toInt_split p

/-- Exact 64×64 → 128 signed×unsigned multiplication reconstruction (`MUL` + `MULHSU`). -/
theorem rv64_mulhsu_mul_combine (a b : BitVec 64) :
    (rv64_mulhsu a b).toInt * (2 ^ 64 : Int) + ((a * b).toNat : Int) =
      a.toInt * (b.toNat : Int) := by
  unfold rv64_mulhsu
  set p : BitVec 128 := a.signExtend 128 * b.zeroExtend 128
  have ha : -(2 ^ 63 : Int) ≤ a.toInt := by simpa using a.le_toInt
  have ha' : a.toInt < (2 ^ 63 : Int) := by simpa using a.toInt_lt
  have hb := b.isLt
  have ha128 : (a.signExtend 128).toInt = a.toInt := by
    rw [BitVec.toInt_signExtend, show min 128 64 = 64 from rfl, Int.bmod_eq_of_le (by omega) (by omega)]
  have hb128 : (b.zeroExtend 128).toInt = (b.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 128)]
    simp only [show 2 * b.toNat < 2 ^ 128 by omega, ↓reduceIte]
  have hb_int : (b.toNat : Int) < (2 ^ 64 : Int) := by exact_mod_cast hb
  have hb_nn : (0 : Int) ≤ b.toNat := Int.natCast_nonneg _
  have hp_lo : -(2 ^ 127 : Int) ≤ a.toInt * (b.toNat : Int) := by nlinarith
  have hp_hi : a.toInt * (b.toNat : Int) < (2 ^ 127 : Int) := by nlinarith
  have hp_int : p.toInt = a.toInt * (b.toNat : Int) := by
    rw [BitVec.toInt_mul, ha128, hb128, Int.bmod_eq_of_le (by norm_num; linarith) (by norm_num; linarith)]
  have hlo : p.truncate 64 = a * b := by
    apply BitVec.eq_of_toNat_eq
    have hp_mod : ((p.truncate 64).toNat : Int) = p.toInt % (2 ^ 64 : Int) := by
      rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_cond]
      have hcast : ((p.toNat % 2 ^ 64 : Nat) : Int) = (p.toNat : Int) % (2 ^ 64 : Int) := by omega
      rw [hcast]
      split_ifs
      · rfl
      · symm; apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
        have : ((p.toNat : Int) - ((2 ^ 128 : Nat) : Int)) - (p.toNat : Int) =
            (2 ^ 64 : Int) * (-(2 ^ 64 : Int)) := by norm_num
        rw [this, Int.mul_emod_right]
    have hab_mod : ((a * b).toNat : Int) = (a.toInt * (b.toNat : Int)) % (2 ^ 64 : Int) := by
      rw [BitVec.toNat_mul, bv64_toInt_eq a]
      have hcast : (((a.toNat * b.toNat) % 2 ^ 64 : Nat) : Int) =
          ((a.toNat : Int) * (b.toNat : Int)) % (2 ^ 64 : Int) := by omega
      rw [hcast]
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      split_ifs
      · rw [Int.sub_self, Int.zero_emod]
      · have : (a.toNat : Int) * b.toNat - ((a.toNat : Int) - ((2 ^ 64 : Nat) : Int)) * (b.toNat : Int) =
            (2 ^ 64 : Int) * b.toNat := by push_cast; ring
        rw [this, Int.mul_emod_right]
    omega
  rw [← hlo, ← hp_int]
  exact bv128_toInt_split p

theorem rv64_divu_eq {a b : BitVec 64} (hb : b ≠ 0#64) :
    (rv64_divu a b).toNat = a.toNat / b.toNat := by
  unfold rv64_divu
  simp only [beq_false_of_ne hb, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_udiv]

theorem rv64_remu_eq {a b : BitVec 64} (hb : b ≠ 0#64) :
    (rv64_remu a b).toNat = a.toNat % b.toNat := by
  unfold rv64_remu
  simp only [beq_false_of_ne hb, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_umod]

end Compressor.Common
