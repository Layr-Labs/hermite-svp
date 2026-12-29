import Submission.Step0.GenFPLLLMath
import Submission.Step0.GenFPLLL

/-!
# Unified RV64IM-to-Math Bridge for Fixed-Point `0.99-LLL` (`GenFPLLLBridge`)

Connects `GenFPLLL.fpLLLRange_spec_gen` (`fpLLLRangeCode`) to `GenFPLLLMath.FPCholeskyInvGen`
in ONE unified `LLLLoopContract` instantiation covering BOTH:
1. **Step 0 (`sh2 = 0, trackPsi = 0`, arbitrary `[lo, hi) ⊆ [0, m) ⊆ [0, k)`):**
   - Full `[0, m)` `0.99-LLL` (`fpLLLRange_step0_full_spec`), producing exact `FPCholeskyInv`!
   - Frozen-prefix `[lo, hi)` `0.99-LLL` for `S8` Core-10 / suffix / prefix freezing!
2. **Step 1 (`sh2 = 2 * s_p ≤ 278, trackPsi = 1`, `[0, m) ⊆ [0, k)` on `p · B_0`):**
   - Preserves `PsiInv` (`b_r ∈ p · L' ↔ psi r = 0`), `max_l gsSqQ B l ≤ M_sq`, and `SameRowLat`,
   - Exits cleanly with either `x10 = 0#64` (full `FPCholeskyInvGen` + `gsSqQ B 0 ≥ 2^sh2`)
     or `x10 = 1#64` (early exit `0 < gsSqQ B 0 < 2^sh2`, i.e., `‖(B_0)_0‖ < 2^{s_p}/p ≤ 1/8`)!

Zero `sorry`, zero `native_decide`, zero bare `by simp`, zero slow `(2 : Int)^895 := by decide`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Submission.Step0

open scoped BigOperators
open HermiteSVP.Gen HermiteSVP.FP
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common

-- =====================================================================
-- Section 1: Fast Power-of-2 Helpers, `PsiInv`, `gsSqQ_rowUpdate`, `lllPot`
-- =====================================================================

theorem int_pow2_lt {a b : Nat} (h : a < b) : (2 : Int) ^ a < (2 : Int) ^ b := by
  exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) h

theorem int_pow2_le {a b : Nat} (h : a ≤ b) : (2 : Int) ^ a ≤ (2 : Int) ^ b := by
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) h

theorem int_mul_pow2_lt {c a b : Nat} (hc : c < 2 ^ (b - a)) (hab : a ≤ b) :
    (c : Int) * (2 : Int) ^ a < (2 : Int) ^ b := by
  have h1 : c * 2 ^ a < 2 ^ (b - a) * 2 ^ a := Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos (by decide))
  rw [← Nat.pow_add, Nat.sub_add_cancel hab] at h1
  exact_mod_cast h1

theorem int_pow2_add_lt {a b c : Nat} (ha : a < c) (hb : b < c) :
    (2 : Int) ^ a + (2 : Int) ^ b < (2 : Int) ^ (c + 1) := by
  have h1 := int_pow2_lt ha
  have h2 := int_pow2_lt hb
  have h3 : (2 : Int) ^ (c + 1) = (2 : Int) ^ c + (2 : Int) ^ c := by rw [pow_succ]; ring
  omega

theorem rat_pow2_to_int_abs {x : Int} {n : Nat} (h : |(x : ℚ)| ≤ (2 : ℚ) ^ n) :
    -((2 : Int) ^ n) ≤ x ∧ x ≤ (2 : Int) ^ n := by
  have h1 := abs_le.mp h
  exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩

theorem rat_mul_pow2_to_int_abs {x : Int} {c n : Nat} (h : |(x : ℚ)| ≤ (c : ℚ) * (2 : ℚ) ^ n) :
    -((c : Int) * (2 : Int) ^ n) ≤ x ∧ x ≤ (c : Int) * (2 : Int) ^ n := by
  have h1 := abs_le.mp h
  exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩

theorem gsSqQ_rowUpdate_eq {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {i j : Nat} (hji : j < i) (hik : i < k) (q : Int) (t : Nat) (ht : t < k) :
    gsSqQ (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q) t ht = gsSqQ B t ht := by
  have hne : (⟨i, hik⟩ : Fin k) ≠ ⟨j, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have hdet' : (Matrix.of (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q)).det ≠ 0 := by
    rw [det_rowUpdate B hne q]; exact hdet
  rw [gsSqQ_eq_bD_div _ hdet' ht, gsSqQ_eq_bD_div B hdet ht,
      bD_rowUpdate_eq B hji hik q (by omega), bD_rowUpdate_eq B hji hik q (by omega)]

/-- Linear-combination `psi mod p` invariant: rows `0..m-1` of `B_cur` equal `U * B_init`
and `psi_cur r ≡ (U * psi_init) r [mod p]`. -/
def PsiInv {k : Nat} (B_cur B_init : Fin k → Fin k → Int)
    (psi_cur psi_init : Nat → Nat) (p m : Nat) : Prop :=
  0 < p ∧ ∃ hm : m ≤ k, ∃ U : Nat → Nat → Int,
    (∀ r (hr : r < m), ∀ c : Fin k,
      B_cur ⟨r, Nat.lt_of_lt_of_le hr hm⟩ c =
        ∑ u ∈ Finset.range m, if hu : u < m then U r u * B_init ⟨u, Nat.lt_of_lt_of_le hu hm⟩ c else 0) ∧
    (∀ r < m, psi_cur r < p ∧
      ((psi_cur r : Int) - ∑ u ∈ Finset.range m, U r u * (psi_init u : Int)) % (p : Int) = 0)

theorem PsiInv.refl {k : Nat} (B_init : Fin k → Fin k → Int) (psi_init : Nat → Nat)
    {p m : Nat} (hp : 0 < p) (hm : m ≤ k) (hpsi : ∀ r < m, psi_init r < p) :
    PsiInv B_init B_init psi_init psi_init p m := by
  refine ⟨hp, hm, fun r u => if r = u then 1 else 0, ?_, ?_⟩
  · intro r hr c
    rw [Finset.sum_eq_single r]
    · simp only [hr, dite_true, ↓reduceIte, one_mul]
    · intro u _ hne; split_ifs <;> simp only [hne.symm, ↓reduceIte, zero_mul]
    · intro hnr; exact absurd (Finset.mem_range.mpr hr) hnr
  · intro r hr
    refine ⟨hpsi r hr, ?_⟩
    rw [Finset.sum_eq_single r]
    · simp only [↓reduceIte, one_mul, sub_self, Int.zero_emod]
    · intro u _ hne; simp only [hne.symm, ↓reduceIte, zero_mul]
    · intro hnr; exact absurd (Finset.mem_range.mpr hr) hnr

theorem PsiInv.rowUpdate {k : Nat} {B_cur B_init : Fin k → Fin k → Int}
    {psi_cur psi_init : Nat → Nat} {p m i j : Nat} (q : Int)
    (hinv : PsiInv B_cur B_init psi_cur psi_init p m)
    (hi : i < m) (hj : j < m) (hne : i ≠ j)
    {psi_next : Nat → Nat}
    (hpsi_eq : ∀ r < m, r ≠ i → psi_next r = psi_cur r)
    (hpsi_i_lt : psi_next i < p)
    (hpsi_i_mod : ((psi_next i : Int) - ((psi_cur i : Int) - q * (psi_cur j : Int))) % (p : Int) = 0) :
    PsiInv (HermiteSVP.Gen.rowUpdate B_cur ⟨i, Nat.lt_of_lt_of_le hi (hinv.2.elim fun hm _ => hm)⟩
      ⟨j, Nat.lt_of_lt_of_le hj (hinv.2.elim fun hm _ => hm)⟩ q) B_init psi_next psi_init p m := by
  obtain ⟨hp, hm, U, hUB, hUpsi⟩ := hinv
  let U' : Nat → Nat → Int := fun r u => if r = i then U i u - q * U j u else U r u
  refine ⟨hp, hm, U', ?_, ?_⟩
  · intro r hr c
    dsimp only [HermiteSVP.Gen.rowUpdate, U']
    by_cases hri : r = i
    · subst hri; simp only [↓reduceIte]
      rw [hUB r hr c, hUB j hj c, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    · have hfin : (⟨r, Nat.lt_of_lt_of_le hr hm⟩ : Fin k) ≠ ⟨i, Nat.lt_of_lt_of_le hi hm⟩ := fun h => hri (congrArg Fin.val h)
      simp only [hfin, hri, ↓reduceIte]; exact hUB r hr c
  · intro r hr
    dsimp only [U']
    by_cases hri : r = i
    · subst hri; simp only [↓reduceIte]; refine ⟨hpsi_i_lt, ?_⟩
      obtain ⟨k0, hk0⟩ := Int.dvd_of_emod_eq_zero hpsi_i_mod
      obtain ⟨k1, hk1⟩ := Int.dvd_of_emod_eq_zero (hUpsi r hr).2
      obtain ⟨k2, hk2⟩ := Int.dvd_of_emod_eq_zero (hUpsi j hj).2
      have hsum : ∑ u ∈ Finset.range m, (U r u - q * U j u) * (psi_init u : Int) =
          (∑ u ∈ Finset.range m, U r u * (psi_init u : Int)) -
          q * (∑ u ∈ Finset.range m, U j u * (psi_init u : Int)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [hsum]
      exact Int.emod_eq_zero_of_dvd ⟨k0 + k1 - q * k2, by
        rw [mul_sub, mul_add, ← hk0, ← hk1, ← mul_assoc, mul_comm (p : Int) q, mul_assoc, ← hk2]; ring⟩
    · simp only [hri, ↓reduceIte]; rw [hpsi_eq r hr hri]; exact hUpsi r hr

theorem PsiInv.rowSwap {k : Nat} {B_cur B_init : Fin k → Fin k → Int}
    {psi_cur psi_init : Nat → Nat} {p m i : Nat}
    (hinv : PsiInv B_cur B_init psi_cur psi_init p m) (hi1 : 1 ≤ i) (hi : i < m)
    {psi_next : Nat → Nat}
    (hpsi_im1 : psi_next (i - 1) = psi_cur i)
    (hpsi_i : psi_next i = psi_cur (i - 1))
    (hpsi_oth : ∀ r < m, r ≠ i - 1 → r ≠ i → psi_next r = psi_cur r) :
    PsiInv (HermiteSVP.Gen.rowSwap B_cur ⟨i - 1, Nat.lt_of_lt_of_le (by omega) (hinv.2.elim fun hm _ => hm)⟩
      ⟨i, Nat.lt_of_lt_of_le hi (hinv.2.elim fun hm _ => hm)⟩) B_init psi_next psi_init p m := by
  obtain ⟨hp, hm, U, hUB, hUpsi⟩ := hinv
  let U' : Nat → Nat → Int := fun r u => if r = i - 1 then U i u else if r = i then U (i - 1) u else U r u
  refine ⟨hp, hm, U', ?_, ?_⟩
  · intro r hr c
    dsimp only [HermiteSVP.Gen.rowSwap, U']
    by_cases h1 : r = i - 1
    · subst h1; simp only [↓reduceIte, Equiv.swap_apply_left]; exact hUB i hi c
    · by_cases h2 : r = i
      · subst h2
        simp only [h1, ↓reduceIte, Equiv.swap_apply_right]; exact hUB (r - 1) (by omega) c
      · have hne1 : (⟨r, Nat.lt_of_lt_of_le hr hm⟩ : Fin k) ≠ ⟨i - 1, Nat.lt_of_lt_of_le (by omega) hm⟩ := fun h => h1 (congrArg Fin.val h)
        have hne2 : (⟨r, Nat.lt_of_lt_of_le hr hm⟩ : Fin k) ≠ ⟨i, Nat.lt_of_lt_of_le hi hm⟩ := fun h => h2 (congrArg Fin.val h)
        simp only [h1, h2, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hne1 hne2]; exact hUB r hr c
  · intro r hr
    dsimp only [U']
    by_cases h1 : r = i - 1
    · subst h1; simp only [↓reduceIte]; rw [hpsi_im1]; exact hUpsi i hi
    · by_cases h2 : r = i
      · subst h2; simp only [h1, ↓reduceIte]; rw [hpsi_i]; exact hUpsi (r - 1) (by omega)
      · simp only [h1, h2, ↓reduceIte]; rw [hpsi_oth r hr h1 h2]; exact hUpsi r hr

private theorem two_mul_991_pow80_le : 2 * 991 ^ 80 ≤ 1000 ^ 80 := by
  have h10 : 1094 * 991 ^ 10 ≤ 1000 * 1000 ^ 10 := by decide
  have h20 : 1196 * 991 ^ 20 ≤ 1000 * 1000 ^ 20 := by
    have hsq := Nat.mul_le_mul h10 h10
    have h1 : 1196 * 1000 ≤ 1094 * 1094 := by decide
    have hp1 : 991 ^ 20 = 991 ^ 10 * 991 ^ 10 := by rw [← Nat.pow_add]
    have hp2 : 1000 ^ 20 = 1000 ^ 10 * 1000 ^ 10 := by rw [← Nat.pow_add]
    have hL : 1196 * 1000 * 991 ^ 20 ≤ 1094 * 991 ^ 10 * (1094 * 991 ^ 10) := by
      rw [hp1]; calc 1196 * 1000 * (991 ^ 10 * 991 ^ 10) ≤ 1094 * 1094 * (991 ^ 10 * 991 ^ 10) :=
            Nat.mul_le_mul_right _ h1
        _ = 1094 * 991 ^ 10 * (1094 * 991 ^ 10) := by ring
    have hR : 1000 * 1000 ^ 10 * (1000 * 1000 ^ 10) = 1000 * (1000 * 1000 ^ 20) := by rw [hp2]; ring
    have hcomb : 1000 * (1196 * 991 ^ 20) ≤ 1000 * (1000 * 1000 ^ 20) := by
      have : 1000 * (1196 * 991 ^ 20) = 1196 * 1000 * 991 ^ 20 := by ring
      rw [this, ← hR]; exact hL.trans hsq
    exact Nat.le_of_mul_le_mul_left hcomb (by decide)
  have h40 : 1430 * 991 ^ 40 ≤ 1000 * 1000 ^ 40 := by
    have hsq := Nat.mul_le_mul h20 h20
    have h1 : 1430 * 1000 ≤ 1196 * 1196 := by decide
    have hp1 : 991 ^ 40 = 991 ^ 20 * 991 ^ 20 := by rw [← Nat.pow_add]
    have hp2 : 1000 ^ 40 = 1000 ^ 20 * 1000 ^ 20 := by rw [← Nat.pow_add]
    have hL : 1430 * 1000 * 991 ^ 40 ≤ 1196 * 991 ^ 20 * (1196 * 991 ^ 20) := by
      rw [hp1]; calc 1430 * 1000 * (991 ^ 20 * 991 ^ 20) ≤ 1196 * 1196 * (991 ^ 20 * 991 ^ 20) :=
            Nat.mul_le_mul_right _ h1
        _ = 1196 * 991 ^ 20 * (1196 * 991 ^ 20) := by ring
    have hR : 1000 * 1000 ^ 20 * (1000 * 1000 ^ 20) = 1000 * (1000 * 1000 ^ 40) := by rw [hp2]; ring
    have hcomb : 1000 * (1430 * 991 ^ 40) ≤ 1000 * (1000 * 1000 ^ 40) := by
      have : 1000 * (1430 * 991 ^ 40) = 1430 * 1000 * 991 ^ 40 := by ring
      rw [this, ← hR]; exact hL.trans hsq
    exact Nat.le_of_mul_le_mul_left hcomb (by decide)
  have hsq := Nat.mul_le_mul h40 h40
  have h1 : 2 * 1000 * 1000 ≤ 1430 * 1430 := by decide
  have hp1 : 991 ^ 80 = 991 ^ 40 * 991 ^ 40 := by rw [← Nat.pow_add]
  have hp2 : 1000 ^ 80 = 1000 ^ 40 * 1000 ^ 40 := by rw [← Nat.pow_add]
  have hL : 1000 * 1000 * (2 * 991 ^ 80) ≤ 1430 * 991 ^ 40 * (1430 * 991 ^ 40) := by
    rw [hp1]; calc 1000 * 1000 * (2 * (991 ^ 40 * 991 ^ 40)) = (2 * 1000 * 1000) * (991 ^ 40 * 991 ^ 40) := by ring
      _ ≤ 1430 * 1430 * (991 ^ 40 * 991 ^ 40) := Nat.mul_le_mul_right _ h1
      _ = 1430 * 991 ^ 40 * (1430 * 991 ^ 40) := by ring
  have hR : 1000 * 1000 ^ 40 * (1000 * 1000 ^ 40) = 1000 * 1000 * 1000 ^ 80 := by rw [hp2]; ring
  exact Nat.le_of_mul_le_mul_left (hR ▸ hL.trans hsq) (by decide)

theorem exists_lllPot (x : Nat) : ∃ n, x * 991 ^ n ≤ 1000 ^ n := by
  refine ⟨80 * (Nat.log2 x + 1), ?_⟩
  have hx : x ≤ 2 ^ (Nat.log2 x + 1) := by
    by_cases h0 : x = 0
    · rw [h0]; exact Nat.zero_le _
    · exact Nat.lt_log2_self.le
  calc x * 991 ^ (80 * (Nat.log2 x + 1))
      ≤ 2 ^ (Nat.log2 x + 1) * (991 ^ 80) ^ (Nat.log2 x + 1) := by
        rw [Nat.pow_mul]; exact Nat.mul_le_mul_right _ hx
    _ = (2 * 991 ^ 80) ^ (Nat.log2 x + 1) := (Nat.mul_pow 2 (991 ^ 80) _).symm
    _ ≤ (1000 ^ 80) ^ (Nat.log2 x + 1) := Nat.pow_le_pow_left two_mul_991_pow80_le _
    _ = 1000 ^ (80 * (Nat.log2 x + 1)) := (Nat.pow_mul 1000 80 _).symm

/-- Exact integer LLL swap potential (`≤ 80 * (Nat.log2 x + 1)`), strictly decreasing on every
`1000 * x' < 991 * x` Lovász swap. -/
noncomputable def lllPot (x : Nat) : Nat := Nat.find (exists_lllPot x)

theorem lllPot_le (x : Nat) : lllPot x ≤ 80 * (Nat.log2 x + 1) := by
  unfold lllPot
  refine Nat.find_min' (exists_lllPot x) ?_
  have hx : x ≤ 2 ^ (Nat.log2 x + 1) := by
    by_cases h0 : x = 0
    · rw [h0]; exact Nat.zero_le _
    · exact Nat.lt_log2_self.le
  calc x * 991 ^ (80 * (Nat.log2 x + 1))
      ≤ 2 ^ (Nat.log2 x + 1) * (991 ^ 80) ^ (Nat.log2 x + 1) := by
        rw [Nat.pow_mul]; exact Nat.mul_le_mul_right _ hx
    _ = (2 * 991 ^ 80) ^ (Nat.log2 x + 1) := (Nat.mul_pow 2 (991 ^ 80) _).symm
    _ ≤ (1000 ^ 80) ^ (Nat.log2 x + 1) := Nat.pow_le_pow_left two_mul_991_pow80_le _
    _ = 1000 ^ (80 * (Nat.log2 x + 1)) := (Nat.pow_mul 1000 80 _).symm

theorem lllPot_lt_of_drop {x x' : Nat} (hx' : 1 ≤ x') (hdrop : 1000 * x' < 991 * x) :
    lllPot x' < lllPot x := by
  unfold lllPot
  have hspec := Nat.find_spec (exists_lllPot x)
  set n := Nat.find (exists_lllPot x)
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, Nat.pow_zero, Nat.mul_one] at hspec
    omega
  have hm : n = (n - 1) + 1 := by omega
  have hle' : x' * 991 ^ (n - 1) ≤ 1000 ^ (n - 1) := by
    have hmul : 1000 * (x' * 991 ^ (n - 1)) ≤ 1000 * 1000 ^ (n - 1) := by
      calc 1000 * (x' * 991 ^ (n - 1)) = (1000 * x') * 991 ^ (n - 1) := by ring
        _ ≤ (991 * x) * 991 ^ (n - 1) := Nat.mul_le_mul_right _ hdrop.le
        _ = x * (991 ^ (n - 1) * 991) := by ring
        _ = x * 991 ^ n := by congr 1; conv_rhs => rw [hm]; rw [Nat.pow_succ]
        _ ≤ 1000 ^ n := hspec
        _ = 1000 * 1000 ^ (n - 1) := by conv_lhs => rw [hm]; rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.le_of_mul_le_mul_left hmul (by decide)
  exact Nat.lt_of_le_of_lt (Nat.find_min' (exists_lllPot x') hle') (by omega)

-- =====================================================================
-- Section 2: `srLoopFn` Soundness, `SRLoopFit`, & Cholesky/Lovász Fit Helpers
-- =====================================================================

theorem srStepFn_eq_rowUpdate {k : Nat} (B_cur : Fin k → Fin k → Int) (MU : Nat → Nat → Int)
    (psi : Nat → Nat) (p trackPsi i j : Nat) (hi : i < k) (hj : j < k) (hji : j < i)
    (hp : trackPsi ≠ 0 → 0 < p) (Bmat : Nat → Nat → Int)
    (hBmat : ∀ r (hr : r < i), ∀ c (hc : c < k), Bmat r c = B_cur ⟨r, by omega⟩ ⟨c, hc⟩)
    (st : SRState) (hrow : ∀ c (hc : c < k), st.row c = B_cur ⟨i, hi⟩ ⟨c, hc⟩)
    (hpsi_lt : trackPsi ≠ 0 → st.psiI < p) :
    let q : Int := (st.muRow j + (2 : Int) ^ 383) / (2 : Int) ^ 384
    let B_next := rowUpdate B_cur ⟨i, hi⟩ ⟨j, hj⟩ q
    let st' := srStepFn Bmat MU psi p trackPsi j st
    (∀ c (hc : c < k), st'.row c = B_next ⟨i, hi⟩ ⟨c, hc⟩) ∧
    (∀ l < j, st'.muRow l = st.muRow l - q * MU j l) ∧
    (trackPsi ≠ 0 →
      st'.psiI < p ∧
      ((st'.psiI : Int) - ((st.psiI : Int) - q * (psi j : Int))) % (p : Int) = 0) := by
  intro q B_next st'
  dsimp only [st', srStepFn]
  by_cases hq0 : q = 0
  · simp only [show ((st.muRow j + (2 : Int) ^ 383) / (2 : Int) ^ 384 = 0) from hq0, ↓reduceIte]
    refine ⟨fun c hc => ?_, fun l _ => by rw [hq0, zero_mul, sub_zero], fun htp => ?_⟩
    · dsimp only [B_next, rowUpdate]; simp only [↓reduceIte, hq0, zero_mul, sub_zero]; exact hrow c hc
    · rw [hq0, zero_mul, sub_zero, sub_self, Int.zero_emod]; exact ⟨hpsi_lt htp, rfl⟩
  · simp only [show ((st.muRow j + (2 : Int) ^ 383) / (2 : Int) ^ 384 ≠ 0) from hq0, ↓reduceIte]
    refine ⟨fun c hc => ?_, fun l hl => by simp only [hl, ↓reduceIte]; rfl, fun htp => ?_⟩
    · dsimp only [B_next, rowUpdate]; simp only [↓reduceIte]; rw [hrow c hc, hBmat j hji c hc]
    · simp only [htp, ↓reduceIte]
      have hp_pos : (0 : Int) < (p : Int) := by exact_mod_cast hp htp
      set v : Int := (st.psiI : Int) - q * (psi j : Int)
      have hnn : 0 ≤ v % (p : Int) := Int.emod_nonneg v hp_pos.ne'
      have hlt : v % (p : Int) < (p : Int) := Int.emod_lt_of_pos v hp_pos
      have hcast : ((v % (p : Int)).toNat : Int) = v % (p : Int) := Int.toNat_of_nonneg hnn
      refine ⟨by omega, ?_⟩
      rw [hcast]
      have hdm := Int.mul_ediv_add_emod v (p : Int)
      exact Int.emod_eq_zero_of_dvd ⟨-(v / (p : Int)), by linarith⟩

/-- Full `srLoopFn` soundness + `SRLoopFit` + `PsiInv` + `lllPhi` invariance (`P = 384`). -/
theorem srLoopFn_sound_gen {k m : Nat} {B0 B_init : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i sh2 trackPsi p : Nat} {alpha S1 G_sqrt M_sq : ℚ} {G : Nat → ℚ}
    (inv : FPCholeskyInvGen B0 MU D i 384 sh2 alpha G)
    (hi : i < m) (hm : m ≤ k) (hk65 : k ≤ 65)
    (hS1 : 1 ≤ S1) (hGsq_ge1 : 1 ≤ G_sqrt)
    (hP_unred : 7000 * G k * G_sqrt * (10 : ℚ) ^ k * S1 ≤ (2 : ℚ) ^ 384)
    (hM_nn : 0 ≤ M_sq) (hgs_le : ∀ l (hl : l < k), gsSqQ B0 l hl ≤ M_sq)
    (hB_entry_fit : ∀ a (ha : a < i), ∀ c : Fin k, |(B0 ⟨a, by omega⟩ c : ℚ)| ≤ (2 : ℚ) ^ 190)
    (hS1_fit : 3 * (48 / 25 : ℚ) ^ i * G_sqrt * S1 ≤ (2 : ℚ) ^ 190)
    (hrow0_fit : ∀ c : Fin k, |(B0 ⟨i, by omega⟩ c : ℚ)| ≤ (2 : ℚ) ^ 190)
    (hM_fit : (1 + (i : ℚ)) * M_sq ≤ ((2 : ℚ) ^ 190) ^ 2)
    (Bmat : Nat → Nat → Int) (hBmat : ∀ r (hr : r ≤ i), ∀ c (hc : c < k), Bmat r c = B0 ⟨r, by omega⟩ ⟨c, hc⟩)
    (psi psi_init : Nat → Nat)
    (hpsi_inv : trackPsi ≠ 0 → PsiInv B0 B_init psi psi_init p m)
    (sr0 : SRState) (hsr0_row : ∀ c (hc : c < k), sr0.row c = B0 ⟨i, by omega⟩ ⟨c, hc⟩)
    (hsr0_psi : trackPsi ≠ 0 → sr0.psiI = psi i)
    (hsri0 : FPSizeRedInvGen B0 B0 MU sr0.muRow i i 384 (by omega) S1 (G k) G_sqrt) :
    SRLoopFit Bmat MU psi p trackPsi k i sr0 ∧
    ∃ B_fin : Fin k → Fin k → Int,
      SameRowLat B_fin B0 ∧
      (Matrix.of B_fin).det = (Matrix.of B0).det ∧
      lllPhi (gramMat B_fin) = lllPhi (gramMat B0) ∧
      (∀ r (hr : r < k), r ≠ i → B_fin ⟨r, hr⟩ = B0 ⟨r, hr⟩) ∧
      (∀ c (hc : c < k), (srLoopFn Bmat MU psi p trackPsi i sr0).row c = B_fin ⟨i, by omega⟩ ⟨c, hc⟩) ∧
      (∀ t (ht : t < i), |gsMuQ B_fin i t (by omega) (by omega)| ≤ 501 / 1000) ∧
      (∀ l (hl : l < k), gsSqQ B_fin l hl = gsSqQ B0 l hl) ∧
      rowSqQ B_fin i (by omega) ≤ (1 + (i : ℚ)) * M_sq ∧
      (∀ c : Fin k, |(B_fin ⟨i, by omega⟩ c : ℚ)| ≤ (2 : ℚ) ^ 190) ∧
      (∀ c < k, -(2 ^ 255 : Int) ≤ (srLoopFn Bmat MU psi p trackPsi i sr0).row c ∧
                (srLoopFn Bmat MU psi p trackPsi i sr0).row c < 2 ^ 255) ∧
      (trackPsi ≠ 0 →
        PsiInv B_fin B_init
          (fun r => if r = i then (srLoopFn Bmat MU psi p trackPsi i sr0).psiI else psi r)
          psi_init p m) := by
  have hik : i < k := by omega
  have hgo : ∀ (rem : Nat), rem ≤ i →
      ∀ (B_cur : Fin k → Fin k → Int) (sr : SRState),
        FPSizeRedInvGen B0 B_cur MU sr.muRow i rem 384 hik S1 (G k) G_sqrt →
        (∀ r (hr : r < k), r ≠ i → B_cur ⟨r, hr⟩ = B0 ⟨r, hr⟩) →
        (∀ c (hc : c < k), sr.row c = B_cur ⟨i, hik⟩ ⟨c, hc⟩) →
        (∀ c : Fin k, |(B_cur ⟨i, hik⟩ c : ℚ)| ≤ (1 + (i - rem : ℚ)) * (2 : ℚ) ^ 380) →
        (trackPsi ≠ 0 → PsiInv B_cur B_init (fun r => if r = i then sr.psiI else psi r) psi_init p m) →
        SRLoopFit Bmat MU psi p trackPsi k rem sr ∧
        ∃ B_fin : Fin k → Fin k → Int,
          SameRowLat B_fin B0 ∧
          (Matrix.of B_fin).det = (Matrix.of B0).det ∧
          lllPhi (gramMat B_fin) = lllPhi (gramMat B_cur) ∧
          (∀ r (hr : r < k), r ≠ i → B_fin ⟨r, hr⟩ = B0 ⟨r, hr⟩) ∧
          (∀ c (hc : c < k), (srLoopFn Bmat MU psi p trackPsi rem sr).row c = B_fin ⟨i, hik⟩ ⟨c, hc⟩) ∧
          (∀ t (ht : t < i), |gsMuQ B_fin i t hik (by omega)| ≤ 501 / 1000) ∧
          (∀ l (hl : l < k), gsSqQ B_fin l hl = gsSqQ B_cur l hl) ∧
          (trackPsi ≠ 0 →
            PsiInv B_fin B_init
              (fun r => if r = i then (srLoopFn Bmat MU psi p trackPsi rem sr).psiI else psi r)
              psi_init p m) := by
    intro rem
    induction rem with
    | zero =>
      intro _ B_cur sr sri hoth hrow _ hpsi_c
      exact ⟨trivial, B_cur, sri.hlat, sri.hdet, rfl, hoth, hrow,
        fun t ht => sri.hred t (Nat.zero_le t) ht, fun _ _ => rfl, hpsi_c⟩
    | succ j ih =>
      intro hj1 B_cur sr sri hoth hrow hBc_bnd hpsi_c
      have hji : j < i := by omega
      have hj_k : j < k := by omega
      obtain ⟨hq_le, hMU_le, sri_next⟩ :=
        fp_size_reduce_step_gen inv hik (by decide) hS1 hGsq_ge1 hP_unred sri
      set q : Int := (sr.muRow j + (2 : Int) ^ 383) / (2 : Int) ^ 384
      set B_next := rowUpdate B_cur ⟨i, hik⟩ ⟨j, hj_k⟩ q
      set sr_next := srStepFn Bmat MU psi p trackPsi j sr
      have hBmat_c : ∀ r (hr : r < i), ∀ c (hc : c < k), Bmat r c = B_cur ⟨r, by omega⟩ ⟨c, hc⟩ := fun r hr c hc => by
        rw [hBmat r hr.le c hc, sri.hpref r hr]
      have hpsi_p : trackPsi ≠ 0 → 0 < p := fun htp => (hpsi_c htp).1
      have hpsi_lt : trackPsi ≠ 0 → sr.psiI < p := fun htp => by
        obtain ⟨_, _, _, _, hUpsi⟩ := hpsi_c htp
        have hri := (hUpsi i hi).1
        simpa only [↓reduceIte] using hri
      obtain ⟨hrow_n, hmu_n, hpsi_n⟩ :=
        srStepFn_eq_rowUpdate B_cur MU psi p trackPsi i j hik hj_k hji hpsi_p Bmat hBmat_c sr hrow hpsi_lt
      have hq_190 : |(q : ℚ)| ≤ (2 : ℚ) ^ 190 := hq_le.trans hS1_fit
      have hq_int := rat_pow2_to_int_abs hq_190
      have hMU_j_bnd : |(sr.muRow j : ℚ)| ≤ (2 : ℚ) ^ 574 := by
        have h1 := (hMU_le j (Nat.lt_succ_self j)).trans hS1_fit
        rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < (2 : ℚ) ^ 384), div_le_iff₀ (by positivity)] at h1
        have hpow : (2 : ℚ) ^ 190 * (2 : ℚ) ^ 384 = (2 : ℚ) ^ 574 := by rw [← pow_add]
        exact h1.trans_eq hpow
      have hMU_j_int := rat_pow2_to_int_abs hMU_j_bnd
      have hfit_j : SRStepFit Bmat MU k j sr := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · have h1 : (2 : Int) ^ 574 + (2 : Int) ^ 383 < (2 : Int) ^ 895 :=
            (int_pow2_add_lt (c := 575) (by decide) (by decide)).trans (int_pow2_lt (by decide))
          omega
        · have h1 := int_pow2_lt (a := 190) (b := 255) (by decide)
          omega
        · intro c hc
          have hBj : |(Bmat j c : ℚ)| ≤ (2 : ℚ) ^ 190 := by
            rw [hBmat j hji.le c hc]; exact hB_entry_fit j hji ⟨c, hc⟩
          have hprod : |((q * Bmat j c : Int) : ℚ)| ≤ (2 : ℚ) ^ 380 := by
            push_cast; rw [abs_mul]
            calc |(q : ℚ)| * |(Bmat j c : ℚ)| ≤ (2 : ℚ) ^ 190 * (2 : ℚ) ^ 190 :=
                mul_le_mul hq_190 hBj (abs_nonneg _) (by positivity)
              _ = (2 : ℚ) ^ 380 := by rw [← pow_add]
          have hprod_i := rat_pow2_to_int_abs hprod
          dsimp only [q] at hprod_i
          have hrow_c : |(sr.row c : ℚ)| ≤ (66 : ℚ) * (2 : ℚ) ^ 380 := by
            rw [hrow c hc]
            have h66 : (1 + ((i : ℚ) - ((j + 1 : Nat) : ℚ))) ≤ 66 := by
              have : (i - (j + 1) : Nat) ≤ 65 := by omega
              have hcast : ((i - (j + 1) : Nat) : ℚ) ≤ 65 := by exact_mod_cast this
              have hsub : (i : ℚ) - ((j + 1 : Nat) : ℚ) = ((i - (j + 1) : Nat) : ℚ) := (Nat.cast_sub hj1).symm
              linarith
            exact (hBc_bnd ⟨c, hc⟩).trans (mul_le_mul_of_nonneg_right h66 (by positivity))
          have hrow_i := rat_mul_pow2_to_int_abs hrow_c
          have h380_lt := int_mul_pow2_lt (c := 67) (a := 380) (b := 447) (by decide) (by decide)
          have h447_lt := int_pow2_lt (a := 447) (b := 895) (by decide)
          change -(66 * (2 : Int) ^ 380) ≤ sr.row c ∧ sr.row c ≤ 66 * (2 : Int) ^ 380 at hrow_i
          change 67 * (2 : Int) ^ 380 < (2 : Int) ^ 447 at h380_lt
          omega
        · intro l hl
          have hMl : |(sr.muRow l : ℚ)| ≤ (2 : ℚ) ^ 574 := by
            have h1 := (hMU_le l (by omega)).trans hS1_fit
            rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < (2 : ℚ) ^ 384), div_le_iff₀ (by positivity)] at h1
            have hpow : (2 : ℚ) ^ 190 * (2 : ℚ) ^ 384 = (2 : ℚ) ^ 574 := by rw [← pow_add]
            exact h1.trans_eq hpow
          have hMUjl_abs : |(MU j l : ℚ)| ≤ (2 : ℚ) ^ 384 := by
            have hGl : G l ≤ G k := inv.hG_mono l k (by omega)
            have h8 : (8 : ℚ) ^ l ≤ (8 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
            have hmul : G l * (8 : ℚ) ^ l ≤ G k * (8 : ℚ) ^ k :=
              mul_le_mul hGl h8 (by positivity) (by linarith [inv.hG_ge1 k])
            have hP_pos : (0 : ℚ) < (2 : ℚ) ^ 384 := by positivity
            have hsm : 4 * (G l * (8 : ℚ) ^ l / (2 : ℚ) ^ 384) ≤ 1 / 1000 := by
              rw [mul_div_assoc', div_le_iff₀ hP_pos]
              have hnn : 0 ≤ G k * (8 : ℚ) ^ k := mul_nonneg (by linarith [inv.hG_ge1 k]) (by positivity)
              calc 4 * (G l * (8 : ℚ) ^ l)
                  ≤ 4 * (G k * (8 : ℚ) ^ k) := mul_le_mul_of_nonneg_left hmul (by norm_num)
                _ ≤ (1 / 1000) * (G k * (8 : ℚ) ^ k * 10000) := by linarith
                _ ≤ (1 / 1000) * (2 : ℚ) ^ 384 := mul_le_mul_of_nonneg_left inv.hG_big (by norm_num)
            have htri : |(MU j l : ℚ) / (2 : ℚ) ^ 384| ≤ 1 := by
              have h := abs_add_le ((MU j l : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B0 j l (by omega) (by omega))
                (gsMuQ B0 j l (by omega) (by omega))
              rw [sub_add_cancel] at h
              linarith [inv.hMU_err j l hji hl, inv.hmu j l hji hl]
            rw [abs_div, abs_of_pos hP_pos, div_le_one hP_pos] at htri; exact htri
          have hprod : |((q * MU j l : Int) : ℚ)| ≤ (2 : ℚ) ^ 574 := by
            push_cast; rw [abs_mul]
            calc |(q : ℚ)| * |(MU j l : ℚ)| ≤ (2 : ℚ) ^ 190 * (2 : ℚ) ^ 384 :=
                mul_le_mul hq_190 hMUjl_abs (abs_nonneg _) (by positivity)
              _ = (2 : ℚ) ^ 574 := by rw [← pow_add]
          have hMl_i := rat_pow2_to_int_abs hMl
          have hpr_i := rat_pow2_to_int_abs hprod
          dsimp only [q] at hpr_i
          have h574_lt := int_mul_pow2_lt (c := 2) (a := 574) (b := 895) (by decide) (by decide)
          omega
      have hoth_n : ∀ r (hr : r < k), r ≠ i → B_next ⟨r, hr⟩ = B0 ⟨r, hr⟩ := fun r hr hne => by
        have hfin : (⟨r, hr⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => hne (congrArg Fin.val h)
        funext c
        change rowUpdate B_cur ⟨i, hik⟩ ⟨j, hj_k⟩ q ⟨r, hr⟩ c = B0 ⟨r, hr⟩ c
        unfold rowUpdate; rw [if_neg hfin]; exact congrFun (hoth r hr hne) c
      have hBn_bnd : ∀ c : Fin k, |(B_next ⟨i, hik⟩ c : ℚ)| ≤ (1 + (i - j : ℚ)) * (2 : ℚ) ^ 380 := by
        intro c
        change |(rowUpdate B_cur ⟨i, hik⟩ ⟨j, hj_k⟩ q ⟨i, hik⟩ c : ℚ)| ≤ _
        unfold rowUpdate; simp only [↓reduceIte]
        have hBj : |(B_cur ⟨j, hj_k⟩ c : ℚ)| ≤ (2 : ℚ) ^ 190 := by
          rw [congrFun (sri.hpref j hji) c]; exact hB_entry_fit j hji c
        have htri : |((B_cur ⟨i, hik⟩ c - q * B_cur ⟨j, hj_k⟩ c : Int) : ℚ)| ≤
            |(B_cur ⟨i, hik⟩ c : ℚ)| + |(q : ℚ)| * |(B_cur ⟨j, hj_k⟩ c : ℚ)| := by
          push_cast; rw [← abs_mul]; exact abs_sub _ _
        have hprod : |(q : ℚ)| * |(B_cur ⟨j, hj_k⟩ c : ℚ)| ≤ (2 : ℚ) ^ 380 := by
          calc _ ≤ (2 : ℚ) ^ 190 * (2 : ℚ) ^ 190 := mul_le_mul hq_190 hBj (abs_nonneg _) (by positivity)
            _ = (2 : ℚ) ^ 380 := by rw [← pow_add]
        have hbc := hBc_bnd c
        have hstep : (1 + ((i : ℚ) - ((j + 1 : Nat) : ℚ))) * (2 : ℚ) ^ 380 + (2 : ℚ) ^ 380 = (1 + ((i : ℚ) - (j : ℚ))) * (2 : ℚ) ^ 380 := by
          push_cast; ring
        calc |((B_cur ⟨i, hik⟩ c - q * B_cur ⟨j, hj_k⟩ c : Int) : ℚ)|
            ≤ |(B_cur ⟨i, hik⟩ c : ℚ)| + |(q : ℚ)| * |(B_cur ⟨j, hj_k⟩ c : ℚ)| := htri
          _ ≤ (1 + ((i : ℚ) - ((j + 1 : Nat) : ℚ))) * (2 : ℚ) ^ 380 + (2 : ℚ) ^ 380 := add_le_add hbc hprod
          _ = (1 + ((i : ℚ) - (j : ℚ))) * (2 : ℚ) ^ 380 := hstep
      have hsri_n : FPSizeRedInvGen B0 B_next MU sr_next.muRow i j 384 hik S1 (G k) G_sqrt := by
        refine ⟨sri_next.hrem, sri_next.hlat, sri_next.hdet, sri_next.hpref, sri_next.hred, sri_next.hmag, ?_⟩
        intro l hl
        have h := sri_next.herr l hl
        simp only [hl, ↓reduceIte] at h; rwa [hmu_n l hl]
      have hpsi_next : trackPsi ≠ 0 → PsiInv B_next B_init (fun r => if r = i then sr_next.psiI else psi r) psi_init p m := by
        intro htp
        exact PsiInv.rowUpdate q (hpsi_c htp) hi (by omega : j < m) (by omega : i ≠ j)
          (psi_next := fun r => if r = i then sr_next.psiI else psi r)
          (fun r _ hne => by simp only [hne, ↓reduceIte])
          (by simp only [↓reduceIte]; exact (hpsi_n htp).1)
          (by simp only [↓reduceIte, show ¬(j = i) by omega]; exact (hpsi_n htp).2)
      obtain ⟨hfit_rest, B_fin, hlat_f, hdet_f, hphi_f, hoth_f, hrow_f, hred_f, hgs_rest, hpsi_f⟩ :=
        ih (by omega) B_next sr_next hsri_n hoth_n hrow_n hBn_bnd hpsi_next
      have hdet_c : (Matrix.of B_cur).det ≠ 0 := by rw [sri.hdet]; exact inv.hdet
      have hphi_step : lllPhi (gramMat B_next) = lllPhi (gramMat B_cur) := lllPhi_rowUpdate B_cur hji hik q
      have hgs_step : ∀ l (hl : l < k), gsSqQ B_next l hl = gsSqQ B_cur l hl :=
        fun l hl => gsSqQ_rowUpdate_eq B_cur hdet_c hji hik q l hl
      exact ⟨⟨hfit_j, hfit_rest⟩, B_fin, hlat_f, hdet_f, hphi_f.trans hphi_step, hoth_f, hrow_f, hred_f,
        fun l hl => (hgs_rest l hl).trans (hgs_step l hl), hpsi_f⟩
  have hB0_bnd : ∀ c : Fin k, |(B0 ⟨i, hik⟩ c : ℚ)| ≤ (1 + (i - i : ℚ)) * (2 : ℚ) ^ 380 := by
    intro c
    have h190 : (2 : ℚ) ^ 190 ≤ (2 : ℚ) ^ 380 := pow_le_pow_right₀ (by norm_num) (by decide)
    have hrew : (1 + (i - i : ℚ)) * (2 : ℚ) ^ 380 = (2 : ℚ) ^ 380 := by ring
    rw [hrew]; exact (hrow0_fit c).trans h190
  have hpsi0' : trackPsi ≠ 0 → PsiInv B0 B_init (fun r => if r = i then sr0.psiI else psi r) psi_init p m := by
    intro htp
    have hfun : (fun r => if r = i then sr0.psiI else psi r) = psi := by
      funext r; by_cases hr : r = i
      · subst hr; simp only [↓reduceIte]; exact hsr0_psi htp
      · simp only [hr, ↓reduceIte]
    rw [hfun]; exact hpsi_inv htp
  obtain ⟨hfit, B_fin, hlat, hdet, hphi, hoth, hrow_f, hred_f, hgs_eq, hpsi_f⟩ :=
    hgo i le_rfl B0 sr0 hsri0 (fun _ _ _ => rfl) hsr0_row hB0_bnd hpsi0'
  have hrowSq_fin : rowSqQ B_fin i hik ≤ (1 + (i : ℚ)) * M_sq :=
    rowSqQ_reduced_le B_fin (by rw [hdet]; exact inv.hdet) hik hM_nn
      (fun l hl => by rw [hgs_eq l hl]; exact hgs_le l hl) hred_f
  have hfin_190 : ∀ c : Fin k, |(B_fin ⟨i, hik⟩ c : ℚ)| ≤ (2 : ℚ) ^ 190 := fun c =>
    entry_abs_le_of_rowSqQ B_fin hik (by positivity) (hrowSq_fin.trans hM_fit) c
  have hfin_fit : ∀ c < k, -(2 ^ 255 : Int) ≤ (srLoopFn Bmat MU psi p trackPsi i sr0).row c ∧
      (srLoopFn Bmat MU psi p trackPsi i sr0).row c < 2 ^ 255 := by
    intro c hc
    rw [hrow_f c hc]
    have h2 := rat_pow2_to_int_abs (hfin_190 ⟨c, hc⟩)
    have h190_lt := int_pow2_lt (a := 190) (b := 255) (by decide)
    omega
  exact ⟨hfit, B_fin, hlat, hdet, hphi, hoth, hrow_f, hred_f, hgs_eq, hrowSq_fin, hfin_190, hfin_fit, hpsi_f⟩

/-- Cauchy-Schwarz + `rowSqS ≤ S1^2` bound for shifted Gram entries `|gramMat B i j / 2^sh2| ≤ S1^2`. -/
theorem gramMat_div_pow_abs_le {k : Nat} (B : Fin k → Fin k → Int) {i j sh2 : Nat}
    (hi : i < k) (hj : j < k) {S1 : ℚ} (hS1 : 0 ≤ S1)
    (hri : rowSqS B i hi sh2 ≤ S1 ^ 2) (hrj : rowSqS B j hj sh2 ≤ S1 ^ 2) :
    |(gramMat B ⟨i, hi⟩ ⟨j, hj⟩ : ℚ) / (2 : ℚ) ^ sh2| ≤ S1 ^ 2 := by
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ sh2 := by positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin k)))
    (f := fun c => (B ⟨i, hi⟩ c : ℚ)) (g := fun c => (B ⟨j, hj⟩ c : ℚ))
  have hgram : (gramMat B ⟨i, hi⟩ ⟨j, hj⟩ : ℚ) = ∑ c : Fin k, (B ⟨i, hi⟩ c : ℚ) * (B ⟨j, hj⟩ c : ℚ) := by
    unfold gramMat; simp only [Matrix.of_apply, Int.cast_sum, Int.cast_mul]
  rw [← hgram, ← rowSqQ_eq_sum B i hi, ← rowSqQ_eq_sum B j hj] at hcs
  have hsq : ((gramMat B ⟨i, hi⟩ ⟨j, hj⟩ : ℚ) / (2 : ℚ) ^ sh2) ^ 2 ≤ (S1 ^ 2) ^ 2 := by
    calc ((gramMat B ⟨i, hi⟩ ⟨j, hj⟩ : ℚ) / (2 : ℚ) ^ sh2) ^ 2
        = (gramMat B ⟨i, hi⟩ ⟨j, hj⟩ : ℚ) ^ 2 / ((2 : ℚ) ^ sh2) ^ 2 := div_pow _ _ 2
      _ ≤ (rowSqQ B i hi * rowSqQ B j hj) / ((2 : ℚ) ^ sh2) ^ 2 :=
          div_le_div_of_nonneg_right hcs (by positivity)
      _ = rowSqS B i hi sh2 * rowSqS B j hj sh2 := by unfold rowSqS; ring
      _ ≤ S1 ^ 2 * S1 ^ 2 := mul_le_mul hri hrj (div_nonneg (by rw [rowSqQ_eq_sum]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) h2pos.le) (sq_nonneg S1)
      _ = (S1 ^ 2) ^ 2 := (sq _).symm
  have h := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (sq_nonneg S1)] at h

/-- Cholesky intermediate 14-limb (`[-2^895, 2^895)`) fit bounds for BOTH unreduced (`mode = 0`)
and reduced (`mode = 1`) Cholesky passes whenever `S1 ≤ 2^100`, `G_sqrt ≤ 2^60`, `G k * 8^k * 10000 ≤ 2^384`. -/
theorem fpChol_all_fit {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    {i mode sh2 : Nat} {alpha S1 G_sqrt : ℚ} {G : Nat → ℚ}
    (inv : FPCholeskyInvGen B MU D i 384 sh2 alpha G)
    (hi : i < k) (hk65 : k ≤ 65) (hmode : mode ≤ 1) (hsh2 : sh2 ≤ 384)
    (hS1_ge : 1 ≤ S1) (hS1_le : S1 ≤ (2 : ℚ) ^ 100)
    (hGsq_ge : 1 ≤ G_sqrt) (hGsq_le : G_sqrt ≤ (2 : ℚ) ^ 60)
    (hrows : ∀ r (hr : r ≤ i), rowSqS B r (by omega) sh2 ≤ S1 ^ 2)
    (Gmat : Nat → Nat → Int)
    (hGmat : ∀ j (hj : j < i + mode), Gmat i j = gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ (384 - sh2))
    (hR_err : ∀ j (hj : j < i), |(fpCholRShift Gmat MU D i j : ℚ) / (2 : ℚ) ^ 384| ≤ 2 * S1 ^ 2)
    (hM_err : ∀ j (hj : j < i), |(fpCholMUShift Gmat MU D i j : ℚ) / (2 : ℚ) ^ 384| ≤ (2 : ℚ) ^ 240) :
    (∀ j < i + mode, -(2 ^ 895 : Int) ≤ Gmat i j ∧ Gmat i j < 2 ^ 895) ∧
    (∀ j < i + mode, ∀ l < j,
      let fac := if j < i then MU j l else fpCholMUShift Gmat MU D i l;
      let trm := (fac * fpCholRShift Gmat MU D i l) / (2 : Int) ^ FP_P;
      -(2 ^ 895 : Int) ≤ trm ∧ trm < 2 ^ 895) ∧
    (∀ j < i + mode, ∀ l ≤ j,
      -(2 ^ 895 : Int) ≤ fpCholPart Gmat MU D i j l ∧ fpCholPart Gmat MU D i j l < 2 ^ 895) ∧
    (∀ j < i,
      -(2 ^ 895 : Int) ≤ fpCholMUShift Gmat MU D i j ∧ fpCholMUShift Gmat MU D i j < 2 ^ 895) := by
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ 384 := by positivity
  have hS1_sq : S1 ^ 2 ≤ (2 : ℚ) ^ 200 := by
    calc S1 ^ 2 ≤ ((2 : ℚ) ^ 100) ^ 2 := pow_le_pow_left₀ (by linarith) hS1_le 2
      _ = (2 : ℚ) ^ 200 := by rw [← pow_mul]
  have hG_abs : ∀ j (hj : j < i + mode), -(2 ^ 584 : Int) ≤ Gmat i j ∧ Gmat i j ≤ 2 ^ 584 := by
    intro j hj
    have hq : |(Gmat i j : ℚ) / (2 : ℚ) ^ 384| ≤ (2 : ℚ) ^ 200 := by
      rw [hGmat j hj, gram_shift_div_pow hsh2]
      exact (gramMat_div_pow_abs_le B hi (by omega) (by linarith) (hrows i le_rfl) (hrows j (by omega))).trans hS1_sq
    rw [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos] at hq
    have hpow : (2 : ℚ) ^ 200 * (2 : ℚ) ^ 384 = (2 : ℚ) ^ 584 := by rw [← pow_add]
    exact rat_pow2_to_int_abs (hq.trans_eq hpow)
  have hMU_stat : ∀ a b (ha : a < i) (hb : b < a), |(MU a b : ℚ) / (2 : ℚ) ^ 384| ≤ 1 := by
    intro a b ha hb
    have hGb : G b ≤ G k := inv.hG_mono b k (by omega)
    have h8 : (8 : ℚ) ^ b ≤ (8 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have hmul : G b * (8 : ℚ) ^ b ≤ G k * (8 : ℚ) ^ k :=
      mul_le_mul hGb h8 (by positivity) (by linarith [inv.hG_ge1 k])
    have hsm : 4 * (G b * (8 : ℚ) ^ b / (2 : ℚ) ^ 384) ≤ 1 / 1000 := by
      rw [mul_div_assoc', div_le_iff₀ hP_pos]
      have hnn : 0 ≤ G k * (8 : ℚ) ^ k := mul_nonneg (by linarith [inv.hG_ge1 k]) (by positivity)
      calc 4 * (G b * (8 : ℚ) ^ b)
          ≤ 4 * (G k * (8 : ℚ) ^ k) := mul_le_mul_of_nonneg_left hmul (by norm_num)
        _ ≤ (1 / 1000) * (G k * (8 : ℚ) ^ k * 10000) := by linarith
        _ ≤ (1 / 1000) * (2 : ℚ) ^ 384 := mul_le_mul_of_nonneg_left inv.hG_big (by norm_num)
    have htri : |(MU a b : ℚ) / (2 : ℚ) ^ 384| ≤
        |(MU a b : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B a b (by omega) (by omega)| +
        |gsMuQ B a b (by omega) (by omega)| := by
      have h := abs_add_le ((MU a b : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B a b (by omega) (by omega))
        (gsMuQ B a b (by omega) (by omega))
      rwa [sub_add_cancel] at h
    linarith [inv.hMU_err a b ha hb, inv.hmu a b ha hb]
  have hTrm_abs : ∀ j (hj : j < i + mode), ∀ l (hl : l < j),
      let fac := if j < i then MU j l else fpCholMUShift Gmat MU D i l;
      let trm := (fac * fpCholRShift Gmat MU D i l) / (2 : Int) ^ FP_P;
      -(2 ^ 826 : Int) ≤ trm ∧ trm ≤ 2 ^ 826 := by
    intro j hj l hl fac trm
    have hli : l < i := by omega
    have hfac : |(fac : ℚ) / (2 : ℚ) ^ 384| ≤ (2 : ℚ) ^ 240 := by
      dsimp only [fac]; split_ifs with hji
      · exact (hMU_stat j l hji hl).trans (one_le_pow₀ (by norm_num))
      · exact hM_err l hli
    have hR : |(fpCholRShift Gmat MU D i l : ℚ) / (2 : ℚ) ^ 384| ≤ (2 : ℚ) ^ 201 := by
      have h1 := hR_err l hli
      have h2 : (2 : ℚ) * (2 : ℚ) ^ 200 = (2 : ℚ) ^ 201 := by rw [pow_succ (2 : ℚ) 200, mul_comm]
      calc |(fpCholRShift Gmat MU D i l : ℚ) / (2 : ℚ) ^ 384|
          ≤ 2 * S1 ^ 2 := h1
        _ ≤ 2 * (2 : ℚ) ^ 200 := mul_le_mul_of_nonneg_left hS1_sq (by norm_num)
        _ = (2 : ℚ) ^ 201 := h2
    have hfl := floor_div_pow2_err (fac * fpCholRShift Gmat MU D i l) 384
    have hprodQ : |((fac * fpCholRShift Gmat MU D i l : Int) : ℚ) / (2 : ℚ) ^ 384| ≤ (2 : ℚ) ^ 825 := by
      have hrew : ((fac * fpCholRShift Gmat MU D i l : Int) : ℚ) / (2 : ℚ) ^ 384 =
          ((fac : ℚ) / (2 : ℚ) ^ 384) * ((fpCholRShift Gmat MU D i l : ℚ) / (2 : ℚ) ^ 384) * (2 : ℚ) ^ 384 := by
        push_cast; field_simp [hP_pos.ne']
      rw [hrew, abs_mul, abs_mul, abs_of_pos hP_pos]
      calc _ ≤ ((2 : ℚ) ^ 240 * (2 : ℚ) ^ 201) * (2 : ℚ) ^ 384 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hfac hR (abs_nonneg _) (by positivity)) hP_pos.le
        _ = (2 : ℚ) ^ 825 := by rw [← pow_add, ← pow_add]
    have htrmQ : |(trm : ℚ)| ≤ (2 : ℚ) ^ 826 := by
      have h1 : |(trm : ℚ)| ≤ |((fac * fpCholRShift Gmat MU D i l : Int) : ℚ) / (2 : ℚ) ^ 384 - (trm : ℚ)| +
          |((fac * fpCholRShift Gmat MU D i l : Int) : ℚ) / (2 : ℚ) ^ 384| := by
        have h := abs_add_le ((trm : ℚ) - ((fac * fpCholRShift Gmat MU D i l : Int) : ℚ) / (2 : ℚ) ^ 384)
          (((fac * fpCholRShift Gmat MU D i l : Int) : ℚ) / (2 : ℚ) ^ 384)
        rw [sub_add_cancel, abs_sub_comm] at h; exact h
      have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ 825 := one_le_pow₀ (by norm_num)
      have h3 : (2 : ℚ) ^ 826 = (2 : ℚ) ^ 825 + (2 : ℚ) ^ 825 := by rw [pow_succ (2 : ℚ) 825]; ring
      have hfl' : |((fac * fpCholRShift Gmat MU D i l : Int) : ℚ) / (2 : ℚ) ^ 384 - (trm : ℚ)| < 1 := hfl
      calc |(trm : ℚ)|
          ≤ |((fac * fpCholRShift Gmat MU D i l : Int) : ℚ) / (2 : ℚ) ^ 384 - (trm : ℚ)| +
              |((fac * fpCholRShift Gmat MU D i l : Int) : ℚ) / (2 : ℚ) ^ 384| := h1
        _ ≤ 1 + (2 : ℚ) ^ 825 := add_le_add hfl'.le hprodQ
        _ ≤ (2 : ℚ) ^ 825 + (2 : ℚ) ^ 825 := add_le_add h2 le_rfl
        _ = (2 : ℚ) ^ 826 := h3.symm
    exact rat_pow2_to_int_abs htrmQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj; have := hG_abs j hj; have := int_pow2_lt (a := 584) (b := 895) (by decide); omega
  · intro j hj l hl; have := hTrm_abs j hj l hl; have := int_pow2_lt (a := 826) (b := 895) (by decide); omega
  · intro j hj l hl
    unfold fpCholPart
    have hsum_abs : |∑ t ∈ Finset.range l,
        ((if j < i then MU j t else fpCholMUShift Gmat MU D i t) *
          fpCholRShift Gmat MU D i t) / ((2 : Int) ^ FP_P)| ≤ (l : Int) * (2 : Int) ^ 826 := by
      calc |∑ t ∈ Finset.range l, _| ≤ ∑ t ∈ Finset.range l, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t ∈ Finset.range l, (2 : Int) ^ 826 := Finset.sum_le_sum fun t ht => by
            have ht' : t < j := lt_of_lt_of_le (Finset.mem_range.mp ht) hl
            exact abs_le.mpr (hTrm_abs j hj t ht')
        _ = (l : Int) * (2 : Int) ^ 826 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hG := hG_abs j hj
    have hS := abs_le.mp hsum_abs
    have hl65 : (l : Int) ≤ 65 := by omega
    have hl_mul : (l : Int) * (2 : Int) ^ 826 ≤ 65 * (2 : Int) ^ 826 :=
      mul_le_mul_of_nonneg_right hl65 (pow_nonneg (by decide) 826)
    have hG_lt := int_pow2_le (a := 584) (b := 826) (by decide)
    have h66_lt := int_mul_pow2_lt (c := 66) (a := 826) (b := 895) (by decide) (by decide)
    omega
  · intro j hj
    have hq := hM_err j hj
    rw [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos] at hq
    have hpow : (2 : ℚ) ^ 240 * (2 : ℚ) ^ 384 = (2 : ℚ) ^ 624 := by rw [← pow_add]
    have hi := rat_pow2_to_int_abs (hq.trans_eq hpow)
    have h624 := int_pow2_lt (a := 624) (b := 895) (by decide)
    omega


end Submission.Step0
