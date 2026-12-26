import Submission.W6.W6PolyPure
import Submission.W6.W6PolyTop34

/-!
# Wave-9 Telescoped `HKZ_TAIL`/`HKZ_DROP` + Adaptive Binary Cut-Tree (`W9CutTree`)

1. Pure-`Nat` per-term-ceiling `hkzAccNat`, `hkzTailRhsNat`, `hkzDropRhsNat` (`m = 2..160`)
   proved directly from `hce` via `hkz_half_tail_drop` (slashing `dualLoPack` ~6×–10×!).
2. Prefix-sum cut builder `mkTop34CutPolyConstrs` + `mkTop34CutPolyConstrs_valid`.
3. Shared-`fn` leaf verifier `checkW9Leaf` + `checkW9Leaf_sound` + recursive `W9CutTreeOk.sound`
   delivering optimal per-leaf depth-banded caps `leafNodeCapAt` with `w6EnumCyDepth s N_at ≤ cyCap`!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 8000000

namespace HermiteSVP.W6.PolyTop34Cut

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase
open HermiteSVP.W6.PolyTop34

/-! ## Section 1: Pure-`Nat` Per-Term-Ceiling `HKZ_TAIL` & `HKZ_DROP` Tables & Soundness -/

private def checkHkzTailDropArr : Bool :=
  Nat.beq (hkzAccNat 1) 0 &&
  (List.range' 2 159).all fun m =>
    Nat.beq (hkzAccNat m) (hkzAccNat (m - 1) + hkzTermNat m) &&
    Nat.beq (hkzTailRhsNat m) (m * hkzAccNat m) &&
    Nat.beq (hkzDropRhsNat m) ((lnGbHiLit m + EPS_FP_NAT) + hkzAccNat m)

private theorem checkHkzTailDropArr_true : checkHkzTailDropArr = true := by decide

private theorem hkzAccNat_one : hkzAccNat 1 = 0 :=
  Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp checkHkzTailDropArr_true).1

private theorem hkzAccNat_step {m : Nat} (h2 : 2 ≤ m) (h160 : m ≤ 160) :
    hkzAccNat m = hkzAccNat (m - 1) + hkzTermNat m := by
  have hmem : m ∈ List.range' 2 159 := by rw [List.mem_range']; exact ⟨m - 2, by omega, by omega⟩
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checkHkzTailDropArr_true).2 m hmem
  simp only [Bool.and_eq_true] at h
  exact Nat.eq_of_beq_eq_true h.1.1

private theorem hkzTailRhsNat_eq {m : Nat} (h2 : 2 ≤ m) (h160 : m ≤ 160) :
    hkzTailRhsNat m = m * hkzAccNat m := by
  have hmem : m ∈ List.range' 2 159 := by rw [List.mem_range']; exact ⟨m - 2, by omega, by omega⟩
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checkHkzTailDropArr_true).2 m hmem
  simp only [Bool.and_eq_true] at h
  exact Nat.eq_of_beq_eq_true h.1.2

private theorem hkzDropRhsNat_eq {m : Nat} (h2 : 2 ≤ m) (h160 : m ≤ 160) :
    hkzDropRhsNat m = (lnGbHiLit m + EPS_FP_NAT) + hkzAccNat m := by
  have hmem : m ∈ List.range' 2 159 := by rw [List.mem_range']; exact ⟨m - 2, by omega, by omega⟩
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checkHkzTailDropArr_true).2 m hmem
  simp only [Bool.and_eq_true] at h
  exact Nat.eq_of_beq_eq_true h.2

private theorem hkzTermNat_spec {r : Nat} (h2 : 2 ≤ r) (h160 : r ≤ 160) :
    lnGbCENat160 r + EPS_FP_NAT ≤ (r - 1) * hkzTermNat r := by
  unfold hkzTermNat
  rw [lnGbHiLit_eq h160]
  set cm := lnGbCENat160 r + EPS_FP_NAT
  have hpos : 0 < r - 1 := by omega
  have hdm := Nat.div_add_mod (cm + r - 2) (r - 1)
  have hml := Nat.mod_lt (cm + r - 2) hpos
  omega

/-- Elementary telescoping proof of BOTH `HKZ_TAIL` and `HKZ_DROP` on any half `[a0, b0)`! -/
theorem hkz_half_tail_drop {a0 b0 u : Nat} {z : Nat → ℝ}
    (hlen : b0 - a0 ≤ 160) (hu1 : a0 + 2 ≤ u) (hu2 : u < b0)
    (hce : ∀ i, a0 ≤ i → i < b0 - 1 → ∀ k, 2 ≤ k → i + k ≤ b0 →
      ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) :
    let m := u + 1 - a0
    (∑ j ∈ Finset.Ico a0 u, z j) - ((u - a0 : Nat) : ℝ) * z u ≤ (hkzTailRhsNat m : ℝ) / (D24 : ℝ) ∧
    z a0 - z u ≤ (hkzDropRhsNat m : ℝ) / (D24 : ℝ) := by
  intro m
  have hd_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; norm_num
  let B : Nat → ℝ := fun t => (∑ j ∈ Finset.Ico t (u + 1), z j) / ((u + 1 - t : Nat) : ℝ)
  have htel : ∀ d, d ≤ u - a0 → B (u - d) - z u ≤ (hkzAccNat (d + 1) : ℝ) / (D24 : ℝ) := by
    intro d
    induction d with
    | zero =>
      intro _
      have hB : B u = z u := by
        dsimp only [B]
        have hico : Finset.Ico u (u + 1) = {u} := by ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [hico, Finset.sum_singleton, show u + 1 - u = 1 by omega]; simp
      rw [Nat.sub_zero, hB, sub_self, hkzAccNat_one]; simp
    | succ d' ih =>
      intro hd
      set t := u - (d' + 1)
      set r := d' + 2
      have ht1 : t + 1 = u - d' := by omega
      have hr_eq : u + 1 - t = r := by omega
      have hrm1_eq : u + 1 - (t + 1) = r - 1 := by omega
      have hr2 : 2 ≤ r := by omega
      have hr160 : r ≤ 160 := by omega
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
      have hrm1_pos : (0 : ℝ) < ((r - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < r - 1 by omega)
      have hce_t := hce t (by omega) (by omega) r hr2 (by omega)
      rw [show t + r = u + 1 by omega] at hce_t
      have hce_t' : ((r - 1 : Nat) : ℝ) * z t - ∑ j ∈ Finset.Ico (t + 1) (u + 1), z j ≤
          (r : ℝ) * ((lnGbCENat160 r + EPS_FP_NAT : Nat) : ℝ) / (D24 : ℝ) := by
        simpa only [EPS_FP_Q24, Int.cast_mul, Int.cast_add, Int.cast_natCast, Nat.cast_add] using hce_t
      have hstep : B t - B (t + 1) ≤ (hkzTermNat r : ℝ) / (D24 : ℝ) := by
        have hsplit : Finset.Ico t (u + 1) = insert t (Finset.Ico (t + 1) (u + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hS : ∑ j ∈ Finset.Ico t (u + 1), z j = z t + ∑ j ∈ Finset.Ico (t + 1) (u + 1), z j := by
          rw [hsplit, Finset.sum_insert (by simp)]
        have hdiff : B t - B (t + 1) =
            (((r - 1 : Nat) : ℝ) * z t - ∑ j ∈ Finset.Ico (t + 1) (u + 1), z j) / ((r : ℝ) * ((r - 1 : Nat) : ℝ)) := by
          dsimp only [B]; rw [hr_eq, hrm1_eq, hS]
          have hrc : ((r - 1 : Nat) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast (show r - 1 + 1 = r by omega)
          field_simp [hr_pos.ne', hrm1_pos.ne']
          rw [← hrc]; ring
        rw [hdiff]
        have hdiv1 : (((r - 1 : Nat) : ℝ) * z t - ∑ j ∈ Finset.Ico (t + 1) (u + 1), z j) / ((r : ℝ) * ((r - 1 : Nat) : ℝ)) ≤
            ((lnGbCENat160 r + EPS_FP_NAT : Nat) : ℝ) / (((r - 1 : Nat) : ℝ) * (D24 : ℝ)) := by
          have h1 := div_le_div_of_nonneg_right hce_t' (mul_pos hr_pos hrm1_pos).le
          refine h1.trans_eq ?_
          field_simp [hr_pos.ne', hrm1_pos.ne', hd_pos.ne']
        have htermR : ((lnGbCENat160 r + EPS_FP_NAT : Nat) : ℝ) ≤ ((r - 1 : Nat) : ℝ) * (hkzTermNat r : ℝ) := by
          exact_mod_cast hkzTermNat_spec hr2 hr160
        have hdiv2 : ((lnGbCENat160 r + EPS_FP_NAT : Nat) : ℝ) / (((r - 1 : Nat) : ℝ) * (D24 : ℝ)) ≤
            (hkzTermNat r : ℝ) / (D24 : ℝ) := by
          rw [div_le_div_iff₀ (mul_pos hrm1_pos hd_pos) hd_pos]; nlinarith only [htermR, hd_pos]
        exact hdiv1.trans hdiv2
      have hih := ih (by omega)
      rw [← ht1] at hih
      have hacc : hkzAccNat (d' + 1 + 1) = hkzAccNat (d' + 1) + hkzTermNat r := by
        simpa [r] using hkzAccNat_step (m := d' + 2) (by omega) (by omega)
      rw [hacc, Nat.cast_add, add_div]
      linarith only [hstep, hih]
  have hmain := htel (u - a0) le_rfl
  rw [show u - (u - a0) = a0 by omega, show u - a0 + 1 = m by omega] at hmain
  have hm2 : 2 ≤ m := by omega
  have hm160 : m ≤ 160 := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hico_u : Finset.Ico a0 (u + 1) = insert u (Finset.Ico a0 u) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hB_a0 : (m : ℝ) * B a0 = (∑ j ∈ Finset.Ico a0 u, z j) + z u := by
    dsimp only [B]; rw [show u + 1 - a0 = m by omega, mul_div_cancel₀ _ hm_pos.ne', hico_u, Finset.sum_insert (by simp)]; ring
  constructor
  · rw [hkzTailRhsNat_eq hm2 hm160, Nat.cast_mul, mul_div_assoc]
    have hmul := mul_le_mul_of_nonneg_left hmain hm_pos.le
    rw [mul_sub] at hmul
    have hmc : ((u - a0 : Nat) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast (show u - a0 + 1 = m by omega)
    have hlhs : (m : ℝ) * B a0 - (m : ℝ) * z u = ∑ j ∈ Finset.Ico a0 u, z j - ((u - a0 : Nat) : ℝ) * z u := by
      rw [hB_a0, ← hmc]; ring
    rw [hlhs] at hmul
    exact hmul
  · have hce0 := hce a0 le_rfl (by omega) m hm2 (by omega)
    rw [show a0 + m = u + 1 by omega] at hce0
    have hce0' : ((m - 1 : Nat) : ℝ) * z a0 - ∑ j ∈ Finset.Ico (a0 + 1) (u + 1), z j ≤
        (m : ℝ) * ((lnGbCENat160 m + EPS_FP_NAT : Nat) : ℝ) / (D24 : ℝ) := by
      simpa only [EPS_FP_Q24, Int.cast_mul, Int.cast_add, Int.cast_natCast, Nat.cast_add] using hce0
    have hico_a0 : Finset.Ico a0 (u + 1) = insert a0 (Finset.Ico (a0 + 1) (u + 1)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hB_a0' : (m : ℝ) * B a0 = z a0 + ∑ j ∈ Finset.Ico (a0 + 1) (u + 1), z j := by
      dsimp only [B]; rw [show u + 1 - a0 = m by omega, mul_div_cancel₀ _ hm_pos.ne', hico_a0, Finset.sum_insert (by simp)]
    have hmc1 : ((m - 1 : Nat) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast (show m - 1 + 1 = m by omega)
    have hza_B : (m : ℝ) * (z a0 - B a0) ≤ (m : ℝ) * (((lnGbCENat160 m + EPS_FP_NAT : Nat) : ℝ) / (D24 : ℝ)) := by
      rw [mul_sub, hB_a0', ← mul_div_assoc]
      have hlhs : (m : ℝ) * z a0 - (z a0 + ∑ j ∈ Finset.Ico (a0 + 1) (u + 1), z j) =
          ((m - 1 : Nat) : ℝ) * z a0 - ∑ j ∈ Finset.Ico (a0 + 1) (u + 1), z j := by
        rw [← hmc1]; ring
      rw [hlhs]; exact hce0'
    have hza_B' : z a0 - B a0 ≤ ((lnGbCENat160 m + EPS_FP_NAT : Nat) : ℝ) / (D24 : ℝ) :=
      le_of_mul_le_mul_left hza_B hm_pos
    rw [hkzDropRhsNat_eq hm2 hm160, lnGbHiLit_eq hm160, Nat.cast_add, add_div]
    linarith only [hza_B', hmain]

/-! ## Section 2: Prefix-Sum Cuts (`CutSpec`) & `mkTop34CutPolyConstrs` -/

def CutSpec.Valid (z : Nat → ℝ) (c : CutSpec) : Prop :=
  if c.isHi then ∑ j ∈ Finset.Ico 0 c.k, z j ≤ (c.boundQ24 : ℝ) / (D24 : ℝ)
  else (c.boundQ24 : ℝ) / (D24 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 c.k, z j

private theorem ico_succ_self'' (i : Nat) : Finset.Ico i (i + 1) = {i} := by
  ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega

private theorem pow_eq_range_diff'' (i : Nat) :
    BASE64 ^ i = (∑ j ∈ Finset.range (i + 1), BASE64 ^ j) - (∑ j ∈ Finset.range i, BASE64 ^ j) := by
  rw [Finset.sum_range_succ]; omega

private def validPolyC (s : Nat) (z : Nat → ℝ) (c : PolyConstraint) : Prop :=
  c.posPoly < BASE64 ^ s ∧ c.negPoly < BASE64 ^ s ∧
  (∀ j < s, polyDigit c.posPoly j ≤ MAX_COEFF_VAL ∧ polyDigit c.negPoly j ≤ MAX_COEFF_VAL) ∧
  evalPoly s c.posPoly c.negPoly z ≤ (c.rhsInt : ℝ) / (D24 : ℝ)

private theorem foldl_cons_valid {α : Type} {s : Nat} {z : Nat → ℝ}
    (ls : List α) (f : α → PolyConstraint) (init : List PolyConstraint)
    (hi : ∀ c ∈ init, validPolyC s z c) (hf : ∀ x ∈ ls, validPolyC s z (f x)) :
    ∀ c ∈ ls.foldl (fun acc x => f x :: acc) init, validPolyC s z c := by
  induction ls generalizing init with
  | nil => exact hi
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih (f x :: init)
    · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
      · exact hf x (List.mem_cons_self ..)
      · exact hi c hc'
    · intro y hy; exact hf y (List.mem_cons_of_mem x hy)

private theorem hkz_pair_fwd_valid {s a0 b0 u : Nat} {z : Nat → ℝ}
    (hs160 : s ≤ 160) (hb0 : b0 ≤ s) (hu1 : a0 + 2 ≤ u) (hu2 : u < b0)
    (hce : ∀ i, a0 ≤ i → i < b0 - 1 → ∀ k, 2 ≤ k → i + k ≤ b0 →
      ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) :
    let m := u + 1 - a0
    let pu := pow64Lit u
    validPolyC s z { posPoly := prefSumLit u - prefSumLit a0, negPoly := (u - a0) * pu, rhsPos := hkzTailRhsNat m, rhsNeg := 0 } ∧
    validPolyC s z { posPoly := pow64Lit a0, negPoly := pu, rhsPos := hkzDropRhsNat m, rhsNeg := 0 } := by
  have hpow : ∀ i ≤ s, pow64Lit i = BASE64 ^ i := fun i hi => pow64Lit_eq (by omega)
  have hpref : ∀ i ≤ s, prefSumLit i = ∑ j ∈ Finset.range i, BASE64 ^ j := fun i hi => prefSumLit_eq (by omega)
  have ⟨htail_ineq, hdrop_ineq⟩ := hkz_half_tail_drop (a0 := a0) (b0 := b0) (u := u) (by omega) hu1 hu2 hce
  constructor
  · have h1 := polyConstr_of_ranges (s := s) (c1 := 1) (a1 := a0) (b1 := u)
      (c2 := u - a0) (a2 := u) (b2 := u + 1)
      (rhsQ24 := (hkzTailRhsNat (u + 1 - a0) : Int)) (z := z)
      (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
      (by omega) (by omega) (by omega) (by omega)
      (by simpa [ico_succ_self''] using htail_ineq)
    dsimp only [validPolyC, PolyConstraint.rhsInt]
    rw [hpref u (by omega), hpref a0 (by omega), hpow u (by omega), pow_eq_range_diff'' u]
    simpa using h1
  · have h1 := polyConstr_of_ranges (s := s) (c1 := 1) (a1 := a0) (b1 := a0 + 1)
      (c2 := 1) (a2 := u) (b2 := u + 1)
      (rhsQ24 := (hkzDropRhsNat (u + 1 - a0) : Int)) (z := z)
      (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
      (by omega) (by omega) (by omega) (by omega)
      (by simpa [ico_succ_self''] using hdrop_ineq)
    dsimp only [validPolyC, PolyConstraint.rhsInt]
    rw [hpow a0 (by omega), pow_eq_range_diff'' a0, hpow u (by omega), pow_eq_range_diff'' u]
    simpa using h1

private theorem hkz_pair_bwd_valid {s a0 b0 i : Nat} {z : Nat → ℝ}
    (hs160 : s ≤ 160) (hb0 : b0 ≤ s) (hi1 : a0 ≤ i) (hi2 : i + 2 < b0)
    (hce : ∀ j, a0 ≤ j → j < b0 - 1 → ∀ k, 2 ≤ k → j + k ≤ b0 →
      ((k - 1 : Nat) : ℝ) * z j - (∑ t ∈ Finset.Ico (j + 1) (j + k), z t) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) :
    let m := b0 - i
    let pbm1 := pow64Lit (b0 - 1)
    validPolyC s z { posPoly := prefSumLit (b0 - 1) - prefSumLit i, negPoly := (b0 - 1 - i) * pbm1, rhsPos := hkzTailRhsNat m, rhsNeg := 0 } ∧
    validPolyC s z { posPoly := pow64Lit i, negPoly := pbm1, rhsPos := hkzDropRhsNat m, rhsNeg := 0 } := by
  have hsub := hkz_pair_fwd_valid (s := s) (a0 := i) (b0 := b0) (u := b0 - 1) (z := z)
    hs160 hb0 (by omega) (by omega) (fun j hj1 hj2 k hk1 hk2 => hce j (by omega) hj2 k hk1 hk2)
  have hm : (b0 - 1) + 1 - i = b0 - i := by omega
  simpa [hm] using hsub

private theorem addHalfW9_valid {s a0 b0 : Nat} {z : Nat → ℝ} {acc0 : List PolyConstraint}
    (hs160 : s ≤ 160) (hb0 : b0 ≤ s)
    (hinit : ∀ c ∈ acc0, validPolyC s z c)
    (hlov : ∀ i, a0 ≤ i → i < b0 - 1 → z i - z (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ))
    (hce : ∀ i, a0 ≤ i → i < b0 - 1 → ∀ k, 2 ≤ k → i + k ≤ b0 →
      ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) :
    ∀ c ∈ addHalfW9 acc0 a0 b0, validPolyC s z c := by
  have hpow : ∀ i ≤ s, pow64Lit i = BASE64 ^ i := fun i hi => pow64Lit_eq (by omega)
  have hpref : ∀ i ≤ s, prefSumLit i = ∑ j ∈ Finset.range i, BASE64 ^ j := fun i hi => prefSumLit_eq (by omega)
  have hpair : ∀ (i rhs : Nat), i < s - 1 → z i - z (i + 1) ≤ ((rhs : Int) : ℝ) / (D24 : ℝ) →
      validPolyC s z { posPoly := pow64Lit i, negPoly := pow64Lit (i + 1), rhsPos := rhs, rhsNeg := 0 } := by
    intro i rhs hi hle
    have h1 := polyConstr_of_ranges (s := s) (c1 := 1) (a1 := i) (b1 := i + 1)
      (c2 := 1) (a2 := i + 1) (b2 := i + 2) (rhsQ24 := (rhs : Int)) (z := z)
      (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
      (by omega) (by omega) (by omega) (by omega)
      (by simpa [ico_succ_self''] using hle)
    have hp1 : pow64Lit i = 1 * ((∑ j ∈ Finset.range (i + 1), BASE64 ^ j) - ∑ j ∈ Finset.range i, BASE64 ^ j) := by
      rw [hpow i (by omega), one_mul, pow_eq_range_diff'']
    have hp2 : pow64Lit (i + 1) = 1 * ((∑ j ∈ Finset.range (i + 2), BASE64 ^ j) - ∑ j ∈ Finset.range (i + 1), BASE64 ^ j) := by
      rw [hpow (i + 1) (by omega), one_mul, pow_eq_range_diff'']
    dsimp only [validPolyC, PolyConstraint.rhsInt]; rw [hp1, hp2]; simpa using h1
  unfold addHalfW9
  dsimp only
  have hstep_ok : ∀ (ls : List Nat) (acc : List PolyConstraint),
      (∀ c ∈ acc, validPolyC s z c) → (∀ i ∈ ls, a0 ≤ i ∧ i < b0 - 1) →
      ∀ c ∈ ls.foldl (fun acc i =>
        let Lmax := b0 - i
        let pi := pow64Lit i
        let pi1 := pow64Lit (i + 1)
        let pfi1 := prefSumLit (i + 1)
        let accL := { posPoly := pi, negPoly := pi1, rhsPos := LN_LOVASZ_NAT, rhsNeg := 0 } :: acc
        let ks := (SPARSE_K.filter (fun k => Nat.blt k Lmax)) ++ [Lmax]
        ks.foldl (fun a k =>
          { posPoly := (k - 1) * pi, negPoly := prefSumLit (i + k) - pfi1,
            rhsPos := k * (lnGbHiLit k + EPS_FP_NAT), rhsNeg := 0 } :: a) accL) acc, validPolyC s z c := by
    intro ls
    induction ls with
    | nil => intro acc ha _; exact ha
    | cons i is ih =>
      intro acc ha his
      simp only [List.foldl_cons]
      apply ih
      · have ⟨hi1, hi2⟩ := his i (List.mem_cons_self ..)
        have haccL : ∀ c ∈ ({ posPoly := pow64Lit i, negPoly := pow64Lit (i + 1), rhsPos := LN_LOVASZ_NAT, rhsNeg := 0 } :: acc), validPolyC s z c := by
          intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
          · exact hpair i LN_LOVASZ_NAT (by omega) (by simpa [LN_LOVASZ_Q24] using hlov i hi1 hi2)
          · exact ha c hc'
        apply foldl_cons_valid _ _ _ haccL
        intro k hk
        have hk_bounds : 2 ≤ k ∧ i + k ≤ b0 := by
          rcases List.mem_append.mp hk with h1 | h2
          · rw [List.mem_filter] at h1
            have hk2 : 2 ≤ k := by
              have hmem := h1.1; unfold SPARSE_K at hmem
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
            have hklt : k < b0 - i := Nat.le_of_ble_eq_true h1.2; omega
          · simp only [List.mem_singleton] at h2; omega
        have h1 := polyConstr_of_ranges (s := s) (c1 := k - 1) (a1 := i) (b1 := i + 1)
          (c2 := 1) (a2 := i + 1) (b2 := i + k)
          (rhsQ24 := ((k * (lnGbHiLit k + EPS_FP_NAT) : Nat) : Int)) (z := z)
          (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
          (by omega) (by omega) (by omega) (by omega)
          (by
            have hrew : (((k * (lnGbHiLit k + EPS_FP_NAT) : Nat) : Int) : ℝ) =
                ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) := by
              unfold EPS_FP_Q24; rw [lnGbHiLit_eq (by omega)]; push_cast; ring
            rw [hrew]; simpa [ico_succ_self''] using hce i hi1 hi2 k hk_bounds.1 hk_bounds.2)
        dsimp only [validPolyC, PolyConstraint.rhsInt]
        rw [hpow i (by omega), pow_eq_range_diff'' i,
          hpref (i + k) (by omega), hpref (i + 1) (by omega)]
        simpa using h1
      · intro j hj; exact his j (List.mem_cons_of_mem i hj)
  have haccStep := hstep_ok (fastRange' a0 (b0 - 1 - a0)) acc0 hinit (fun i hi => by have := mem_fastRange' hi; omega)
  have htdL_ok : ∀ (ls : List Nat) (acc : List PolyConstraint),
      (∀ c ∈ acc, validPolyC s z c) → (∀ u ∈ ls, a0 + 2 ≤ u ∧ u < b0) →
      ∀ c ∈ ls.foldl (fun acc u =>
        let m := u + 1 - a0
        let pu := pow64Lit u
        let cTail : PolyConstraint := { posPoly := prefSumLit u - prefSumLit a0, negPoly := (u - a0) * pu, rhsPos := hkzTailRhsNat m, rhsNeg := 0 }
        let cDrop : PolyConstraint := { posPoly := pow64Lit a0, negPoly := pu, rhsPos := hkzDropRhsNat m, rhsNeg := 0 }
        cDrop :: cTail :: acc) acc, validPolyC s z c := by
    intro ls
    induction ls with
    | nil => intro acc ha _; exact ha
    | cons u us ih =>
      intro acc ha hus
      simp only [List.foldl_cons]
      apply ih
      · have ⟨hu1, hu2⟩ := hus u (List.mem_cons_self ..)
        have ⟨ht, hd⟩ := hkz_pair_fwd_valid hs160 hb0 hu1 hu2 hce
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc1
        · exact hd
        · rcases List.mem_cons.mp hc1 with rfl | hc2
          · exact ht
          · exact ha c hc2
      · intro w hw; exact hus w (List.mem_cons_of_mem u hw)
  have haccL := htdL_ok (fastRange' (a0 + 2) (b0 - (a0 + 2))) _ haccStep (fun u hu => by have := mem_fastRange' hu; omega)
  have htdR_ok : ∀ (ls : List Nat) (acc : List PolyConstraint),
      (∀ c ∈ acc, validPolyC s z c) → (∀ i ∈ ls, a0 ≤ i ∧ i + 2 < b0) →
      ∀ c ∈ ls.foldl (fun acc i =>
        let m := b0 - i
        let pi := pow64Lit i
        let cTailR : PolyConstraint := { posPoly := prefSumLit (b0 - 1) - prefSumLit i, negPoly := (b0 - 1 - i) * pow64Lit (b0 - 1), rhsPos := hkzTailRhsNat m, rhsNeg := 0 }
        let cDropR : PolyConstraint := { posPoly := pi, negPoly := pow64Lit (b0 - 1), rhsPos := hkzDropRhsNat m, rhsNeg := 0 }
        cDropR :: cTailR :: acc) acc, validPolyC s z c := by
    intro ls
    induction ls with
    | nil => intro acc ha _; exact ha
    | cons i is ih =>
      intro acc ha his
      simp only [List.foldl_cons]
      apply ih
      · have ⟨hi1, hi2⟩ := his i (List.mem_cons_self ..)
        have ⟨ht, hd⟩ := hkz_pair_bwd_valid hs160 hb0 hi1 hi2 hce
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc1
        · exact hd
        · rcases List.mem_cons.mp hc1 with rfl | hc2
          · exact ht
          · exact ha c hc2
      · intro j hj; exact his j (List.mem_cons_of_mem i hj)
  exact htdR_ok (fastRange' a0 (b0 - 2 - a0)) _ haccL (fun i hi => by have := mem_fastRange' hi; omega)

private theorem addCutAnchorW9_valid {s a0 b0 k : Nat} {z : Nat → ℝ} {acc0 : List PolyConstraint}
    (hs160 : s ≤ 160) (hb0 : b0 ≤ s)
    (hinit : ∀ c ∈ acc0, validPolyC s z c)
    (hce : ∀ i, a0 ≤ i → i < b0 - 1 → ∀ r, 2 ≤ r → i + r ≤ b0 →
      ((r - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + r), z j) ≤
        ((r : Int) * ((lnGbCENat160 r : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) :
    ∀ c ∈ addCutAnchorW9 a0 b0 k acc0, validPolyC s z c := by
  unfold addCutAnchorW9
  split
  · rename_i hcond
    simp only [Bool.and_eq_true] at hcond
    have hk_gt : a0 < k := Nat.le_of_ble_eq_true hcond.1
    have hk_lt : k < b0 := Nat.le_of_ble_eq_true hcond.2
    have hce_fwd : ∀ i, k ≤ i → i < b0 - 1 → ∀ r, 2 ≤ r → i + r ≤ b0 →
        ((r - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + r), z j) ≤
          ((r : Int) * ((lnGbCENat160 r : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ) :=
      fun i hi1 hi2 r hr1 hr2 => hce i (by omega) hi2 r hr1 hr2
    have hce_bwd : ∀ i, a0 ≤ i → i < k - 1 → ∀ r, 2 ≤ r → i + r ≤ k →
        ((r - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + r), z j) ≤
          ((r : Int) * ((lnGbCENat160 r : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ) :=
      fun i hi1 hi2 r hr1 hr2 => hce i hi1 (by omega) r hr1 (by omega)
    have hfwd_ok : ∀ (ls : List Nat) (acc : List PolyConstraint),
        (∀ c ∈ acc, validPolyC s z c) → (∀ u ∈ ls, k + 2 ≤ u ∧ u < b0) →
        ∀ c ∈ ls.foldl (fun acc u =>
          let m := u + 1 - k
          let pu := pow64Lit u
          let cTail : PolyConstraint := { posPoly := prefSumLit u - prefSumLit k, negPoly := (u - k) * pu, rhsPos := hkzTailRhsNat m, rhsNeg := 0 }
          let cDrop : PolyConstraint := { posPoly := pow64Lit k, negPoly := pu, rhsPos := hkzDropRhsNat m, rhsNeg := 0 }
          cDrop :: cTail :: acc) acc, validPolyC s z c := by
      intro ls
      induction ls with
      | nil => intro acc ha _; exact ha
      | cons u us ih =>
        intro acc ha hus
        simp only [List.foldl_cons]
        apply ih
        · have ⟨hu1, hu2⟩ := hus u (List.mem_cons_self ..)
          have ⟨ht, hd⟩ := hkz_pair_fwd_valid hs160 hb0 hu1 hu2 hce_fwd
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc1
          · exact hd
          · rcases List.mem_cons.mp hc1 with rfl | hc2
            · exact ht
            · exact ha c hc2
        · intro w hw; exact hus w (List.mem_cons_of_mem u hw)
    have haccFwd := hfwd_ok (fastRange' (k + 2) (b0 - (k + 2))) acc0 hinit (fun u hu => by have := mem_fastRange' hu; omega)
    have hbwd_ok : ∀ (ls : List Nat) (acc : List PolyConstraint),
        (∀ c ∈ acc, validPolyC s z c) → (∀ i ∈ ls, a0 ≤ i ∧ i + 2 < k) →
        ∀ c ∈ ls.foldl (fun acc i =>
          let m := k - i
          let pi := pow64Lit i
          let cTailR : PolyConstraint := { posPoly := prefSumLit (k - 1) - prefSumLit i, negPoly := (k - 1 - i) * pow64Lit (k - 1), rhsPos := hkzTailRhsNat m, rhsNeg := 0 }
          let cDropR : PolyConstraint := { posPoly := pi, negPoly := pow64Lit (k - 1), rhsPos := hkzDropRhsNat m, rhsNeg := 0 }
          cDropR :: cTailR :: acc) acc, validPolyC s z c := by
      intro ls
      induction ls with
      | nil => intro acc ha _; exact ha
      | cons i is ih =>
        intro acc ha his
        simp only [List.foldl_cons]
        apply ih
        · have ⟨hi1, hi2⟩ := his i (List.mem_cons_self ..)
          have ⟨ht, hd⟩ := hkz_pair_bwd_valid (b0 := k) hs160 (by omega) hi1 hi2 hce_bwd
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc1
          · exact hd
          · rcases List.mem_cons.mp hc1 with rfl | hc2
            · exact ht
            · exact ha c hc2
        · intro j hj; exact his j (List.mem_cons_of_mem i hj)
    exact hbwd_ok (fastRange' a0 (k - 2 - a0)) _ haccFwd (fun i hi => by have := mem_fastRange' hi; omega)
  · exact hinit

theorem mkTop34CutPolyConstrs_valid {s b_prev m_split T_inner : Nat} {cuts : List CutSpec} {z : Nat → ℝ}
    (hyp : W6Top34BlockHyp s b_prev m_split T_inner z)
    (hcuts : ∀ c ∈ cuts, c.k ≤ s ∧ c.Valid z) :
    PolyConstrsValid s (mkTop34CutPolyConstrs s b_prev m_split cuts T_inner) z := by
  have hs160 := hyp.hs_le
  have hpow : ∀ i ≤ s, pow64Lit i = BASE64 ^ i := fun i hi => pow64Lit_eq (by omega)
  have hpref : ∀ i ≤ s, prefSumLit i = ∑ j ∈ Finset.range i, BASE64 ^ j := fun i hi => prefSumLit_eq (by omega)
  have hpair : ∀ (i rhs : Nat), i < s - 1 → z i - z (i + 1) ≤ ((rhs : Int) : ℝ) / (D24 : ℝ) →
      validPolyC s z { posPoly := pow64Lit i, negPoly := pow64Lit (i + 1), rhsPos := rhs, rhsNeg := 0 } := by
    intro i rhs hi hle
    have h1 := polyConstr_of_ranges (s := s) (c1 := 1) (a1 := i) (b1 := i + 1)
      (c2 := 1) (a2 := i + 1) (b2 := i + 2) (rhsQ24 := (rhs : Int)) (z := z)
      (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
      (by omega) (by omega) (by omega) (by omega)
      (by simpa [ico_succ_self''] using hle)
    have hp1 : pow64Lit i = 1 * ((∑ j ∈ Finset.range (i + 1), BASE64 ^ j) - ∑ j ∈ Finset.range i, BASE64 ^ j) := by
      rw [hpow i (by omega), one_mul, pow_eq_range_diff'']
    have hp2 : pow64Lit (i + 1) = 1 * ((∑ j ∈ Finset.range (i + 2), BASE64 ^ j) - ∑ j ∈ Finset.range (i + 1), BASE64 ^ j) := by
      rw [hpow (i + 1) (by omega), one_mul, pow_eq_range_diff'']
    dsimp only [validPolyC, PolyConstraint.rhsInt]; rw [hp1, hp2]; simpa using h1
  have ⟨hm1, hms⟩ := hyp.hm_bounds
  let lgsLoNat : Nat := lnGbLoLit s + EPS_TOP_LO_NAT
  let acc1 : List PolyConstraint := (fastRange' 1 (s - 1)).foldl (fun acc (r : Nat) =>
    { posPoly := 0, negPoly := prefSumLit r,
      rhsPos := r * (lnGbHiLit r + EPS_TOP_NAT),
      rhsNeg := r * lgsLoNat } :: acc) []
  have hacc1 : ∀ c ∈ acc1, validPolyC s z c := by
    apply foldl_cons_valid _ _ [] (fun _ h => by cases h)
    intro r hr
    have ⟨hr1, hrs⟩ := mem_fastRange' hr
    have hrs' : r < s := by have := hyp.hs_pos; omega
    have hrhs_eq : ((r * (lnGbHiLit r + EPS_TOP_NAT) : Nat) : Int) - ((r * lgsLoNat : Nat) : Int) =
        (r : Int) * ((lnGbCENat160 r : Int) + EPS_TOP_Q24 - ((lnGbCENat160Lo s : Int) + EPS_TOP_LO_Q24)) := by
      dsimp only [lgsLoNat, EPS_TOP_Q24, EPS_TOP_LO_Q24, lnGbCENat160Lo]
      rw [lnGbHiLit_eq (by omega)]; push_cast; ring
    have h1 := polyConstr_of_ranges (s := s) (c1 := 0) (a1 := 0) (b1 := 0)
      (c2 := 1) (a2 := 0) (b2 := r)
      (rhsQ24 := ((r * (lnGbHiLit r + EPS_TOP_NAT) : Nat) : Int) - ((r * lgsLoNat : Nat) : Int))
      (z := z) (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
      (le_refl 0) (Nat.zero_le s) (Nat.zero_le r) (by omega)
      (by rw [hrhs_eq]; simpa using hyp.hprefix r hr1 hrs')
    dsimp only [validPolyC, PolyConstraint.rhsInt]
    rw [hpref r (by omega)]; simpa using h1
  let cSplitVal : PolyConstraint := {
    posPoly := (s - m_split) * prefSumLit m_split,
    negPoly := m_split * (prefSumLit s - prefSumLit m_split),
    rhsPos  := s * (gsIterUQ24 s b_prev T_inner).getD m_split 0, rhsNeg := 0
  }
  have hcsplit : validPolyC s z cSplitVal := by
    have h1 := polyConstr_of_ranges (s := s) (c1 := s - m_split) (a1 := 0) (b1 := m_split)
      (c2 := m_split) (a2 := m_split) (b2 := s)
      (rhsQ24 := ((s * (gsIterUQ24 s b_prev T_inner).getD m_split 0 : Nat) : Int)) (z := z)
      (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
      (Nat.zero_le _) (by omega) (by omega) (le_refl _) (by simpa [Nat.cast_mul] using hyp.hsplit_U)
    dsimp only [validPolyC, cSplitVal, PolyConstraint.rhsInt]
    rw [hpref m_split (by omega), hpref s (le_refl _)]; simpa using h1
  have h1_init : ∀ c ∈ (cSplitVal :: acc1), validPolyC s z c := by
    intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
    · exact hcsplit
    · exact hacc1 c hc'
  let aH1 := addHalfW9 (cSplitVal :: acc1) 0 m_split
  let aH2 := addHalfW9 aH1 m_split s
  have haH1 : ∀ c ∈ aH1, validPolyC s z c := addHalfW9_valid hs160 (by omega) h1_init
    (fun i _ hi => hyp.hlovasz_lo i hi) (fun i _ hi k hk1 hk2 => hyp.hce_lo i hi k hk1 hk2)
  have haH2 : ∀ c ∈ aH2, validPolyC s z c := addHalfW9_valid hs160 (le_refl _) haH1
    (fun i hi1 hi2 => hyp.hlovasz_hi i hi1 hi2) (fun i hi1 hi2 k hk1 hk2 => hyp.hce_hi i hi1 hi2 k hk1 hk2)
  let accBase : List PolyConstraint :=
    { posPoly := 0, negPoly := prefSumLit s, rhsPos := 0, rhsNeg := 0 } ::
    { posPoly := prefSumLit s, negPoly := 0, rhsPos := 0, rhsNeg := 0 } ::
    { posPoly := pow64Lit (m_split - 1), negPoly := pow64Lit m_split, rhsPos := LN_BDRY34_NAT, rhsNeg := 0 } :: aH2
  have hbase_ok : ∀ c ∈ accBase, validPolyC s z c := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc1
    · have h1 := polyConstr_of_ranges (s := s) (c1 := 0) (a1 := 0) (b1 := 0)
        (c2 := 1) (a2 := 0) (b2 := s) (rhsQ24 := 0) (z := z)
        (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
        (le_refl 0) (Nat.zero_le _) (Nat.zero_le _) (le_refl _) (by rw [hyp.htop_sum]; norm_num)
      dsimp only [validPolyC, PolyConstraint.rhsInt]; rw [hpref s (le_refl _)]; simpa using h1
    · rcases List.mem_cons.mp hc1 with rfl | hc2
      · have h1 := polyConstr_of_ranges (s := s) (c1 := 1) (a1 := 0) (b1 := s)
          (c2 := 0) (a2 := 0) (b2 := 0) (rhsQ24 := 0) (z := z)
          (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
          (Nat.zero_le _) (le_refl _) (le_refl 0) (Nat.zero_le _) (by rw [hyp.htop_sum]; norm_num)
        dsimp only [validPolyC, PolyConstraint.rhsInt]; rw [hpref s (le_refl _)]; simpa using h1
      · rcases List.mem_cons.mp hc2 with rfl | hc3
        · have hbm := hpair (m_split - 1) LN_BDRY34_NAT (by omega) (by
            rw [Nat.sub_add_cancel hm1]; simpa [LN_BDRY34_Q24] using hyp.hbdry34)
          simpa [Nat.sub_add_cancel hm1] using hbm
        · exact haH2 c hc3
  have hcut_ok : ∀ c ∈ cuts, validPolyC s z (cutToPolyConstr c) := by
    intro c hc
    obtain ⟨hck, hcv⟩ := hcuts c hc
    unfold CutSpec.Valid at hcv
    unfold cutToPolyConstr
    cases his : c.isHi with
    | true =>
      rw [his] at hcv; simp only [↓reduceIte] at hcv
      have hsp := splitInt_eq c.boundQ24
      have h1 := polyConstr_of_ranges (s := s) (c1 := 1) (a1 := 0) (b1 := c.k)
        (c2 := 0) (a2 := 0) (b2 := 0) (rhsQ24 := c.boundQ24) (z := z)
        (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
        (Nat.zero_le _) hck (le_refl 0) (Nat.zero_le _) (by simpa using hcv)
      dsimp only [validPolyC, PolyConstraint.rhsInt]; rw [hpref c.k hck, hsp]; simpa using h1
    | false =>
      rw [his] at hcv; simp only [Bool.false_eq_true, ↓reduceIte] at hcv
      have hsp := splitInt_eq (-c.boundQ24)
      have hneg : -(∑ j ∈ Finset.Ico 0 c.k, z j) ≤ ((-c.boundQ24 : Int) : ℝ) / (D24 : ℝ) := by
        push_cast; rw [neg_div]; linarith only [hcv]
      have h1 := polyConstr_of_ranges (s := s) (c1 := 0) (a1 := 0) (b1 := 0)
        (c2 := 1) (a2 := 0) (b2 := c.k) (rhsQ24 := -c.boundQ24) (z := z)
        (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
        (le_refl 0) (Nat.zero_le _) (Nat.zero_le _) hck (by simpa using hneg)
      dsimp only [validPolyC, PolyConstraint.rhsInt]; rw [hpref c.k hck, hsp]; simpa using h1
  have hacc4_ok : ∀ c ∈ cuts.foldl (fun acc c => cutToPolyConstr c :: acc) accBase, validPolyC s z c :=
    foldl_cons_valid cuts cutToPolyConstr accBase hbase_ok hcut_ok
  have hanchors_ok : ∀ (ks : List Nat) (acc : List PolyConstraint),
      (∀ c ∈ acc, validPolyC s z c) →
      ∀ c ∈ ks.foldl (fun acc k =>
        if Nat.blt k m_split then addCutAnchorW9 0 m_split k acc
        else addCutAnchorW9 m_split s k acc) acc, validPolyC s z c := by
    intro ks
    induction ks with
    | nil => intro acc ha; exact ha
    | cons k ks' ih =>
      intro acc ha
      simp only [List.foldl_cons]
      apply ih
      split
      · exact addCutAnchorW9_valid hs160 (by omega) ha (fun i _ hi r hr1 hr2 => hyp.hce_lo i hi r hr1 hr2)
      · exact addCutAnchorW9_valid hs160 (le_refl _) ha (fun i hi1 hi2 r hr1 hr2 => hyp.hce_hi i hi1 hi2 r hr1 hr2)
  unfold PolyConstrsValid mkTop34CutPolyConstrs mkTop34CutPolyConstrsU; dsimp only
  intro c hc
  rw [List.mem_reverse] at hc
  exact hanchors_ok (uniqueCutKs cuts) _ hacc4_ok c hc

private theorem mkPolyInt_rhsInt'' (p n : Nat) (r : Int) :
    (mkPolyInt p n r).rhsInt = r := by
  cases r with
  | ofNat k => simp [mkPolyInt, PolyConstraint.rhsInt]
  | negSucc k => unfold mkPolyInt PolyConstraint.rhsInt; dsimp only; omega

/-- Master Soundness for Wave-9 Inner `Dm-2HKZ` Polytope (both-end `HKZ_TAIL`/`HKZ_DROP` + precomputed `uSplit`)! -/
theorem mkDm2HkzW9PolyConstrs_valid {s b_prev m_split uSplit : Nat}
    {t0Q24 : Int} {t1Opt : Option Int} {T_inner : Nat} {z : Nat → ℝ}
    (hyp : W6BlockHyp s b_prev m_split false t0Q24 t1Opt T_inner z)
    (hbp : b_prev ≠ 2)
    (hu : (gsIterUQ24 s b_prev T_inner).getD m_split 0 = uSplit) :
    PolyConstrsValid s (mkDm2HkzW9PolyConstrs s m_split uSplit t0Q24 t1Opt) z := by
  subst hu
  have hs160 := hyp.hs_le
  have hpow : ∀ i ≤ s, pow64Lit i = BASE64 ^ i := fun i hi => pow64Lit_eq (by omega)
  have hpref : ∀ i ≤ s, prefSumLit i = ∑ j ∈ Finset.range i, BASE64 ^ j := fun i hi => prefSumLit_eq (by omega)
  have hpair : ∀ (i rhs : Nat), i < s - 1 → z i - z (i + 1) ≤ ((rhs : Int) : ℝ) / (D24 : ℝ) →
      validPolyC s z { posPoly := pow64Lit i, negPoly := pow64Lit (i + 1), rhsPos := rhs, rhsNeg := 0 } := by
    intro i rhs hi hle
    have h1 := polyConstr_of_ranges (s := s) (c1 := 1) (a1 := i) (b1 := i + 1)
      (c2 := 1) (a2 := i + 1) (b2 := i + 2) (rhsQ24 := (rhs : Int)) (z := z)
      (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
      (by omega) (by omega) (by omega) (by omega)
      (by simpa [ico_succ_self''] using hle)
    have hp1 : pow64Lit i = 1 * ((∑ j ∈ Finset.range (i + 1), BASE64 ^ j) - ∑ j ∈ Finset.range i, BASE64 ^ j) := by
      rw [hpow i (by omega), one_mul, pow_eq_range_diff'']
    have hp2 : pow64Lit (i + 1) = 1 * ((∑ j ∈ Finset.range (i + 2), BASE64 ^ j) - ∑ j ∈ Finset.range (i + 1), BASE64 ^ j) := by
      rw [hpow (i + 1) (by omega), one_mul, pow_eq_range_diff'']
    dsimp only [validPolyC, PolyConstraint.rhsInt]; rw [hp1, hp2]; simpa using h1
  have ⟨hm1, hms⟩ := hyp.hm_bounds hbp
  let lgsLoNat : Nat := lnGbLoLit s + EPS_TOP_LO_NAT
  let acc1 : List PolyConstraint := (fastRange' 1 (s - 1)).foldl (fun acc (r : Nat) =>
    { posPoly := 0, negPoly := prefSumLit r,
      rhsPos := r * (lnGbHiLit r + EPS_TOP_NAT),
      rhsNeg := r * lgsLoNat } :: acc) []
  have hacc1 : ∀ c ∈ acc1, validPolyC s z c := by
    apply foldl_cons_valid _ _ [] (fun _ h => by cases h)
    intro r hr
    have ⟨hr1, hrs⟩ := mem_fastRange' hr
    have hrs' : r < s := by have := hyp.hs_pos; omega
    have hrhs_eq : ((r * (lnGbHiLit r + EPS_TOP_NAT) : Nat) : Int) - ((r * lgsLoNat : Nat) : Int) =
        (r : Int) * ((lnGbCENat160 r : Int) + EPS_TOP_Q24 - ((lnGbCENat160Lo s : Int) + EPS_TOP_LO_Q24)) := by
      dsimp only [lgsLoNat, EPS_TOP_Q24, EPS_TOP_LO_Q24, lnGbCENat160Lo]
      rw [lnGbHiLit_eq (by omega)]; push_cast; ring
    have h1 := polyConstr_of_ranges (s := s) (c1 := 0) (a1 := 0) (b1 := 0)
      (c2 := 1) (a2 := 0) (b2 := r)
      (rhsQ24 := ((r * (lnGbHiLit r + EPS_TOP_NAT) : Nat) : Int) - ((r * lgsLoNat : Nat) : Int))
      (z := z) (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
      (le_refl 0) (Nat.zero_le s) (Nat.zero_le r) (by omega)
      (by rw [hrhs_eq]; simpa using hyp.hprefix r hr1 hrs')
    dsimp only [validPolyC, PolyConstraint.rhsInt]
    rw [hpref r (by omega)]; simpa using h1
  let cSplitVal : PolyConstraint := {
    posPoly := (s - m_split) * prefSumLit m_split,
    negPoly := m_split * (prefSumLit s - prefSumLit m_split),
    rhsPos  := s * (gsIterUQ24 s b_prev T_inner).getD m_split 0, rhsNeg := 0
  }
  have hcsplit : validPolyC s z cSplitVal := by
    have h1 := polyConstr_of_ranges (s := s) (c1 := s - m_split) (a1 := 0) (b1 := m_split)
      (c2 := m_split) (a2 := m_split) (b2 := s)
      (rhsQ24 := ((s * (gsIterUQ24 s b_prev T_inner).getD m_split 0 : Nat) : Int)) (z := z)
      (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
      (Nat.zero_le _) (by omega) (by omega) (le_refl _) (by simpa [Nat.cast_mul] using hyp.hsplit_U hbp)
    dsimp only [validPolyC, cSplitVal, PolyConstraint.rhsInt]
    rw [hpref m_split (by omega), hpref s (le_refl _)]; simpa using h1
  have h1_init : ∀ c ∈ (cSplitVal :: acc1), validPolyC s z c := by
    intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
    · exact hcsplit
    · exact hacc1 c hc'
  let aH1 := addHalfW9 (cSplitVal :: acc1) 0 m_split
  let aH2 := addHalfW9 aH1 m_split s
  have haH1 : ∀ c ∈ aH1, validPolyC s z c := addHalfW9_valid hs160 (by omega) h1_init
    (fun i _ hi => hyp.hlovasz_lo hbp i hi) (fun i _ hi k hk1 hk2 => hyp.hce_lo hbp i hi k hk1 hk2)
  have haH2 : ∀ c ∈ aH2, validPolyC s z c := addHalfW9_valid hs160 (le_refl _) haH1
    (fun i hi1 hi2 => hyp.hlovasz_hi hbp i hi1 hi2) (fun i hi1 hi2 k hk1 hk2 => hyp.hce_hi hbp i hi1 hi2 k hk1 hk2)
  have hacc2 : ∀ c ∈ ({ posPoly := pow64Lit (m_split - 1), negPoly := pow64Lit m_split, rhsPos := LN_LLL_NAT, rhsNeg := 0 } :: aH2 : List PolyConstraint), validPolyC s z c := by
    intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
    · have hbm := hpair (m_split - 1) LN_LLL_NAT (by omega) (by
        rw [Nat.sub_add_cancel hm1]; simpa [LN_LLL_Q24] using hyp.hbdry_lll hbp)
      simpa [Nat.sub_add_cancel hm1] using hbm
    · exact haH2 c hc'
  have hctail : validPolyC s z ⟨pow64Lit (s - 1), 0, lnGbHiLit s + EPS_TOP_NAT, 0⟩ := by
    have hs2 := hyp.hs_pos
    have h1 := polyConstr_of_ranges (s := s) (c1 := 1) (a1 := s - 1) (b1 := s)
      (c2 := 0) (a2 := 0) (b2 := 0) (rhsQ24 := ((lnGbHiLit s + EPS_TOP_NAT : Nat) : Int)) (z := z)
      (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
      (by omega) (le_refl _) (le_refl 0) (Nat.zero_le _)
      (by
        have heq : Finset.Ico (s - 1) s = {s - 1} := by
          rw [show s = (s - 1) + 1 by omega]; exact ico_succ_self'' (s - 1)
        rw [heq, lnGbHiLit_eq hs160]; simpa [EPS_TOP_Q24] using hyp.hinner_tail rfl)
    dsimp only [validPolyC, PolyConstraint.rhsInt]
    rw [hpow (s - 1) (by omega), pow_eq_range_diff'' (s - 1), show (s - 1) + 1 = s by omega]
    simpa using h1
  have hct0 : validPolyC s z (mkPolyInt 0 (prefSumLit s) (-(s : Int) * t0Q24)) := by
    have h1 := polyConstr_of_ranges (s := s) (c1 := 0) (a1 := 0) (b1 := 0)
      (c2 := 1) (a2 := 0) (b2 := s) (rhsQ24 := -(s : Int) * t0Q24) (z := z)
      (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
      (le_refl 0) (Nat.zero_le _) (Nat.zero_le _) (le_refl _)
      (by simpa using hyp.hinner_t0 rfl)
    dsimp only [validPolyC]; rw [mkPolyInt_rhsInt'']
    have hp0 : (mkPolyInt 0 (prefSumLit s) (-(s : Int) * t0Q24)).posPoly = 0 := by cases (-(s : Int) * t0Q24) <;> rfl
    have hn0 : (mkPolyInt 0 (prefSumLit s) (-(s : Int) * t0Q24)).negPoly = prefSumLit s := by cases (-(s : Int) * t0Q24) <;> rfl
    rw [hp0, hn0, hpref s (le_refl _)]; simpa using h1
  unfold PolyConstrsValid mkDm2HkzW9PolyConstrs; dsimp only
  intro c hc
  rw [List.mem_reverse] at hc
  cases ht1 : t1Opt with
  | none =>
    rw [ht1] at hc
    rcases List.mem_cons.mp hc with rfl | hc1
    · exact hct0
    · rcases List.mem_cons.mp hc1 with rfl | hc2
      · exact hctail
      · exact hacc2 c hc2
  | some t1 =>
    rw [ht1] at hc
    rcases List.mem_cons.mp hc with rfl | hc1
    · have h1 := polyConstr_of_ranges (s := s) (c1 := 1) (a1 := 0) (b1 := s)
        (c2 := 0) (a2 := 0) (b2 := 0) (rhsQ24 := (s : Int) * t1) (z := z)
        (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
        (Nat.zero_le _) (le_refl _) (le_refl 0) (Nat.zero_le _)
        (by simpa using hyp.hinner_t1 rfl t1 ht1)
      have hp1 : (mkPolyInt (prefSumLit s) 0 ((s : Int) * t1)).posPoly = prefSumLit s := by cases ((s : Int) * t1) <;> rfl
      have hn1 : (mkPolyInt (prefSumLit s) 0 ((s : Int) * t1)).negPoly = 0 := by cases ((s : Int) * t1) <;> rfl
      rw [mkPolyInt_rhsInt'', hp1, hn1, hpref s (le_refl _)]; simpa using h1
    · rcases List.mem_cons.mp hc1 with rfl | hc2
      · exact hct0
      · rcases List.mem_cons.mp hc2 with rfl | hc3
        · exact hctail
        · exact hacc2 c hc3

/-! ## Section 3: Per-Depth Cycle Cost, Shared-`fn` `W9LeafCert`, & Recursive `W9CutTree` -/

private theorem foldl_leaf_witness {s j : Nat} {z : Nat → ℝ} {lgsR : ℝ}
    (sufs : List (W6SuffixCert × Nat)) (init : Nat)
    (hinit : ∃ (jStart : Nat) (_ : jStart ≤ j) (c : Nat) (_ : 0 < c) (bd : Nat),
      (c : ℝ) + ∑ u ∈ Finset.Ico jStart s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (bd : ℝ) / (D24 : ℝ) ∧
      Real.exp ((bd : ℝ) / (D24 : ℝ)) ≤ (init : ℝ))
    (hsufs : ∀ p ∈ sufs, p.1.jStart ≤ j →
      ∃ (jStart : Nat) (_ : jStart ≤ j) (c : Nat) (_ : 0 < c) (bd : Nat),
        (c : ℝ) + ∑ u ∈ Finset.Ico jStart s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (bd : ℝ) / (D24 : ℝ) ∧
        Real.exp ((bd : ℝ) / (D24 : ℝ)) ≤ (p.2 : ℝ)) :
    ∃ (jStart : Nat) (_ : jStart ≤ j) (c : Nat) (_ : 0 < c) (bd : Nat),
      (c : ℝ) + ∑ u ∈ Finset.Ico jStart s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (bd : ℝ) / (D24 : ℝ) ∧
      Real.exp ((bd : ℝ) / (D24 : ℝ)) ≤ ((sufs.foldl (fun acc p => if p.1.jStart ≤ j then min acc p.2 else acc) init : Nat) : ℝ) := by
  induction sufs generalizing init with
  | nil => exact hinit
  | cons p ps ih =>
    simp only [List.foldl_cons]
    apply ih
    · by_cases hjs : p.1.jStart ≤ j
      · simp only [hjs, ↓reduceIte]
        by_cases hmin : init ≤ p.2
        · rw [min_eq_left hmin]; exact hinit
        · rw [min_eq_right (by omega)]; exact hsufs p (List.mem_cons_self ..) hjs
      · simp only [hjs, ↓reduceIte]; exact hinit
    · intro q hq; exact hsufs q (List.mem_cons_of_mem p hq)

theorem checkW9Leaf_sound {s b_prev m_split cyCap : Nat} {cuts : List CutSpec} {leaf : W9LeafCert}
    {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp s b_prev m_split 25 z)
    (hcuts : ∀ c ∈ cuts, c.k ≤ s ∧ c.Valid z)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ))
    (hchk : checkW9Leaf s b_prev m_split cyCap cuts leaf = true) :
    w6EnumCyDepth s (leafNodeCapAt leaf) ≤ cyCap ∧
    ∀ j ≤ s, ∃ (jStart : Nat) (_ : jStart ≤ j) (c : Nat) (_ : 0 < c) (bd : Nat),
      (c : ℝ) + ∑ u ∈ Finset.Ico jStart s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (bd : ℝ) / (D24 : ℝ) ∧
      Real.exp ((bd : ℝ) / (D24 : ℝ)) ≤ (leafNodeCapAt leaf j : ℝ) := by
  unfold checkW9Leaf checkW9LeafU at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs_eq, hc_pos⟩, hlo_eq⟩, hhi_eq⟩, hbd_nn⟩, hexp_base⟩, hsufs_ok⟩, hfast_all⟩, hcy_le⟩ := hchk
  have hs : leaf.base.s = s := Nat.eq_of_beq_eq_true hs_eq
  have hc0 : 0 < leaf.base.cInt := Nat.le_of_ble_eq_true hc_pos
  have ⟨hchkBase, hchkSufs⟩ := checkW6FastWithSuffixes_spec _ _ _ _ hfast_all
  have hvalid : PolyConstrsValid leaf.base.s (mkTop34CutPolyConstrs s b_prev m_split cuts) z := by
    rw [hs]; exact mkTop34CutPolyConstrs_valid hyp hcuts
  have hstep : ∀ i < leaf.base.s - 1, z i - z (i + 1) ≤ (mkTop34StepFn m_split i : ℝ) / (D24 : ℝ) := by
    rw [hs]; exact mkTop34StepFn_valid hyp
  have hlo' : (leaf.base.lgsRLoQ24 : ℝ) / (D24 : ℝ) ≤ lgsR := by
    rw [hlo_eq]; push_cast; simpa only [lnGbCENat160Lo, Nat.cast_add] using hlgsLo
  have hhi' : lgsR ≤ (leaf.base.lgsRHiQ24 : ℝ) / (D24 : ℝ) := by
    rw [hhi_eq]; rw [lnGbHiLit_eq hyp.hs_le] at *; push_cast; simpa only [Nat.cast_add] using hlgsHi
  have hbox := checkW6FastCert_box_sound hvalid hstep hchkBase
  have hbase_log := checkW6FastCert_sound hvalid hstep hlo' hhi' hchkBase
  rw [hs] at hbase_log
  have hbd_cast : (leaf.base.boundQ24.toNat : ℝ) = (leaf.base.boundQ24 : ℝ) := by
    have : (leaf.base.boundQ24.toNat : Int) = leaf.base.boundQ24 := Int.toNat_of_nonneg hbd_nn
    exact_mod_cast this
  have hbase_exp : Real.exp ((leaf.base.boundQ24.toNat : ℝ) / (D24 : ℝ)) ≤ (leaf.baseCap : ℝ) := by
    simpa using (expMulCheckNat_sound hexp_base).2.2
  have hIco0 : Finset.Ico 0 s = Finset.range s := by ext x; simp
  refine ⟨Nat.le_of_ble_eq_true hcy_le, fun j _ => ?_⟩
  unfold leafNodeCapAt
  apply foldl_leaf_witness leaf.sufs leaf.baseCap
  · refine ⟨0, Nat.zero_le j, leaf.base.cInt, hc0, leaf.base.boundQ24.toNat, ?_, hbase_exp⟩
    rw [hIco0, hbd_cast]; exact hbase_log
  · intro p hp hjs
    have ⟨⟨hcp, hpnn⟩, hpexp⟩ := hsufs_ok p hp
    have hchkP := hchkSufs p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hlogP := checkW6SuffixCert_sound hvalid hbox hlo' hhi' hchkP
    rw [hs] at hlogP
    have hpcast : (p.1.boundQ24.toNat : ℝ) = (p.1.boundQ24 : ℝ) := by
      have : (p.1.boundQ24.toNat : Int) = p.1.boundQ24 := Int.toNat_of_nonneg hpnn
      exact_mod_cast this
    have hexpP : Real.exp ((p.1.boundQ24.toNat : ℝ) / (D24 : ℝ)) ≤ (p.2 : ℝ) := by
      simpa using (expMulCheckNat_sound hpexp).2.2
    exact ⟨p.1.jStart, hjs, p.1.cInt, Nat.le_of_ble_eq_true hcp, p.1.boundQ24.toNat,
      by rw [hpcast]; exact hlogP, hexpP⟩

def W9CutTreeOk (s b_prev m_split cyCap : Nat) (cuts : List CutSpec) : W9CutTree → Prop
  | .leaf c => checkW9Leaf s b_prev m_split cyCap cuts c = true
  | .node k midQ24 l r =>
      k ≤ s ∧
      W9CutTreeOk s b_prev m_split cyCap (cuts ++ [{ k := k, isHi := true, boundQ24 := midQ24 }]) l ∧
      W9CutTreeOk s b_prev m_split cyCap (cuts ++ [{ k := k, isHi := false, boundQ24 := midQ24 }]) r

theorem checkW9Leaf_of_U {s b_prev m_split uSplit cyCap : Nat} {cuts : List CutSpec} {leaf : W9LeafCert}
    (hu : (gsIterUQ24 s b_prev 25).getD m_split 0 = uSplit)
    (hchk : checkW9LeafU s m_split uSplit cyCap cuts leaf = true) :
    checkW9Leaf s b_prev m_split cyCap cuts leaf = true := by
  unfold checkW9Leaf; rwa [hu]

def W9CutTreeOkU (s m_split uSplit cyCap : Nat) (cuts : List CutSpec) : W9CutTree → Prop
  | .leaf c => checkW9LeafU s m_split uSplit cyCap cuts c = true
  | .node k midQ24 l r =>
      k ≤ s ∧
      W9CutTreeOkU s m_split uSplit cyCap (cuts ++ [{ k := k, isHi := true, boundQ24 := midQ24 }]) l ∧
      W9CutTreeOkU s m_split uSplit cyCap (cuts ++ [{ k := k, isHi := false, boundQ24 := midQ24 }]) r

theorem W9CutTreeOkU.toOk {s b_prev m_split uSplit cyCap : Nat}
    (hu : (gsIterUQ24 s b_prev 25).getD m_split 0 = uSplit) :
    ∀ (cuts : List CutSpec) (tree : W9CutTree),
      W9CutTreeOkU s m_split uSplit cyCap cuts tree →
      W9CutTreeOk s b_prev m_split cyCap cuts tree
  | cuts, .leaf c, h => checkW9Leaf_of_U hu h
  | cuts, .node k midQ24 l r, ⟨hk, hl, hr⟩ => ⟨hk, hl.toOk hu _ _, hr.toOk hu _ _⟩

theorem W9CutTreeOk.sound {s b_prev m_split cyCap : Nat} {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp s b_prev m_split 25 z)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∀ (cuts : List CutSpec) (tree : W9CutTree),
      (∀ c ∈ cuts, c.k ≤ s ∧ c.Valid z) →
      W9CutTreeOk s b_prev m_split cyCap cuts tree →
      ∃ N_at : Nat → Nat,
        w6EnumCyDepth s N_at ≤ cyCap ∧
        ∀ j ≤ s, ∃ (jStart : Nat) (_ : jStart ≤ j) (c : Nat) (_ : 0 < c) (bd : Nat),
          (c : ℝ) + ∑ u ∈ Finset.Ico jStart s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (bd : ℝ) / (D24 : ℝ) ∧
          Real.exp ((bd : ℝ) / (D24 : ℝ)) ≤ (N_at j : ℝ)
  | cuts, .leaf c, hcuts, hok =>
      let ⟨hcy, hdepth⟩ := checkW9Leaf_sound hyp hcuts hlgsLo hlgsHi hok
      ⟨leafNodeCapAt c, hcy, hdepth⟩
  | cuts, .node k midQ24 l r, hcuts, ⟨hk, hokL, hokR⟩ =>
      match le_total (∑ j ∈ Finset.Ico 0 k, z j) ((midQ24 : ℝ) / (D24 : ℝ)) with
      | Or.inl hle =>
          W9CutTreeOk.sound hyp hlgsLo hlgsHi (cuts ++ [{ k := k, isHi := true, boundQ24 := midQ24 }]) l
            (fun c hc => by
              rcases List.mem_append.mp hc with hc1 | hc2
              · exact hcuts c hc1
              · simp only [List.mem_singleton] at hc2; subst hc2; exact ⟨hk, by simpa [CutSpec.Valid] using hle⟩)
            hokL
      | Or.inr hge =>
          W9CutTreeOk.sound hyp hlgsLo hlgsHi (cuts ++ [{ k := k, isHi := false, boundQ24 := midQ24 }]) r
            (fun c hc => by
              rcases List.mem_append.mp hc with hc1 | hc2
              · exact hcuts c hc1
              · simp only [List.mem_singleton] at hc2; subst hc2; exact ⟨hk, by simpa [CutSpec.Valid] using hge⟩)
            hokR

#print axioms hkz_half_tail_drop
#print axioms mkTop34CutPolyConstrs_valid
#print axioms W9CutTreeOk.sound

/-! ## Section 4: Direct4 Polytope Soundness (`mkInnerDirectSpec_ok`, `mkTop34DirectSpec_ok`, `W9CutTreeOkD4.sound`) -/

section Direct4Bridge

open HermiteSVP.W6.PolyDirect

private theorem directRow_of_validPolyC {s : Nat} {z : Nat → ℝ} {dp dn drp drn : Nat}
    (h : validPolyC s z { posPoly := dp, negPoly := dn, rhsPos := drp, rhsNeg := drn }) :
    DirectRowValid s z dp dn drp drn := h

theorem mkInnerDirectSpec_ok {s b_prev m_split uSplit : Nat}
    {t0Q24 : Int} {t1Opt : Option Int} {z : Nat → ℝ}
    (hyp : W6BlockHyp s b_prev m_split false t0Q24 t1Opt 25 z)
    (hbp : b_prev ≠ 2) (hu : (gsIterUQ24 s b_prev 25).getD m_split 0 = uSplit) :
    DirectSpecOk (mkInnerDirectSpec s m_split uSplit t0Q24 t1Opt) z := by
  subst hu
  have hs160 := hyp.hs_le
  have ⟨hm1, hms⟩ := hyp.hm_bounds hbp
  have hpow : ∀ i ≤ s, pow64Lit i = BASE64 ^ i := fun i hi => pow64Lit_eq (by omega)
  have hpref : ∀ i ≤ s, prefSumLit i = ∑ j ∈ Finset.range i, BASE64 ^ j := fun i hi => prefSumLit_eq (by omega)
  have hpair : ∀ (i rhs : Nat), i < s - 1 → z i - z (i + 1) ≤ ((rhs : Int) : ℝ) / (D24 : ℝ) →
      DirectRowValid s z (pow64Lit i) (pow64Lit (i + 1)) rhs 0 := by
    intro i rhs hi hle
    have h1 := polyConstr_of_ranges (s := s) (c1 := 1) (a1 := i) (b1 := i + 1)
      (c2 := 1) (a2 := i + 1) (b2 := i + 2) (rhsQ24 := (rhs : Int)) (z := z)
      (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
      (by omega) (by omega) (by omega) (by omega) (by simpa [ico_succ_self''] using hle)
    rw [hpow i (by omega), hpow (i + 1) (by omega), pow_eq_range_diff'' i, pow_eq_range_diff'' (i + 1)]
    simpa [DirectRowValid] using h1
  have hceRow : ∀ (i k : Nat), 2 ≤ k → i + k ≤ s →
      ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ) →
      DirectRowValid s z ((k - 1) * pow64Lit i) (prefSumLit (i + k) - prefSumLit (i + 1)) (k * (lnGbHiLit k + EPS_FP_NAT)) 0 := by
    intro i k hk2 hiks hce
    have h1 := polyConstr_of_ranges (s := s) (c1 := k - 1) (a1 := i) (b1 := i + 1)
      (c2 := 1) (a2 := i + 1) (b2 := i + k) (rhsQ24 := ((k * (lnGbHiLit k + EPS_FP_NAT) : Nat) : Int)) (z := z)
      (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
      (by omega) (by omega) (by omega) (by omega)
      (by
        have hrew : (((k * (lnGbHiLit k + EPS_FP_NAT) : Nat) : Int) : ℝ) = ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) := by
          unfold EPS_FP_Q24; rw [lnGbHiLit_eq (by omega)]; push_cast; ring
        rw [hrew]; simpa [ico_succ_self''] using hce)
    rw [hpow i (by omega), pow_eq_range_diff'' i, hpref (i + k) (by omega), hpref (i + 1) (by omega)]
    simpa [DirectRowValid] using h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr1 hrs
    dsimp only [mkInnerDirectSpec] at hrs ⊢
    have hrhs_eq : ((r * (lnGbHiLit r + EPS_TOP_NAT) : Nat) : Int) - ((r * (lnGbLoLit s + EPS_TOP_LO_NAT) : Nat) : Int) =
        (r : Int) * ((lnGbCENat160 r : Int) + EPS_TOP_Q24 - ((lnGbCENat160Lo s : Int) + EPS_TOP_LO_Q24)) := by
      dsimp only [EPS_TOP_Q24, EPS_TOP_LO_Q24, lnGbCENat160Lo]; rw [lnGbHiLit_eq (by omega)]; push_cast; ring
    have h1 := polyConstr_of_ranges (s := s) (c1 := 0) (a1 := 0) (b1 := 0) (c2 := 1) (a2 := 0) (b2 := r)
      (rhsQ24 := ((r * (lnGbHiLit r + EPS_TOP_NAT) : Nat) : Int) - ((r * (lnGbLoLit s + EPS_TOP_LO_NAT) : Nat) : Int))
      (z := z) (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
      (le_refl 0) (Nat.zero_le s) (Nat.zero_le r) (by omega) (by rw [hrhs_eq]; simpa using hyp.hprefix r hr1 hrs)
    dsimp only [mkInnerDirectSpec, DirectRowValid]; rw [hpref r (by omega)]; simpa using h1
  · intro i hi
    dsimp only [mkInnerDirectSpec] at hi ⊢
    rcases hi with h1 | ⟨h1, h2⟩
    · exact hpair i LN_LOVASZ_NAT (by omega) (by simpa [LN_LOVASZ_Q24] using hyp.hlovasz_lo hbp i (by omega))
    · exact hpair i LN_LOVASZ_NAT (by omega) (by simpa [LN_LOVASZ_Q24] using hyp.hlovasz_hi hbp i h1 (by omega))
  · intro i k hk2 hik
    dsimp only [mkInnerDirectSpec] at hik ⊢
    rcases hik with h1 | ⟨h1, h2⟩
    · exact hceRow i k hk2 (by omega) (hyp.hce_lo hbp i (by omega) k hk2 h1)
    · exact hceRow i k hk2 (by omega) (hyp.hce_hi hbp i h1 (by omega) k hk2 h2)
  · intro a u hau hu'
    dsimp only [mkInnerDirectSpec] at hu' ⊢
    rcases hu' with h1 | ⟨h1, h2⟩
    · exact directRow_of_validPolyC (hkz_pair_fwd_valid (a0 := a) (b0 := m_split) (u := u) hs160 (by omega) hau h1
        (fun i _ hi k hk1 hk2 => hyp.hce_lo hbp i hi k hk1 hk2)).1
    · exact directRow_of_validPolyC (hkz_pair_fwd_valid (a0 := a) (b0 := s) (u := u) hs160 le_rfl hau h2
        (fun i hi1 hi2 k hk1 hk2 => hyp.hce_hi hbp i (by omega) hi2 k hk1 hk2)).1
  · intro a u hau hu'
    dsimp only [mkInnerDirectSpec] at hu' ⊢
    rcases hu' with h1 | ⟨h1, h2⟩
    · exact directRow_of_validPolyC (hkz_pair_fwd_valid (a0 := a) (b0 := m_split) (u := u) hs160 (by omega) hau h1
        (fun i _ hi k hk1 hk2 => hyp.hce_lo hbp i hi k hk1 hk2)).2
    · exact directRow_of_validPolyC (hkz_pair_fwd_valid (a0 := a) (b0 := s) (u := u) hs160 le_rfl hau h2
        (fun i hi1 hi2 k hk1 hk2 => hyp.hce_hi hbp i (by omega) hi2 k hk1 hk2)).2
  · have h1 := polyConstr_of_ranges (s := s) (c1 := s - m_split) (a1 := 0) (b1 := m_split)
      (c2 := m_split) (a2 := m_split) (b2 := s)
      (rhsQ24 := ((s * (gsIterUQ24 s b_prev 25).getD m_split 0 : Nat) : Int)) (z := z)
      (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
      (Nat.zero_le _) (by omega) (by omega) (le_refl _) (by simpa [Nat.cast_mul] using hyp.hsplit_U hbp)
    dsimp only [mkInnerDirectSpec, DirectRowValid]; rw [hpref m_split (by omega), hpref s (le_refl _)]; simpa using h1
  · have hbm := hpair (m_split - 1) LN_LLL_NAT (by omega) (by rw [Nat.sub_add_cancel hm1]; simpa [LN_LLL_Q24] using hyp.hbdry_lll hbp)
    dsimp only [mkInnerDirectSpec]; simpa [Nat.sub_add_cancel hm1] using hbm
  · intro h; cases h
  · intro _ ht1
    cases ht : t1Opt with
    | none => simp [mkInnerDirectSpec, ht] at ht1
    | some t1 =>
      have hsp := splitInt_eq ((s : Int) * t1)
      have h1 := polyConstr_of_ranges (s := s) (c1 := 1) (a1 := 0) (b1 := s) (c2 := 0) (a2 := 0) (b2 := 0)
        (rhsQ24 := (s : Int) * t1) (z := z) (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
        (Nat.zero_le _) (le_refl _) (le_refl 0) (Nat.zero_le _) (by simpa using hyp.hinner_t1 rfl t1 ht)
      dsimp only [mkInnerDirectSpec, DirectRowValid] at *
      rw [hpref s (le_refl _), hsp]; simpa using h1
  · intro h; cases h
  · intro _
    have hsp := splitInt_eq (-(s : Int) * t0Q24)
    have h1 := polyConstr_of_ranges (s := s) (c1 := 0) (a1 := 0) (b1 := 0) (c2 := 1) (a2 := 0) (b2 := s)
      (rhsQ24 := -(s : Int) * t0Q24) (z := z) (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
      (le_refl 0) (Nat.zero_le _) (Nat.zero_le _) (le_refl _) (by simpa using hyp.hinner_t0 rfl)
    dsimp only [mkInnerDirectSpec, DirectRowValid]; rw [hpref s (le_refl _), hsp]; simpa using h1
  · intro _
    have hs2 := hyp.hs_pos
    have h1 := polyConstr_of_ranges (s := s) (c1 := 1) (a1 := s - 1) (b1 := s) (c2 := 0) (a2 := 0) (b2 := 0)
      (rhsQ24 := ((lnGbHiLit s + EPS_TOP_NAT : Nat) : Int)) (z := z)
      (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
      (by omega) (le_refl _) (le_refl 0) (Nat.zero_le _)
      (by
        have heq : Finset.Ico (s - 1) s = {s - 1} := by rw [show s = (s - 1) + 1 by omega]; exact ico_succ_self'' (s - 1)
        rw [heq, lnGbHiLit_eq hs160]; simpa [EPS_TOP_Q24] using hyp.hinner_tail rfl)
    dsimp only [mkInnerDirectSpec, DirectRowValid]
    rw [hpow (s - 1) (by omega), pow_eq_range_diff'' (s - 1), show (s - 1) + 1 = s by omega]; simpa using h1
  · intro c hc; cases hc

theorem mkTop34DirectSpec_ok {s b_prev m_split uSplit : Nat} {cuts : List CutSpec} {z : Nat → ℝ}
    (hyp : W6Top34BlockHyp s b_prev m_split 25 z)
    (hu : (gsIterUQ24 s b_prev 25).getD m_split 0 = uSplit)
    (hcuts : ∀ c ∈ cuts, c.k ≤ s ∧ c.Valid z) :
    DirectSpecOk (mkTop34DirectSpec s m_split uSplit cuts) z := by
  subst hu
  have hs160 := hyp.hs_le
  have ⟨hm1, hms⟩ := hyp.hm_bounds
  have hpow : ∀ i ≤ s, pow64Lit i = BASE64 ^ i := fun i hi => pow64Lit_eq (by omega)
  have hpref : ∀ i ≤ s, prefSumLit i = ∑ j ∈ Finset.range i, BASE64 ^ j := fun i hi => prefSumLit_eq (by omega)
  have hpair : ∀ (i rhs : Nat), i < s - 1 → z i - z (i + 1) ≤ ((rhs : Int) : ℝ) / (D24 : ℝ) →
      DirectRowValid s z (pow64Lit i) (pow64Lit (i + 1)) rhs 0 := by
    intro i rhs hi hle
    have h1 := polyConstr_of_ranges (s := s) (c1 := 1) (a1 := i) (b1 := i + 1)
      (c2 := 1) (a2 := i + 1) (b2 := i + 2) (rhsQ24 := (rhs : Int)) (z := z)
      (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
      (by omega) (by omega) (by omega) (by omega) (by simpa [ico_succ_self''] using hle)
    rw [hpow i (by omega), hpow (i + 1) (by omega), pow_eq_range_diff'' i, pow_eq_range_diff'' (i + 1)]
    simpa [DirectRowValid] using h1
  have hceRow : ∀ (i k : Nat), 2 ≤ k → i + k ≤ s →
      ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ) →
      DirectRowValid s z ((k - 1) * pow64Lit i) (prefSumLit (i + k) - prefSumLit (i + 1)) (k * (lnGbHiLit k + EPS_FP_NAT)) 0 := by
    intro i k hk2 hiks hce
    have h1 := polyConstr_of_ranges (s := s) (c1 := k - 1) (a1 := i) (b1 := i + 1)
      (c2 := 1) (a2 := i + 1) (b2 := i + k) (rhsQ24 := ((k * (lnGbHiLit k + EPS_FP_NAT) : Nat) : Int)) (z := z)
      (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
      (by omega) (by omega) (by omega) (by omega)
      (by
        have hrew : (((k * (lnGbHiLit k + EPS_FP_NAT) : Nat) : Int) : ℝ) = ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) := by
          unfold EPS_FP_Q24; rw [lnGbHiLit_eq (by omega)]; push_cast; ring
        rw [hrew]; simpa [ico_succ_self''] using hce)
    rw [hpow i (by omega), pow_eq_range_diff'' i, hpref (i + k) (by omega), hpref (i + 1) (by omega)]
    simpa [DirectRowValid] using h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr1 hrs
    dsimp only [mkTop34DirectSpec] at hrs ⊢
    have hrhs_eq : ((r * (lnGbHiLit r + EPS_TOP_NAT) : Nat) : Int) - ((r * (lnGbLoLit s + EPS_TOP_LO_NAT) : Nat) : Int) =
        (r : Int) * ((lnGbCENat160 r : Int) + EPS_TOP_Q24 - ((lnGbCENat160Lo s : Int) + EPS_TOP_LO_Q24)) := by
      dsimp only [EPS_TOP_Q24, EPS_TOP_LO_Q24, lnGbCENat160Lo]; rw [lnGbHiLit_eq (by omega)]; push_cast; ring
    have h1 := polyConstr_of_ranges (s := s) (c1 := 0) (a1 := 0) (b1 := 0) (c2 := 1) (a2 := 0) (b2 := r)
      (rhsQ24 := ((r * (lnGbHiLit r + EPS_TOP_NAT) : Nat) : Int) - ((r * (lnGbLoLit s + EPS_TOP_LO_NAT) : Nat) : Int))
      (z := z) (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
      (le_refl 0) (Nat.zero_le s) (Nat.zero_le r) (by omega) (by rw [hrhs_eq]; simpa using hyp.hprefix r hr1 hrs)
    dsimp only [mkTop34DirectSpec, DirectRowValid]; rw [hpref r (by omega)]; simpa using h1
  · intro i hi
    dsimp only [mkTop34DirectSpec] at hi ⊢
    rcases hi with h1 | ⟨h1, h2⟩
    · exact hpair i LN_LOVASZ_NAT (by omega) (by simpa [LN_LOVASZ_Q24] using hyp.hlovasz_lo i (by omega))
    · exact hpair i LN_LOVASZ_NAT (by omega) (by simpa [LN_LOVASZ_Q24] using hyp.hlovasz_hi i h1 (by omega))
  · intro i k hk2 hik
    dsimp only [mkTop34DirectSpec] at hik ⊢
    rcases hik with h1 | ⟨h1, h2⟩
    · exact hceRow i k hk2 (by omega) (hyp.hce_lo i (by omega) k hk2 h1)
    · exact hceRow i k hk2 (by omega) (hyp.hce_hi i h1 (by omega) k hk2 h2)
  · intro a u hau hu'
    dsimp only [mkTop34DirectSpec] at hu' ⊢
    rcases hu' with h1 | ⟨h1, h2⟩
    · exact directRow_of_validPolyC (hkz_pair_fwd_valid (a0 := a) (b0 := m_split) (u := u) hs160 (by omega) hau h1
        (fun i _ hi k hk1 hk2 => hyp.hce_lo i hi k hk1 hk2)).1
    · exact directRow_of_validPolyC (hkz_pair_fwd_valid (a0 := a) (b0 := s) (u := u) hs160 le_rfl hau h2
        (fun i hi1 hi2 k hk1 hk2 => hyp.hce_hi i (by omega) hi2 k hk1 hk2)).1
  · intro a u hau hu'
    dsimp only [mkTop34DirectSpec] at hu' ⊢
    rcases hu' with h1 | ⟨h1, h2⟩
    · exact directRow_of_validPolyC (hkz_pair_fwd_valid (a0 := a) (b0 := m_split) (u := u) hs160 (by omega) hau h1
        (fun i _ hi k hk1 hk2 => hyp.hce_lo i hi k hk1 hk2)).2
    · exact directRow_of_validPolyC (hkz_pair_fwd_valid (a0 := a) (b0 := s) (u := u) hs160 le_rfl hau h2
        (fun i hi1 hi2 k hk1 hk2 => hyp.hce_hi i (by omega) hi2 k hk1 hk2)).2
  · have h1 := polyConstr_of_ranges (s := s) (c1 := s - m_split) (a1 := 0) (b1 := m_split)
      (c2 := m_split) (a2 := m_split) (b2 := s)
      (rhsQ24 := ((s * (gsIterUQ24 s b_prev 25).getD m_split 0 : Nat) : Int)) (z := z)
      (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
      (Nat.zero_le _) (by omega) (by omega) (le_refl _) (by simpa [Nat.cast_mul] using hyp.hsplit_U)
    dsimp only [mkTop34DirectSpec, DirectRowValid]; rw [hpref m_split (by omega), hpref s (le_refl _)]; simpa using h1
  · have hbm := hpair (m_split - 1) LN_BDRY34_NAT (by omega) (by rw [Nat.sub_add_cancel hm1]; simpa [LN_BDRY34_Q24] using hyp.hbdry34)
    dsimp only [mkTop34DirectSpec]; simpa [Nat.sub_add_cancel hm1] using hbm
  · intro _
    have h1 := polyConstr_of_ranges (s := s) (c1 := 1) (a1 := 0) (b1 := s) (c2 := 0) (a2 := 0) (b2 := 0)
      (rhsQ24 := 0) (z := z) (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
      (Nat.zero_le _) (le_refl _) (le_refl 0) (Nat.zero_le _) (by rw [hyp.htop_sum]; norm_num)
    dsimp only [mkTop34DirectSpec, DirectRowValid]; rw [hpref s (le_refl _)]; simpa using h1
  · intro h; cases h
  · intro _
    have h1 := polyConstr_of_ranges (s := s) (c1 := 0) (a1 := 0) (b1 := 0) (c2 := 1) (a2 := 0) (b2 := s)
      (rhsQ24 := 0) (z := z) (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
      (le_refl 0) (Nat.zero_le _) (Nat.zero_le _) (le_refl _) (by rw [hyp.htop_sum]; norm_num)
    dsimp only [mkTop34DirectSpec, DirectRowValid]; rw [hpref s (le_refl _)]; simpa using h1
  · intro h; cases h
  · intro h; cases h
  · intro c hc hck
    obtain ⟨_, hcv⟩ := hcuts c hc
    unfold CutSpec.Valid at hcv
    constructor
    · intro his
      rw [his] at hcv; simp only [↓reduceIte] at hcv
      have hsp := splitInt_eq c.boundQ24
      have h1 := polyConstr_of_ranges (s := s) (c1 := 1) (a1 := 0) (b1 := c.k) (c2 := 0) (a2 := 0) (b2 := 0)
        (rhsQ24 := c.boundQ24) (z := z) (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
        (Nat.zero_le _) hck (le_refl 0) (Nat.zero_le _) (by simpa using hcv)
      dsimp only [mkTop34DirectSpec, DirectRowValid]; rw [hpref c.k hck, hsp]; simpa using h1
    · intro his
      rw [his] at hcv; simp only [Bool.false_eq_true, ↓reduceIte] at hcv
      have hsp := splitInt_eq (-c.boundQ24)
      have hneg : -(∑ j ∈ Finset.Ico 0 c.k, z j) ≤ ((-c.boundQ24 : Int) : ℝ) / (D24 : ℝ) := by push_cast; rw [neg_div]; linarith only [hcv]
      have h1 := polyConstr_of_ranges (s := s) (c1 := 0) (a1 := 0) (b1 := 0) (c2 := 1) (a2 := 0) (b2 := c.k)
        (rhsQ24 := -c.boundQ24) (z := z) (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
        (le_refl 0) (Nat.zero_le _) (Nat.zero_le _) hck (by simpa using hneg)
      dsimp only [mkTop34DirectSpec, DirectRowValid]; rw [hpref c.k hck, hsp]; simpa using h1

theorem checkW9LeafDirect4_sound {s b_prev m_split uSplit cyCap : Nat} {cuts : List CutSpec} {leaf : W9LeafCert}
    {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp s b_prev m_split 25 z)
    (hu : (gsIterUQ24 s b_prev 25).getD m_split 0 = uSplit)
    (hcuts : ∀ c ∈ cuts, c.k ≤ s ∧ c.Valid z)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ))
    (hchk : checkW9LeafDirect4 s m_split uSplit cyCap cuts leaf = true) :
    w6EnumCyDepth s (leafNodeCapAt leaf) ≤ cyCap ∧
    ∀ j ≤ s, ∃ (jStart : Nat) (_ : jStart ≤ j) (c : Nat) (_ : 0 < c) (bd : Nat),
      (c : ℝ) + ∑ u ∈ Finset.Ico jStart s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (bd : ℝ) / (D24 : ℝ) ∧
      Real.exp ((bd : ℝ) / (D24 : ℝ)) ≤ (leafNodeCapAt leaf j : ℝ) := by
  unfold checkW9LeafDirect4 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs_eq, hc_pos⟩, hlo_eq⟩, hhi_eq⟩, hbd_nn⟩, hexp_base⟩, hsufs_ok⟩, hfast_all⟩, hcy_le⟩ := hchk
  have hs : leaf.base.s = s := Nat.eq_of_beq_eq_true hs_eq
  have hc0 : 0 < leaf.base.cInt := Nat.le_of_ble_eq_true hc_pos
  have ⟨hchkBase, hchkSufs⟩ := checkW6Direct4WithSuffixes_spec _ _ _ _ hfast_all
  have hsp : DirectSpecOk (mkTop34DirectSpec s m_split uSplit cuts) z := mkTop34DirectSpec_ok hyp hu hcuts
  have hstep : ∀ i < leaf.base.s - 1, z i - z (i + 1) ≤ (mkTop34StepFn m_split i : ℝ) / (D24 : ℝ) := by
    rw [hs]; exact mkTop34StepFn_valid hyp
  have hlo' : (leaf.base.lgsRLoQ24 : ℝ) / (D24 : ℝ) ≤ lgsR := by
    rw [hlo_eq]; push_cast; simpa only [lnGbCENat160Lo, Nat.cast_add] using hlgsLo
  have hhi' : lgsR ≤ (leaf.base.lgsRHiQ24 : ℝ) / (D24 : ℝ) := by
    rw [hhi_eq]; rw [lnGbHiLit_eq hyp.hs_le] at *; push_cast; simpa only [Nat.cast_add] using hlgsHi
  have hbox := checkW6Direct4Cert_box_sound hsp hstep hchkBase
  have hbase_log := checkW6Direct4Cert_sound hsp hstep hlo' hhi' hchkBase
  rw [hs] at hbase_log
  have hbd_cast : (leaf.base.boundQ24.toNat : ℝ) = (leaf.base.boundQ24 : ℝ) := by
    have : (leaf.base.boundQ24.toNat : Int) = leaf.base.boundQ24 := Int.toNat_of_nonneg hbd_nn
    exact_mod_cast this
  have hbase_exp : Real.exp ((leaf.base.boundQ24.toNat : ℝ) / (D24 : ℝ)) ≤ (leaf.baseCap : ℝ) := by
    simpa using (expMulCheckNat_sound hexp_base).2.2
  have hIco0 : Finset.Ico 0 s = Finset.range s := by ext x; simp
  refine ⟨Nat.le_of_ble_eq_true hcy_le, fun j _ => ?_⟩
  unfold leafNodeCapAt
  apply foldl_leaf_witness leaf.sufs leaf.baseCap
  · refine ⟨0, Nat.zero_le j, leaf.base.cInt, hc0, leaf.base.boundQ24.toNat, ?_, hbase_exp⟩
    rw [hIco0, hbd_cast]; exact hbase_log
  · intro p hp hjs
    have ⟨⟨hcp, hpnn⟩, hpexp⟩ := hsufs_ok p hp
    have hchkP := hchkSufs p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hlogP := checkW6Direct4SuffixCert_sound hsp hbox hlo' hhi' hchkP
    rw [hs] at hlogP
    have hpcast : (p.1.boundQ24.toNat : ℝ) = (p.1.boundQ24 : ℝ) := by
      have : (p.1.boundQ24.toNat : Int) = p.1.boundQ24 := Int.toNat_of_nonneg hpnn
      exact_mod_cast this
    have hexpP : Real.exp ((p.1.boundQ24.toNat : ℝ) / (D24 : ℝ)) ≤ (p.2 : ℝ) := by
      simpa using (expMulCheckNat_sound hpexp).2.2
    exact ⟨p.1.jStart, hjs, p.1.cInt, Nat.le_of_ble_eq_true hcp, p.1.boundQ24.toNat,
      by rw [hpcast]; exact hlogP, hexpP⟩

def W9CutTreeOkD4 (s m_split uSplit cyCap : Nat) (cuts : List CutSpec) : W9CutTree → Prop
  | .leaf c => checkW9LeafDirect4 s m_split uSplit cyCap cuts c = true
  | .node k midQ24 l r =>
      k ≤ s ∧
      W9CutTreeOkD4 s m_split uSplit cyCap (cuts ++ [{ k := k, isHi := true, boundQ24 := midQ24 }]) l ∧
      W9CutTreeOkD4 s m_split uSplit cyCap (cuts ++ [{ k := k, isHi := false, boundQ24 := midQ24 }]) r

theorem W9CutTreeOkD4.sound {s b_prev m_split uSplit cyCap : Nat} {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp s b_prev m_split 25 z)
    (hu : (gsIterUQ24 s b_prev 25).getD m_split 0 = uSplit)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∀ (cuts : List CutSpec) (tree : W9CutTree),
      (∀ c ∈ cuts, c.k ≤ s ∧ c.Valid z) →
      W9CutTreeOkD4 s m_split uSplit cyCap cuts tree →
      ∃ N_at : Nat → Nat,
        w6EnumCyDepth s N_at ≤ cyCap ∧
        ∀ j ≤ s, ∃ (jStart : Nat) (_ : jStart ≤ j) (c : Nat) (_ : 0 < c) (bd : Nat),
          (c : ℝ) + ∑ u ∈ Finset.Ico jStart s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (bd : ℝ) / (D24 : ℝ) ∧
          Real.exp ((bd : ℝ) / (D24 : ℝ)) ≤ (N_at j : ℝ)
  | cuts, .leaf c, hcuts, hok =>
      let ⟨hcy, hdepth⟩ := checkW9LeafDirect4_sound hyp hu hcuts hlgsLo hlgsHi hok
      ⟨leafNodeCapAt c, hcy, hdepth⟩
  | cuts, .node k midQ24 l r, hcuts, ⟨hk, hokL, hokR⟩ =>
      match le_total (∑ j ∈ Finset.Ico 0 k, z j) ((midQ24 : ℝ) / (D24 : ℝ)) with
      | Or.inl hle =>
          W9CutTreeOkD4.sound hyp hu hlgsLo hlgsHi (cuts ++ [{ k := k, isHi := true, boundQ24 := midQ24 }]) l
            (fun c hc => by
              rcases List.mem_append.mp hc with hc1 | hc2
              · exact hcuts c hc1
              · simp only [List.mem_singleton] at hc2; subst hc2; exact ⟨hk, by simpa [CutSpec.Valid] using hle⟩)
            hokL
      | Or.inr hge =>
          W9CutTreeOkD4.sound hyp hu hlgsLo hlgsHi (cuts ++ [{ k := k, isHi := false, boundQ24 := midQ24 }]) r
            (fun c hc => by
              rcases List.mem_append.mp hc with hc1 | hc2
              · exact hcuts c hc1
              · simp only [List.mem_singleton] at hc2; subst hc2; exact ⟨hk, by simpa [CutSpec.Valid] using hge⟩)
            hokR

#print axioms mkInnerDirectSpec_ok
#print axioms mkTop34DirectSpec_ok
#print axioms W9CutTreeOkD4.sound

end Direct4Bridge

end HermiteSVP.W6.PolyTop34Cut
