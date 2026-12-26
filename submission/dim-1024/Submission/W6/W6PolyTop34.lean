import Submission.W6.W6MathBase

/-!
# Wave-6 TOP-Level `δ = 3/4` Boundary Polytope & Swap Bound (`W6PolyTop34`)

O(1) literal decision-tree builder (`pow64Lit`, `prefSumLit`, `lnGbHiLit`, `lnGbLoLit`, `fastRange'`):
1. `LN_BDRY34_NAT := 11629080` (`≥ ln(2) = ln(1 / (3/4 - 1/4))`).
2. `mkTop34PolyConstrs` & `mkTop34StepFn`: identical to `mkDm2HkzPolyConstrs` (`isTop = true`,
   `b_prev ≠ 2`) with the single boundary constraint `m_split - 1 | m_split` relaxed from
   `LN_LLL_NAT` (`δ = 99/100`) to `LN_BDRY34_NAT` (`δ = 3/4`).
3. `dm2hkz_boundary34_swaps_le`: pure-algebra proof via `(50/37)^20 ≤ (4/3)^21` that
   `20 * K ≤ 21 * E` (`28.6×` fewer TOP boundary swaps!).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

namespace HermiteSVP.W6.PolyTop34

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase

def LN_BDRY34_NAT : Nat := 11629080  -- ceil(ln(2) * 2^24) >= ln(1 / (3/4 - 1/4))
def LN_BDRY34_Q24 : Int := LN_BDRY34_NAT

theorem ln_two_le_bdry34 : Real.log 2 ≤ (LN_BDRY34_NAT : ℝ) / (D24 : ℝ) := by
  have hlt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  unfold LN_BDRY34_NAT D24
  linarith

/-- Pure-`Nat` TOP-level `δ = 3/4` polytope constraint builder (`b_prev ≠ 2`, `isTop = true`). -/
def mkTop34PolyConstrs (s b_prev m_split : Nat) (T_inner : Nat := 25) : Array PolyConstraint :=
  let lgsLoNat : Nat := lnGbLoLit s + EPS_TOP_LO_NAT
  let acc1 : List PolyConstraint := (fastRange' 1 (s - 1)).foldl (fun acc (r : Nat) =>
    { posPoly := 0, negPoly := prefSumLit r,
      rhsPos := r * (lnGbHiLit r + EPS_TOP_NAT),
      rhsNeg := r * lgsLoNat } :: acc) []
  let U := gsIterUQ24 s b_prev T_inner
  let cSplit : PolyConstraint := {
    posPoly := (s - m_split) * prefSumLit m_split,
    negPoly := m_split * (prefSumLit s - prefSumLit m_split),
    rhsPos  := s * U.getD m_split 0,
    rhsNeg  := 0
  }
  let addHalf (acc0 : List PolyConstraint) (a0 b0 : Nat) : List PolyConstraint :=
    (fastRange' a0 (b0 - 1 - a0)).foldl (fun acc i =>
      let Lmax := b0 - i
      let pi := pow64Lit i
      let pi1 := pow64Lit (i + 1)
      let pfi1 := prefSumLit (i + 1)
      let accL := { posPoly := pi, negPoly := pi1,
                    rhsPos := LN_LOVASZ_NAT, rhsNeg := 0 } :: acc
      let ks := (SPARSE_K.filter (fun k => Nat.blt k Lmax)) ++ [Lmax]
      ks.foldl (fun a k =>
        { posPoly := (k - 1) * pi,
          negPoly := prefSumLit (i + k) - pfi1,
          rhsPos  := k * (lnGbHiLit k + EPS_FP_NAT),
          rhsNeg  := 0 } :: a) accL) acc0
  let aH1 := addHalf (cSplit :: acc1) 0 m_split
  let aH2 := addHalf aH1 m_split s
  let acc2 := { posPoly := pow64Lit (m_split - 1), negPoly := pow64Lit m_split,
                rhsPos := LN_BDRY34_NAT, rhsNeg := 0 } :: aH2
  let acc3 :=
    { posPoly := 0, negPoly := prefSumLit s, rhsPos := 0, rhsNeg := 0 } ::
    { posPoly := prefSumLit s, negPoly := 0, rhsPos := 0, rhsNeg := 0 } :: acc2
  acc3.reverse.toArray

/-- Pure-`Nat` step-bound function matching `mkTop34PolyConstrs`. -/
def mkTop34StepFn (m_split i : Nat) : Nat :=
  match Nat.beq i (m_split - 1) with
  | true => LN_BDRY34_NAT
  | false => LN_LOVASZ_NAT

/-- Exact hypotheses for TOP-level `δ = 3/4` boundary `Dm-2HKZ` blocks. -/
structure W6Top34BlockHyp (s b_prev m_split T_inner : Nat) (z : Nat → ℝ) : Prop where
  hs_pos : 2 ≤ s
  hs_le  : s ≤ 160
  hbp_ne : b_prev ≠ 2
  hm_bounds : 1 ≤ m_split ∧ m_split < s
  hprefix : ∀ r, 1 ≤ r → r < s →
    - (∑ j ∈ Finset.Ico 0 r, z j) ≤
      ((r : Int) * ((lnGbCENat160 r : Int) + EPS_TOP_Q24 - ((lnGbCENat160Lo s : Int) + EPS_TOP_LO_Q24)) : ℝ) / (D24 : ℝ)
  hsplit_U :
    ((s - m_split : Nat) : ℝ) * (∑ j ∈ Finset.Ico 0 m_split, z j) -
    (m_split : ℝ) * (∑ j ∈ Finset.Ico m_split s, z j) ≤
      ((s : Int) * ((gsIterUQ24 s b_prev T_inner).getD m_split 0 : Int) : ℝ) / (D24 : ℝ)
  hlovasz_lo : ∀ i < m_split - 1, z i - z (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)
  hlovasz_hi : ∀ i, m_split ≤ i → i < s - 1 → z i - z (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)
  hce_lo : ∀ i < m_split - 1, ∀ k, 2 ≤ k → i + k ≤ m_split →
    ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
      ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)
  hce_hi : ∀ i, m_split ≤ i → i < s - 1 → ∀ k, 2 ≤ k → i + k ≤ s →
    ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
      ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)
  hbdry34 : z (m_split - 1) - z m_split ≤ (LN_BDRY34_Q24 : ℝ) / (D24 : ℝ)
  htop_sum : ∑ j ∈ Finset.Ico 0 s, z j = 0

private theorem ico_succ_self' (i : Nat) : Finset.Ico i (i + 1) = {i} := by
  ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega

private theorem pow_eq_range_diff' (i : Nat) :
    BASE64 ^ i = (∑ j ∈ Finset.range (i + 1), BASE64 ^ j) - (∑ j ∈ Finset.range i, BASE64 ^ j) := by
  rw [Finset.sum_range_succ]; omega

/-- Soundness of `mkTop34PolyConstrs`! -/
theorem mkTop34PolyConstrs_valid {s b_prev m_split T_inner : Nat} {z : Nat → ℝ}
    (hyp : W6Top34BlockHyp s b_prev m_split T_inner z) :
    PolyConstrsValid s (mkTop34PolyConstrs s b_prev m_split T_inner) z := by
  have hs160 := hyp.hs_le
  have hpow : ∀ i ≤ s, pow64Lit i = BASE64 ^ i := fun i hi => pow64Lit_eq (by omega)
  have hpref : ∀ i ≤ s, prefSumLit i = ∑ j ∈ Finset.range i, BASE64 ^ j := fun i hi => prefSumLit_eq (by omega)
  let hP : PolyConstraint → Prop := fun c =>
    c.posPoly < BASE64 ^ s ∧ c.negPoly < BASE64 ^ s ∧
    (∀ j < s, polyDigit c.posPoly j ≤ MAX_COEFF_VAL ∧ polyDigit c.negPoly j ≤ MAX_COEFF_VAL) ∧
    evalPoly s c.posPoly c.negPoly z ≤ (c.rhsInt : ℝ) / (D24 : ℝ)
  have hfold_cons : ∀ {α : Type} (ls : List α) (f : α → PolyConstraint) (init : List PolyConstraint),
      (∀ c ∈ init, hP c) → (∀ x ∈ ls, hP (f x)) →
      ∀ c ∈ ls.foldl (fun acc x => f x :: acc) init, hP c := by
    intro α ls f
    induction ls with
    | nil => intro init hi _; exact hi
    | cons x xs ih =>
      intro init hi hf
      simp only [List.foldl_cons]
      apply ih (f x :: init)
      · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
        · exact hf x (List.mem_cons_self ..)
        · exact hi c hc'
      · intro y hy; exact hf y (List.mem_cons_of_mem x hy)
  have hpair : ∀ (i rhs : Nat), i < s - 1 → z i - z (i + 1) ≤ ((rhs : Int) : ℝ) / (D24 : ℝ) →
      hP { posPoly := pow64Lit i, negPoly := pow64Lit (i + 1), rhsPos := rhs, rhsNeg := 0 } := by
    intro i rhs hi hle
    have h1 := polyConstr_of_ranges (s := s) (c1 := 1) (a1 := i) (b1 := i + 1)
      (c2 := 1) (a2 := i + 1) (b2 := i + 2) (rhsQ24 := (rhs : Int)) (z := z)
      (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
      (by omega) (by omega) (by omega) (by omega)
      (by simpa [ico_succ_self'] using hle)
    have hp1 : pow64Lit i = 1 * ((∑ j ∈ Finset.range (i + 1), BASE64 ^ j) - ∑ j ∈ Finset.range i, BASE64 ^ j) := by
      rw [hpow i (by omega), one_mul, pow_eq_range_diff']
    have hp2 : pow64Lit (i + 1) = 1 * ((∑ j ∈ Finset.range (i + 2), BASE64 ^ j) - ∑ j ∈ Finset.range (i + 1), BASE64 ^ j) := by
      rw [hpow (i + 1) (by omega), one_mul, pow_eq_range_diff']
    dsimp only [hP, PolyConstraint.rhsInt]; rw [hp1, hp2]; simpa using h1
  have ⟨hm1, hms⟩ := hyp.hm_bounds
  let lgsLoNat : Nat := lnGbLoLit s + EPS_TOP_LO_NAT
  let acc1 : List PolyConstraint := (fastRange' 1 (s - 1)).foldl (fun acc (r : Nat) =>
    { posPoly := 0, negPoly := prefSumLit r,
      rhsPos := r * (lnGbHiLit r + EPS_TOP_NAT),
      rhsNeg := r * lgsLoNat } :: acc) []
  have hacc1 : ∀ c ∈ acc1, hP c := by
    apply hfold_cons _ _ [] (fun _ h => by cases h)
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
    dsimp only [hP, PolyConstraint.rhsInt]
    rw [hpref r (by omega)]; simpa using h1
  let cSplitVal : PolyConstraint := {
    posPoly := (s - m_split) * prefSumLit m_split,
    negPoly := m_split * (prefSumLit s - prefSumLit m_split),
    rhsPos  := s * (gsIterUQ24 s b_prev T_inner).getD m_split 0, rhsNeg := 0
  }
  have hcsplit : hP cSplitVal := by
    have h1 := polyConstr_of_ranges (s := s) (c1 := s - m_split) (a1 := 0) (b1 := m_split)
      (c2 := m_split) (a2 := m_split) (b2 := s)
      (rhsQ24 := ((s * (gsIterUQ24 s b_prev T_inner).getD m_split 0 : Nat) : Int)) (z := z)
      (by unfold MAX_COEFF_VAL; omega)
      (by unfold MAX_COEFF_VAL; omega)
      (Nat.zero_le _) (by omega) (by omega) (le_refl _) (by simpa [Nat.cast_mul] using hyp.hsplit_U)
    dsimp only [hP, cSplitVal, PolyConstraint.rhsInt]
    rw [hpref m_split (by omega), hpref s (le_refl _)]; simpa using h1
  have hhalf_ok : ∀ (a0 b0 : Nat) (acc0 : List PolyConstraint),
      b0 ≤ s → (∀ c ∈ acc0, hP c) →
      (∀ i, a0 ≤ i → i < b0 - 1 → z i - z (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) →
      (∀ i, a0 ≤ i → i < b0 - 1 → ∀ k, 2 ≤ k → i + k ≤ b0 →
        ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
          ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) →
      ∀ c ∈ (fastRange' a0 (b0 - 1 - a0)).foldl (fun acc i =>
        let Lmax := b0 - i
        let pi := pow64Lit i
        let pi1 := pow64Lit (i + 1)
        let pfi1 := prefSumLit (i + 1)
        let accL := { posPoly := pi, negPoly := pi1, rhsPos := LN_LOVASZ_NAT, rhsNeg := 0 } :: acc
        let ks := (SPARSE_K.filter (fun k => Nat.blt k Lmax)) ++ [Lmax]
        ks.foldl (fun a k =>
          { posPoly := (k - 1) * pi,
            negPoly := prefSumLit (i + k) - pfi1,
            rhsPos  := k * (lnGbHiLit k + EPS_FP_NAT), rhsNeg := 0 } :: a) accL) acc0, hP c := by
    intro a0 b0 acc0 hb0 hinit hlov hce
    have hstep_fold : ∀ (ls : List Nat) (acc : List PolyConstraint),
        (∀ c ∈ acc, hP c) → (∀ i ∈ ls, a0 ≤ i ∧ i < b0 - 1) →
        ∀ c ∈ ls.foldl (fun acc i =>
          let Lmax := b0 - i
          let pi := pow64Lit i
          let pi1 := pow64Lit (i + 1)
          let pfi1 := prefSumLit (i + 1)
          let accL := { posPoly := pi, negPoly := pi1, rhsPos := LN_LOVASZ_NAT, rhsNeg := 0 } :: acc
          let ks := (SPARSE_K.filter (fun k => Nat.blt k Lmax)) ++ [Lmax]
          ks.foldl (fun a k =>
            { posPoly := (k - 1) * pi,
              negPoly := prefSumLit (i + k) - pfi1,
              rhsPos  := k * (lnGbHiLit k + EPS_FP_NAT), rhsNeg := 0 } :: a) accL) acc, hP c := by
      intro ls
      induction ls with
      | nil => intro acc ha _; exact ha
      | cons i is ih =>
        intro acc ha his
        simp only [List.foldl_cons]
        apply ih
        · have ⟨hi1, hi2⟩ := his i (List.mem_cons_self ..)
          have haccL : ∀ c ∈ ({ posPoly := pow64Lit i, negPoly := pow64Lit (i + 1), rhsPos := LN_LOVASZ_NAT, rhsNeg := 0 } :: acc), hP c := by
            intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
            · exact hpair i LN_LOVASZ_NAT (by omega) (by simpa [LN_LOVASZ_Q24] using hlov i hi1 hi2)
            · exact ha c hc'
          apply hfold_cons _ _ _ haccL
          intro k hk
          have hk_bounds : 2 ≤ k ∧ i + k ≤ b0 := by
            rcases List.mem_append.mp hk with h1 | h2
            · rw [List.mem_filter] at h1
              have hk2 : 2 ≤ k := by
                have hmem := h1.1; unfold SPARSE_K at hmem
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
              have hklt : k < b0 - i := Nat.le_of_ble_eq_true h1.2
              omega
            · simp only [List.mem_singleton] at h2; omega
          have h1 := polyConstr_of_ranges (s := s) (c1 := k - 1) (a1 := i) (b1 := i + 1)
            (c2 := 1) (a2 := i + 1) (b2 := i + k)
            (rhsQ24 := ((k * (lnGbHiLit k + EPS_FP_NAT) : Nat) : Int)) (z := z)
            (by unfold MAX_COEFF_VAL; omega)
            (by unfold MAX_COEFF_VAL; omega)
            (by omega) (by omega) (by omega) (by omega)
            (by
              have hrew : (((k * (lnGbHiLit k + EPS_FP_NAT) : Nat) : Int) : ℝ) =
                  ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) := by
                unfold EPS_FP_Q24; rw [lnGbHiLit_eq (by omega)]; push_cast; ring
              rw [hrew]; simpa [ico_succ_self'] using hce i hi1 hi2 k hk_bounds.1 hk_bounds.2)
          dsimp only [hP, PolyConstraint.rhsInt]
          rw [hpow i (by omega), pow_eq_range_diff' i,
            hpref (i + k) (by omega), hpref (i + 1) (by omega)]
          simpa using h1
        · intro j hj; exact his j (List.mem_cons_of_mem i hj)
    apply hstep_fold _ acc0 hinit
    intro i hi; have ⟨h1, h2⟩ := mem_fastRange' hi; omega
  have h1_init : ∀ c ∈ (cSplitVal :: acc1), hP c := by
    intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
    · exact hcsplit
    · exact hacc1 c hc'
  have haH1 := hhalf_ok 0 m_split _ (by omega) h1_init
    (fun i _ hi => hyp.hlovasz_lo i hi)
    (fun i _ hi k hk1 hk2 => hyp.hce_lo i hi k hk1 hk2)
  have haH2 := hhalf_ok m_split s _ (le_refl _) haH1
    (fun i hi1 hi2 => hyp.hlovasz_hi i hi1 hi2)
    (fun i hi1 hi2 k hk1 hk2 => hyp.hce_hi i hi1 hi2 k hk1 hk2)
  unfold PolyConstrsValid mkTop34PolyConstrs
  dsimp only
  intro c hc
  rw [List.mem_reverse] at hc
  rcases List.mem_cons.mp hc with rfl | hc1
  · have h1 := polyConstr_of_ranges (s := s) (c1 := 0) (a1 := 0) (b1 := 0)
      (c2 := 1) (a2 := 0) (b2 := s) (rhsQ24 := 0) (z := z)
      (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
      (le_refl 0) (Nat.zero_le _) (Nat.zero_le _) (le_refl _)
      (by rw [hyp.htop_sum]; norm_num)
    dsimp only [PolyConstraint.rhsInt]; rw [hpref s (le_refl _)]; simpa using h1
  · rcases List.mem_cons.mp hc1 with rfl | hc2
    · have h1 := polyConstr_of_ranges (s := s) (c1 := 1) (a1 := 0) (b1 := s)
        (c2 := 0) (a2 := 0) (b2 := 0) (rhsQ24 := 0) (z := z)
        (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
        (Nat.zero_le _) (le_refl _) (le_refl 0) (Nat.zero_le _)
        (by rw [hyp.htop_sum]; norm_num)
      dsimp only [PolyConstraint.rhsInt]; rw [hpref s (le_refl _)]; simpa using h1
    · rcases List.mem_cons.mp hc2 with rfl | hc3
      · have hbm := hpair (m_split - 1) LN_BDRY34_NAT (by omega) (by
          rw [Nat.sub_add_cancel hm1]; simpa [LN_BDRY34_Q24] using hyp.hbdry34)
        simpa [Nat.sub_add_cancel hm1] using hbm
      · exact haH2 c hc3

theorem mkTop34StepFn_valid {s b_prev m_split T_inner : Nat} {z : Nat → ℝ}
    (hyp : W6Top34BlockHyp s b_prev m_split T_inner z) :
    ∀ i < s - 1, z i - z (i + 1) ≤ (mkTop34StepFn m_split i : ℝ) / (D24 : ℝ) := by
  intro i hi
  have ⟨hm1, _⟩ := hyp.hm_bounds
  unfold mkTop34StepFn
  by_cases him : i = m_split - 1
  · subst him
    have hb : Nat.beq (m_split - 1) (m_split - 1) = true := Nat.beq_refl _
    simp only [hb]
    rw [Nat.sub_add_cancel hm1]
    simpa [LN_BDRY34_Q24] using hyp.hbdry34
  · have hb : Nat.beq i (m_split - 1) = false := by
      cases h : Nat.beq i (m_split - 1)
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h) him
    simp only [hb]
    by_cases hlt_m : i < m_split - 1
    · exact hyp.hlovasz_lo i hlt_m
    · exact hyp.hlovasz_hi i (by omega) hi

/-- Pure-algebra TOP boundary swap bound for `δ = 3/4`:
if `D_fin ≤ (3/4)^K * D_init` and `D_init ≤ (50/37)^E * D_fin`, then `20 * K ≤ 21 * E`! (`28.6×` fewer swaps!) -/
private theorem ratio_50_37_pow20_le_4_3_pow21 : ((50 : ℝ) / 37) ^ 20 ≤ ((4 : ℝ) / 3) ^ 21 := by
  norm_num

theorem dm2hkz_boundary34_swaps_le {D_init D_fin : ℝ} {K E : Nat}
    (hDfin : 0 < D_fin)
    (hdrop : D_fin ≤ ((3 : ℝ) / 4) ^ K * D_init)
    (hgap : D_init ≤ ((50 : ℝ) / 37) ^ E * D_fin) :
    20 * K ≤ 21 * E := by
  have h1 : ((4 : ℝ) / 3) ^ K * D_fin ≤ D_init := by
    have hmul := mul_le_mul_of_nonneg_left hdrop (by positivity : (0 : ℝ) ≤ ((4 : ℝ) / 3) ^ K)
    have hcan : ((4 : ℝ) / 3) ^ K * ((3 : ℝ) / 4) ^ K = 1 := by rw [← mul_pow]; norm_num
    rw [← mul_assoc, hcan, one_mul] at hmul
    exact hmul
  have h2 : ((4 : ℝ) / 3) ^ K ≤ ((50 : ℝ) / 37) ^ E := by nlinarith
  have h20 : ((4 : ℝ) / 3) ^ (20 * K) ≤ ((50 : ℝ) / 37) ^ (20 * E) := by
    rw [mul_comm 20 K, mul_comm 20 E, pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h2 20
  have h21 : ((50 : ℝ) / 37) ^ (20 * E) ≤ ((4 : ℝ) / 3) ^ (21 * E) := by
    rw [pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) ratio_50_37_pow20_le_4_3_pow21 E
  have hpow : ((4 : ℝ) / 3) ^ (20 * K) ≤ ((4 : ℝ) / 3) ^ (21 * E) := h20.trans h21
  by_contra hgt
  have hlt : 21 * E < 20 * K := by omega
  have hstrict : ((4 : ℝ) / 3) ^ (21 * E) < ((4 : ℝ) / 3) ^ (20 * K) :=
    pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 4 / 3) hlt
  linarith

#print axioms ln_two_le_bdry34
#print axioms mkTop34PolyConstrs_valid
#print axioms mkTop34StepFn_valid
#print axioms dm2hkz_boundary34_swaps_le

end HermiteSVP.W6.PolyTop34
