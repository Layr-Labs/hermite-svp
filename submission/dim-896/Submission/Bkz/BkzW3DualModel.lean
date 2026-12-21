import Submission.Bkz.BkzEnumExecution
import Submission.Bkz.DualEnumModel
import Submission.Bkz.BkzSlideDualBridge

/-!
# Unified Wave-3 Enumeration Models (`s ≤ 96` Primal SlideDual & Dual Enumeration)

Provides pure-math `EnumModelCtx` constructors & optimality-to-cleanliness bridges for Wave-3:
1. **`slideDualCert_gsRatio_ge_inv_64sq`**:
   Any verified `SlideDualCert` whose coordinates satisfy `cc.loNeg ≤ 139000000` (checked in < 1 ms
   by `rfl` on all 124 certs in `BkzSlideDualCerts{32a..76b}`) proves
   `∀ j < cert.s, 1 / 64 ^ 2 ≤ gsRatio j` with ZERO edits to `BkzSlideDualBridge`!
2. **`EnumModelCtx.ofPrimalY`, `EnumModelCtx.ofPrimal64`, `EnumModelCtx.ofPrimalSlideDual`**:
   Unified `s ≤ 96` Primal `EnumModelCtx` (covering both direct `s ≤ 64` via LLL `Y = 13500` AND
   `s ≤ 96` SlideDual via `Y = 64`, since `64 * (3/2)^95 < 3 * 2^60`!).
3. **`dualModel`, `mWeight_dual_eq`, `mClearedNorm_dual_eq`, `mGsRatio_dual_eq`, `EnumModelCtx.ofDual`**:
   Unified `s ≤ 96` Dual `EnumModelCtx` connecting `blk03..blk14` directly to
   `DualSvpMath.dualClearedNorm`, `DualClean99`, and `BkzSlideDualBridge.slideDualProfile_of_clean_dualSlide_lattice`!
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace HermiteSVP.Bkz.W3DualModel

open scoped BigOperators
open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv
open HermiteSVP.Lll
open HermiteSVP.Bkz.Layout HermiteSVP.Bkz.Program HermiteSVP.Bkz.Primitives HermiteSVP.Bkz.LiveState
open HermiteSVP.Bkz.EnumWeights HermiteSVP.Bkz.EnumExecution
open HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.Bkz.SlideDualBridge HermiteSVP.Bkz.DualEnumModel
open HermiteSVP.Bkz.DualSvp HermiteSVP.Bkz.DualInsert

/-! ## Section 1: Free `gsRatio ≥ 1 / 64^2` Bound from Any Verified `SlideDualCert` -/

def slideCertLoNegOk (cert : SlideDualCert) : Bool :=
  cert.coords.all (fun cc => Nat.ble cc.loNeg 139000000)

private lemma checkSlideCoordsList_getElem_lo {cert : SlideDualCert} :
    ∀ (base : Nat) (cs : List SlideCoordCert),
      checkSlideCoordsList cert base cs = true →
      ∀ (i : Nat) (hi : i < cs.length),
        checkSlideCoordAt cert (base + i) cs[i] = true
  | _, [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | base, cc :: rest, hchk, 0, _ => by
      simp only [checkSlideCoordsList, Bool.and_eq_true] at hchk
      simpa only [Nat.add_zero, List.getElem_cons_zero] using hchk.1
  | base, cc :: rest, hchk, i + 1, hi => by
      simp only [checkSlideCoordsList, Bool.and_eq_true] at hchk
      have hrec := checkSlideCoordsList_getElem_lo (base + 1) rest hchk.2 i (by simp at hi; omega)
      simpa only [show base + 1 + i = base + (i + 1) by omega, List.getElem_cons_succ] using hrec

private lemma exp_le_64sq_of_le (x : ℝ) (hx : x ≤ (139000000 : ℝ) / 16777216) :
    Real.exp x ≤ 64 ^ 2 := by
  have hx1 : x ≤ 8 + (2851 : ℝ) / 10000 := by linarith
  have h1 : Real.exp 1 ≤ (2718281829 : ℝ) / 1000000000 := by
    linarith [Real.exp_one_lt_d9]
  have hpow8 : Real.exp 8 ≤ ((2718281829 : ℝ) / 1000000000) ^ 8 := by
    rw [show (8 : ℝ) = ((8 : Nat) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le h1 8
  -- `exp(0.2851) = (exp(0.2851 / 4))^4 ≤ (1 / (1 - 0.2851 / 4))^4` via `1 - t ≤ exp(-t)`
  have ht : (0 : ℝ) < 1 - (2851 : ℝ) / 40000 := by norm_num
  have hstep : Real.exp ((2851 : ℝ) / 40000) ≤ 1 / (1 - (2851 : ℝ) / 40000) := by
    have hadd := Real.add_one_le_exp (-((2851 : ℝ) / 40000))
    have hinv : Real.exp ((2851 : ℝ) / 40000) * Real.exp (-((2851 : ℝ) / 40000)) = 1 := by
      rw [← Real.exp_add]; simp
    rw [le_div_iff₀ ht]
    nlinarith [Real.exp_pos ((2851 : ℝ) / 40000)]
  have hpow4 : Real.exp ((2851 : ℝ) / 10000) ≤ (1 / (1 - (2851 : ℝ) / 40000)) ^ 4 := by
    rw [show (2851 : ℝ) / 10000 = ((4 : Nat) : ℝ) * ((2851 : ℝ) / 40000) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hstep 4
  calc Real.exp x
      ≤ Real.exp (8 + (2851 : ℝ) / 10000) := Real.exp_le_exp.mpr hx1
    _ = Real.exp 8 * Real.exp ((2851 : ℝ) / 10000) := Real.exp_add _ _
    _ ≤ ((2718281829 : ℝ) / 1000000000) ^ 8 * (1 / (1 - (2851 : ℝ) / 40000)) ^ 4 :=
        mul_le_mul hpow8 hpow4 (Real.exp_pos _).le (by positivity)
    _ ≤ 64 ^ 2 := by norm_num

/-- **Free `1 / 64^2` GSO-ratio lower bound across EVERY coordinate of ANY verified `SlideDualCert`**:
reuses the already-certified `loNeg` box bounds inside `checkSlideDualCert` with ZERO edits to
`BkzSlideDualBridge.lean` or `BkzSlideDualCerts*`! -/
theorem slideDualCert_gsRatio_ge_inv_64sq (cert : SlideDualCert)
    (hchk : checkSlideDualCert cert = true)
    (hlo : slideCertLoNegOk cert = true)
    {gsRatio : Nat → ℝ} (hpos : ∀ j < cert.s, 0 < gsRatio j)
    (hprof : SlideDualProfile cert.s cert.β₁ cert.slackNat (fun j => Real.log (gsRatio j))) :
    ∀ j < cert.s, (1 : ℝ) / 64 ^ 2 ≤ gsRatio j := by
  unfold checkSlideDualCert at hchk
  simp only [Bool.and_eq_true] at hchk
  have hdBox_pos : 0 < cert.dBox := by
    have := hchk.1.1.1.1.1.1.1.1
    rw [Nat.blt_eq] at this; exact this
  have hlen : cert.coords.length = cert.s - 1 := by
    have := hchk.1.1.1.1.1.2; exact Nat.eq_of_beq_eq_true this
  have hcoords : checkSlideCoordsList cert 1 cert.coords = true := hchk.1.1.1.2
  intro j hj
  by_cases hj0 : j = 0
  · subst hj0
    have hlog0 : Real.log (gsRatio 0) = 0 := hprof.hd0
    have h1 : gsRatio 0 = 1 := by
      have := congrArg Real.exp hlog0
      rwa [Real.exp_log (hpos 0 hj), Real.exp_zero] at this
    rw [h1]; norm_num
  · have hj1 : 1 ≤ j := by omega
    have hi : j - 1 < cert.coords.length := by omega
    let cc := cert.coords[j - 1]
    have hcc_chk : checkSlideCoordAt cert j cc = true := by
      have h := checkSlideCoordsList_getElem_lo 1 cert.coords hcoords (j - 1) hi
      simpa only [show 1 + (j - 1) = j by omega] using h
    unfold checkSlideCoordAt at hcc_chk
    simp only [Bool.and_eq_true] at hcc_chk
    have htele : slideTeleCheckNat cert.s cert.β₁ cert.slackNat cert.dBox (.unitNeg j)
        cc.loT0 cc.loP0 cc.loPb cc.loD (cc.loNeg * cert.dBox) = true := hcc_chk.1.1.1.2
    have hsound := slideTeleCheckNat_sound hprof cert.dBox (.unitNeg j)
        cc.loT0 cc.loP0 cc.loPb cc.loD (cc.loNeg * cert.dBox) htele
    have hsum_eq : (∑ u ∈ Finset.Ico 1 cert.s, weightValR (.unitNeg j) 1 u * Real.log (gsRatio u)) =
        -Real.log (gsRatio j) := by
      rw [Finset.sum_eq_single j]
      · simp [weightValR]
      · intro u _ hne; simp [weightValR, hne]
      · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hj1, hj⟩) hnot
    rw [hsum_eq] at hsound
    have hdBoxR : (0 : ℝ) < (cert.dBox : ℝ) := by exact_mod_cast hdBox_pos
    have hneg_le : -Real.log (gsRatio j) ≤ (cc.loNeg : ℝ) / 16777216 := by
      have hmul : (cert.dBox : ℝ) * (-Real.log (gsRatio j)) ≤
          (cert.dBox : ℝ) * ((cc.loNeg : ℝ) / 16777216) := by
        calc (cert.dBox : ℝ) * (-Real.log (gsRatio j))
            ≤ ((cc.loNeg * cert.dBox : Nat) : ℝ) / 16777216 := hsound
          _ = (cert.dBox : ℝ) * ((cc.loNeg : ℝ) / 16777216) := by push_cast; ring
      exact le_of_mul_le_mul_left hmul hdBoxR
    have hlo_cc : cc.loNeg ≤ 139000000 := by
      unfold slideCertLoNegOk at hlo
      rw [List.all_eq_true] at hlo
      exact Nat.le_of_ble_eq_true (hlo cc (List.getElem_mem hi))
    have hlo_real : -Real.log (gsRatio j) ≤ (139000000 : ℝ) / 16777216 :=
      hneg_le.trans (div_le_div_of_nonneg_right (by exact_mod_cast hlo_cc) (by norm_num))
    have hexp_neg : Real.exp (-Real.log (gsRatio j)) ≤ 64 ^ 2 := exp_le_64sq_of_le _ hlo_real
    rw [Real.exp_neg, Real.exp_log (hpos j hj)] at hexp_neg
    have hgpos := hpos j hj
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 64 ^ 2)]
    have hmul := mul_le_mul_of_nonneg_left hexp_neg hgpos.le
    rw [mul_inv_cancel₀ hgpos.ne'] at hmul
    linarith

/-! ## Section 2: Unified Primal `EnumModelCtx` for `s ≤ 64` (LLL) AND `s ≤ 96` (SlideDual) -/

private theorem primal_coord_bound_of_Y {k : Nat} {sState : Hex.Internal.LLLState k k}
    {pos stop : Nat} (hpos : pos + 2 ≤ stop) (hstop : stop ≤ k)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (hred : Hex.isLLLReduced sState.b (99 / 100) (1 / 2))
    (Y : ℚ) (hY : 0 < Y)
    (hgs : ∀ t : Fin (stop - pos), (1 : ℝ) / (Y : ℝ) ^ 2 ≤ blockGsRatio sState pos stop hstop t.val)
    {r : Nat} {z : Fin (stop - pos) → Int}
    (hsuf : rvSuffixNorm sState pos stop hstop r z ≤ rvClearedNorm sState pos stop hstop (blockUnit0 pos stop)) :
    ∀ u : Fin (stop - pos), r ≤ u.val →
      ((|z u| : Int) : ℚ) ≤ Y * ((3 : ℚ) / 2) ^ (stop - pos - 1 - u.val) := by
  let s := stop - pos
  have hY_posR : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hy_bound : ∀ t : Fin s, r ≤ t.val →
      |((blockNumer sState pos stop hstop z t : ℚ) /
        (blockD1 sState pos stop hstop t : ℚ))| ≤ Y := by
    intro t ht
    have hterm_le : rvWeight sState pos stop hstop t * (blockNumer sState pos stop hstop z t) ^ 2 ≤
        rvSuffixNorm sState pos stop hstop r z := by
      unfold rvSuffixNorm
      exact Finset.single_le_sum
        (fun u _ => mul_nonneg (rvWeight_pos sState hvalid hind pos stop hstop u).le (sq_nonneg _))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)
    have hle_init : rvWeight sState pos stop hstop t * (blockNumer sState pos stop hstop z t) ^ 2 ≤
        rvClearedNorm sState pos stop hstop (blockUnit0 pos stop) :=
      hterm_le.trans hsuf
    have hW_pos : (0 : ℝ) < (rvWeight sState pos stop hstop t : ℝ) := by
      exact_mod_cast rvWeight_pos sState hvalid hind pos stop hstop t
    have hD_pos : (0 : ℝ) < (blockD1 sState pos stop hstop t : ℝ) := by
      exact_mod_cast blockD1_pos sState hvalid hind pos stop hstop t
    have hR0_pos : (0 : ℝ) < (rvClearedNorm sState pos stop hstop (blockUnit0 pos stop) : ℝ) := by
      rw [rvClearedNorm_unit0 sState hvalid hind pos stop (by omega) hstop]
      have hw0 : (0 : ℝ) < (rvWeight sState pos stop hstop ⟨0, by omega⟩ : ℝ) := by
        exact_mod_cast rvWeight_pos sState hvalid hind pos stop hstop ⟨0, by omega⟩
      have hd0 : (0 : ℝ) < (blockD1 sState pos stop hstop ⟨0, by omega⟩ : ℝ) := by
        exact_mod_cast blockD1_pos sState hvalid hind pos stop hstop ⟨0, by omega⟩
      push_cast; positivity
    have hratio := hgs t
    unfold blockGsRatio at hratio
    rw [dite_eq_left t.isLt] at hratio
    have hleR : (rvWeight sState pos stop hstop t : ℝ) * (blockNumer sState pos stop hstop z t : ℝ) ^ 2 ≤
        (rvClearedNorm sState pos stop hstop (blockUnit0 pos stop) : ℝ) := by exact_mod_cast hle_init
    have hsqR : ((blockNumer sState pos stop hstop z t : ℝ) / (blockD1 sState pos stop hstop t : ℝ)) ^ 2 ≤
        (Y : ℝ) ^ 2 := by
      rw [div_pow]
      have h1 : (rvClearedNorm sState pos stop hstop (blockUnit0 pos stop) : ℝ) /
          ((rvWeight sState pos stop hstop t : ℝ) * (blockD1 sState pos stop hstop t : ℝ) ^ 2) ≤ (Y : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_le_div_iff₀ (by positivity) hR0_pos] at hratio
        linarith
      have h2 : (blockNumer sState pos stop hstop z t : ℝ) ^ 2 / (blockD1 sState pos stop hstop t : ℝ) ^ 2 ≤
          (rvClearedNorm sState pos stop hstop (blockUnit0 pos stop) : ℝ) /
            ((rvWeight sState pos stop hstop t : ℝ) * (blockD1 sState pos stop hstop t : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_pos_of_pos hD_pos]
      exact h2.trans h1
    have habsR : |(blockNumer sState pos stop hstop z t : ℝ) / (blockD1 sState pos stop hstop t : ℝ)| ≤ (Y : ℝ) := by
      have hsq' : |(blockNumer sState pos stop hstop z t : ℝ) / (blockD1 sState pos stop hstop t : ℝ)| ^ 2 ≤ (Y : ℝ) ^ 2 := by
        rw [sq_abs]; exact hsqR
      nlinarith [abs_nonneg ((blockNumer sState pos stop hstop z t : ℝ) / (blockD1 sState pos stop hstop t : ℝ))]
    exact_mod_cast habsR
  -- Backward induction on `d = s - 1 - u.val`
  have hind_d : ∀ d (u : Fin s), s - 1 - u.val = d → r ≤ u.val →
      ((|z u| : Int) : ℚ) ≤ Y * ((3 : ℚ) / 2) ^ d := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro u hdu hru
      have hD_posQ : (0 : ℚ) < (blockD1 sState pos stop hstop u : ℚ) := by
        exact_mod_cast blockD1_pos sState hvalid hind pos stop hstop u
      have hnum_eq : (z u : ℚ) =
          (blockNumer sState pos stop hstop z u : ℚ) / (blockD1 sState pos stop hstop u : ℚ) -
            (blockTailSum sState pos stop hstop z u : ℚ) / (blockD1 sState pos stop hstop u : ℚ) := by
        unfold blockNumer; push_cast
        field_simp [hD_posQ.ne']; ring
      have htri : |(z u : ℚ)| ≤
          |(blockNumer sState pos stop hstop z u : ℚ) / (blockD1 sState pos stop hstop u : ℚ)| +
          |(blockTailSum sState pos stop hstop z u : ℚ) / (blockD1 sState pos stop hstop u : ℚ)| := by
        rw [hnum_eq]; exact abs_sub _ _
      have hnu_half : ∀ t : Fin s, u < t →
          |(blockNu sState pos stop hstop t u : ℚ) / (blockD1 sState pos stop hstop u : ℚ)| ≤ (1 : ℚ) / 2 := by
        intro t ht
        unfold blockNu blockD1
        have hvalid_nu := hvalid.ν_eq (pos + t.val) (pos + u.val) (by omega) (by omega) (by omega)
        have hvalid_d := hvalid.d_eq (pos + u.val + 1) (by omega)
        have hsr := hred.1 (pos + t.val) (pos + u.val) (by omega) (by omega)
        dsimp only at hsr
        have hsr_abs : |(Hex.GramSchmidt.Int.coeffs sState.b)[(⟨pos + t.val, by omega⟩ : Fin k)][(⟨pos + u.val, by omega⟩ : Fin k)]| ≤ (1 : ℚ) / 2 := by
          have hsq : |(Hex.GramSchmidt.Int.coeffs sState.b)[(⟨pos + t.val, by omega⟩ : Fin k)][(⟨pos + u.val, by omega⟩ : Fin k)]| ^ 2 ≤ ((1 : ℚ) / 2) ^ 2 := by
            rw [sq_abs, sq, sq]; exact hsr
          nlinarith only [hsq, abs_nonneg ((Hex.GramSchmidt.Int.coeffs sState.b)[(⟨pos + t.val, by omega⟩ : Fin k)][(⟨pos + u.val, by omega⟩ : Fin k)])]
        rw [hvalid_nu, hvalid_d]
        have hsc := Hex.GramSchmidt.Int.scaledCoeffs_eq sState.b (pos + t.val) (pos + u.val) (by omega) (by omega)
        have hdp : ((Hex.GramSchmidt.Int.gramDet sState.b (pos + u.val + 1) (by omega) : Nat) : ℚ) ≠ 0 := by
          have := gramDet_pos_all sState.b hind (pos + u.val + 1) (by omega); exact_mod_cast this.ne'
        have hdiv : ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs sState.b)
              ⟨pos + t.val, by omega⟩ ⟨pos + u.val, by omega⟩ : Int) : ℚ) /
            ((Hex.GramSchmidt.Int.gramDet sState.b (pos + u.val + 1) (by omega) : Nat) : ℚ) =
            (Hex.GramSchmidt.Int.coeffs sState.b)[(⟨pos + t.val, by omega⟩ : Fin k)][(⟨pos + u.val, by omega⟩ : Fin k)] := by
          rw [hsc, mul_div_cancel_left₀ _ hdp]; rfl
        rw [Int.cast_natCast]
        change |((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs sState.b)
              ⟨pos + t.val, by omega⟩ ⟨pos + u.val, by omega⟩ : Int) : ℚ) / _| ≤ _
        rw [hdiv]
        exact hsr_abs
      have htail_le : |(blockTailSum sState pos stop hstop z u : ℚ) / (blockD1 sState pos stop hstop u : ℚ)| ≤
          Y * (((3 : ℚ) / 2) ^ d - 1) := by
        unfold blockTailSum
        rw [Int.cast_sum, Finset.sum_div]
        have h1 := Finset.abs_sum_le_sum_abs (s := Finset.Ioi u)
          (f := fun t => ((blockNu sState pos stop hstop t u * z t : Int) : ℚ) /
            (blockD1 sState pos stop hstop u : ℚ))
        have hterm : ∀ t ∈ Finset.Ioi u,
            |((blockNu sState pos stop hstop t u * z t : Int) : ℚ) /
              (blockD1 sState pos stop hstop u : ℚ)| ≤
              ((1 : ℚ) / 2) * (Y * ((3 : ℚ) / 2) ^ (s - 1 - t.val)) := by
          intro t ht
          have hut : u < t := Finset.mem_Ioi.mp ht
          push_cast; rw [mul_div_right_comm, abs_mul]
          have hzt := ih (s - 1 - t.val) (by omega) t rfl (by omega)
          rw [Int.cast_abs] at hzt
          exact mul_le_mul (hnu_half t hut) hzt (abs_nonneg _) (by norm_num)
        have hsum_le : (∑ t ∈ Finset.Ioi u,
            ((1 : ℚ) / 2) * (Y * ((3 : ℚ) / 2) ^ (s - 1 - t.val))) =
            ((1 : ℚ) / 2) * Y * (∑ k ∈ Finset.range d, ((3 : ℚ) / 2) ^ k) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          have hbij : (∑ t ∈ Finset.Ioi u, ((3 : ℚ) / 2) ^ (s - 1 - t.val)) =
              ∑ k ∈ Finset.range d, ((3 : ℚ) / 2) ^ k := by
            refine Finset.sum_nbij (fun t => s - 1 - t.val) ?_ ?_ ?_ ?_
            · intro t ht; have := Finset.mem_Ioi.mp ht; exact Finset.mem_range.mpr (by omega)
            · intro t₁ _ t₂ _ heq; dsimp only at heq; exact Fin.ext (by omega)
            · intro k hk
              have hkd : k < d := Finset.mem_range.mp hk
              exact ⟨⟨s - 1 - k, by omega⟩, Finset.mem_Ioi.mpr (show u.val < s - 1 - k by omega), by dsimp; omega⟩
            · intro _ _; rfl
          rw [hbij]; ring
        have hgeom_all : ∀ m : Nat, ((1 : ℚ) / 2) * (∑ k ∈ Finset.range m, ((3 : ℚ) / 2) ^ k) = ((3 : ℚ) / 2) ^ m - 1 := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm => rw [Finset.sum_range_succ, mul_add, ihm]; ring
        have hgeom := hgeom_all d
        calc |∑ t ∈ Finset.Ioi u, ((blockNu sState pos stop hstop t u * z t : Int) : ℚ) /
                (blockD1 sState pos stop hstop u : ℚ)|
            ≤ ∑ t ∈ Finset.Ioi u, |((blockNu sState pos stop hstop t u * z t : Int) : ℚ) /
                (blockD1 sState pos stop hstop u : ℚ)| := h1
          _ ≤ ∑ t ∈ Finset.Ioi u, ((1 : ℚ) / 2) * (Y * ((3 : ℚ) / 2) ^ (s - 1 - t.val)) :=
              Finset.sum_le_sum hterm
          _ = ((1 : ℚ) / 2) * Y * (∑ k ∈ Finset.range d, ((3 : ℚ) / 2) ^ k) := hsum_le
          _ = Y * (((1 : ℚ) / 2) * (∑ k ∈ Finset.range d, ((3 : ℚ) / 2) ^ k)) := by ring
          _ = Y * (((3 : ℚ) / 2) ^ d - 1) := by rw [hgeom]
      have hyu := hy_bound u hru
      rw [Int.cast_abs]
      linarith
  intro u hu
  exact hind_d (s - 1 - u.val) u rfl hu

/-- **Master Parameterized Primal `EnumModelCtx` (`s ≤ 96`)**:
given ANY `Y > 0` with `blockGsRatio t ≥ 1 / Y^2` and `Y * (3/2)^(s - 1) < 3 * 2^60`,
builds `EnumModelCtx` on `primalModel` for ANY `s ≤ 96`! -/
theorem EnumModelCtx.ofPrimalY {cfg : BkzConfig} {regions : Option MemoryRegions}
    {L heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg L regions heap k pos stop sState)
    (hs96 : stop - pos ≤ 96)
    (Y : ℚ) (hY : 0 < Y)
    (hgs : ∀ t : Fin (stop - pos), (1 : ℝ) / (Y : ℝ) ^ 2 ≤ blockGsRatio sState pos stop ctx.stopLe t.val)
    (hYcap : Y * ((3 : ℚ) / 2) ^ (stop - pos - 1) < 3 * (2 : ℚ) ^ 60) :
    EnumModelCtx cfg L regions heap pos stop
      (primalModel sState pos stop (by have := ctx.posLt; omega) ctx.stopLe) := by
  have hpos_le : pos ≤ stop := by have := ctx.posLt; omega
  have hcoord : ∀ (r : Nat) (z : Fin (stop - pos) → Int),
      mSuffixNorm (primalModel sState pos stop hpos_le ctx.stopLe) r z ≤
        mClearedNorm (primalModel sState pos stop hpos_le ctx.stopLe) (mUnit0 (stop - pos)) →
      ∀ u : Fin (stop - pos), r ≤ u.val → |z u| < 3 * (2 : Int) ^ 60 := by
    intro r z hsuf u hu
    rw [mSuffixNorm_primal, mUnit0_eq_blockUnit0, mClearedNorm_primal] at hsuf
    have h1 := primal_coord_bound_of_Y ctx.posLt ctx.stopLe ctx.boundary.valid ctx.boundary.independent
      ctx.reduced Y hY hgs hsuf u hu
    have hpow : ((3 : ℚ) / 2) ^ (stop - pos - 1 - u.val) ≤ ((3 : ℚ) / 2) ^ (stop - pos - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hltQ : ((|z u| : Int) : ℚ) < ((3 * (2 : Int) ^ 60 : Int) : ℚ) := by
      have hcap' : Y * ((3 : ℚ) / 2) ^ (stop - pos - 1) < ((3 * (2 : Int) ^ 60 : Int) : ℚ) := by
        simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hYcap
      exact (h1.trans (mul_le_mul_of_nonneg_left hpow hY.le)).trans_lt hcap'
    exact_mod_cast hltQ
  have htail : ∀ (z : Fin (stop - pos) → Int) (u : Fin (stop - pos)),
      mSuffixNorm (primalModel sState pos stop hpos_le ctx.stopLe) (u.val + 1) z ≤
        mClearedNorm (primalModel sState pos stop hpos_le ctx.stopLe) (mUnit0 (stop - pos)) →
      ∀ (m : Nat),
        |mPartialTailSum (primalModel sState pos stop hpos_le ctx.stopLe) z u m| ≤
          3 * (2 : Int) ^ 60 * mD1 (primalModel sState pos stop hpos_le ctx.stopLe) u := by
    intro z u hsuf m
    rw [mSuffixNorm_primal, mUnit0_eq_blockUnit0, mClearedNorm_primal] at hsuf
    have hD_pos : 0 < blockD1 sState pos stop ctx.stopLe u :=
      blockD1_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe u
    have hD_posQ : (0 : ℚ) < (blockD1 sState pos stop ctx.stopLe u : ℚ) := by exact_mod_cast hD_pos
    let S := Finset.univ.filter (fun t : Fin (stop - pos) => u.val < t.val ∧ t.val < m)
    have hS_sub : S ⊆ Finset.Ioi u := fun t ht => Finset.mem_Ioi.mpr (Finset.mem_filter.mp ht).2.1
    have htri := Finset.abs_sum_le_sum_abs (s := S)
      (f := fun t => blockNu sState pos stop ctx.stopLe t u * z t)
    have hnu_half : ∀ t : Fin (stop - pos), u < t →
        ((|blockNu sState pos stop ctx.stopLe t u| : Int) : ℚ) ≤
          ((1 : ℚ) / 2) * (blockD1 sState pos stop ctx.stopLe u : ℚ) := by
      intro t ht
      have hvalid_nu := ctx.boundary.valid.ν_eq (pos + t.val) (pos + u.val)
        (by have := ctx.stopLe; omega) (by have := ctx.stopLe; omega) (by omega)
      have hvalid_d := ctx.boundary.valid.d_eq (pos + u.val + 1) (by have := ctx.stopLe; omega)
      have hsr := ctx.reduced.1 (pos + t.val) (pos + u.val) (by have := ctx.stopLe; omega) (by omega)
      dsimp only at hsr
      have hsr_abs : |(Hex.GramSchmidt.Int.coeffs sState.b)[(⟨pos + t.val, by have := ctx.stopLe; omega⟩ : Fin k)][(⟨pos + u.val, by have := ctx.stopLe; omega⟩ : Fin k)]| ≤ (1 : ℚ) / 2 := by
        have hsq : |(Hex.GramSchmidt.Int.coeffs sState.b)[(⟨pos + t.val, by have := ctx.stopLe; omega⟩ : Fin k)][(⟨pos + u.val, by have := ctx.stopLe; omega⟩ : Fin k)]| ^ 2 ≤ ((1 : ℚ) / 2) ^ 2 := by
          rw [sq_abs, sq, sq]; exact hsr
        nlinarith only [hsq, abs_nonneg ((Hex.GramSchmidt.Int.coeffs sState.b)[(⟨pos + t.val, by have := ctx.stopLe; omega⟩ : Fin k)][(⟨pos + u.val, by have := ctx.stopLe; omega⟩ : Fin k)])]
      unfold blockNu blockD1
      rw [hvalid_nu, hvalid_d]
      have hsc := Hex.GramSchmidt.Int.scaledCoeffs_eq sState.b (pos + t.val) (pos + u.val) (by have := ctx.stopLe; omega) (by omega)
      have hdp : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet sState.b (pos + u.val + 1) (by have := ctx.stopLe; omega) : ℚ) := by
        exact_mod_cast gramDet_pos_all sState.b ctx.boundary.independent (pos + u.val + 1) (by have := ctx.stopLe; omega)
      rw [Int.cast_natCast]
      change ((|Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs sState.b)
        ⟨pos + t.val, by have := ctx.stopLe; omega⟩ ⟨pos + u.val, by have := ctx.stopLe; omega⟩| : Int) : ℚ) ≤ _
      rw [Int.cast_abs, hsc, abs_mul, abs_of_pos hdp]
      change (Hex.GramSchmidt.Int.gramDet sState.b (pos + u.val + 1) (by have := ctx.stopLe; omega) : ℚ) *
        |(Hex.GramSchmidt.Int.coeffs sState.b)[(⟨pos + t.val, by have := ctx.stopLe; omega⟩ : Fin k)][(⟨pos + u.val, by have := ctx.stopLe; omega⟩ : Fin k)]| ≤ _
      nlinarith only [hsr_abs, hdp]
    have hleQ : ((|mPartialTailSum (primalModel sState pos stop hpos_le ctx.stopLe) z u m| : Int) : ℚ) ≤
        ((3 * (2 : Int) ^ 60 * mD1 (primalModel sState pos stop hpos_le ctx.stopLe) u : Int) : ℚ) := by
      change ((|∑ t ∈ S, blockNu sState pos stop ctx.stopLe t u * z t| : Int) : ℚ) ≤ _
      have htriQ : ((|∑ t ∈ S, blockNu sState pos stop ctx.stopLe t u * z t| : Int) : ℚ) ≤
          ∑ t ∈ S, ((|blockNu sState pos stop ctx.stopLe t u| : Int) : ℚ) * ((|z t| : Int) : ℚ) := by
        have h1 : ((|∑ t ∈ S, blockNu sState pos stop ctx.stopLe t u * z t| : Int) : ℚ) ≤
            ((∑ t ∈ S, |blockNu sState pos stop ctx.stopLe t u * z t| : Int) : ℚ) := by exact_mod_cast htri
        rw [Int.cast_sum] at h1
        refine h1.trans (Finset.sum_le_sum fun t _ => ?_)
        rw [abs_mul, Int.cast_mul]
      have hterm : ∀ t ∈ S,
          ((|blockNu sState pos stop ctx.stopLe t u| : Int) : ℚ) * ((|z t| : Int) : ℚ) ≤
            (((1 : ℚ) / 2) * (blockD1 sState pos stop ctx.stopLe u : ℚ)) *
              (Y * ((3 : ℚ) / 2) ^ (stop - pos - 1 - t.val)) := by
        intro t ht
        have hut : u < t := Fin.lt_def.mpr (Finset.mem_filter.mp ht).2.1
        have hzt := primal_coord_bound_of_Y ctx.posLt ctx.stopLe ctx.boundary.valid ctx.boundary.independent
          ctx.reduced Y hY hgs hsuf t (by omega)
        exact mul_le_mul (hnu_half t hut) hzt (by positivity) (by positivity)
      have hsub_sum : (∑ t ∈ S, (((1 : ℚ) / 2) * (blockD1 sState pos stop ctx.stopLe u : ℚ)) *
            (Y * ((3 : ℚ) / 2) ^ (stop - pos - 1 - t.val))) ≤
          ∑ t ∈ Finset.Ioi u, (((1 : ℚ) / 2) * (blockD1 sState pos stop ctx.stopLe u : ℚ)) *
            (Y * ((3 : ℚ) / 2) ^ (stop - pos - 1 - t.val)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => by positivity)
      let d := stop - pos - 1 - u.val
      have hbij : (∑ t ∈ Finset.Ioi u, ((3 : ℚ) / 2) ^ (stop - pos - 1 - t.val)) =
          ∑ j ∈ Finset.range d, ((3 : ℚ) / 2) ^ j := by
        refine Finset.sum_nbij (fun t => stop - pos - 1 - t.val) ?_ ?_ ?_ ?_
        · intro t ht; have := Finset.mem_Ioi.mp ht; exact Finset.mem_range.mpr (by dsimp [d]; omega)
        · intro t₁ _ t₂ _ heq; dsimp only at heq; exact Fin.ext (by omega)
        · intro j hj
          have hjd : j < d := Finset.mem_range.mp hj
          exact ⟨⟨stop - pos - 1 - j, by omega⟩, Finset.mem_Ioi.mpr (show u.val < stop - pos - 1 - j by omega),
            by show stop - pos - 1 - (stop - pos - 1 - j) = j; omega⟩
        · intro _ _; rfl
      have hgeom_all : ∀ m : Nat, ((1 : ℚ) / 2) * (∑ j ∈ Finset.range m, ((3 : ℚ) / 2) ^ j) = ((3 : ℚ) / 2) ^ m - 1 := by
        intro m
        induction m with
        | zero => simp
        | succ m' ihm => rw [Finset.sum_range_succ, mul_add, ihm]; ring
      have hgeom := hgeom_all d
      have hpow_d : ((3 : ℚ) / 2) ^ d ≤ ((3 : ℚ) / 2) ^ (stop - pos - 1) :=
        pow_le_pow_right₀ (by norm_num) (by dsimp [d]; omega)
      have hfull : (∑ t ∈ Finset.Ioi u, (((1 : ℚ) / 2) * (blockD1 sState pos stop ctx.stopLe u : ℚ)) *
            (Y * ((3 : ℚ) / 2) ^ (stop - pos - 1 - t.val))) ≤
          (3 * (2 : ℚ) ^ 60) * (blockD1 sState pos stop ctx.stopLe u : ℚ) := by
        have heq : (∑ t ∈ Finset.Ioi u, (((1 : ℚ) / 2) * (blockD1 sState pos stop ctx.stopLe u : ℚ)) *
              (Y * ((3 : ℚ) / 2) ^ (stop - pos - 1 - t.val))) =
            (blockD1 sState pos stop ctx.stopLe u : ℚ) * Y *
              (((1 : ℚ) / 2) * ∑ j ∈ Finset.range d, ((3 : ℚ) / 2) ^ j) := by
          rw [← hbij, ← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
        rw [heq, hgeom]
        have hY_le : Y * (((3 : ℚ) / 2) ^ d - 1) ≤ 3 * (2 : ℚ) ^ 60 := by
          have : Y * ((3 : ℚ) / 2) ^ d ≤ 3 * (2 : ℚ) ^ 60 :=
            (mul_le_mul_of_nonneg_left hpow_d hY.le).trans hYcap.le
          linarith
        nlinarith only [hY_le, hD_posQ]
      rw [mD1_primal]
      have hgoal' : ((|∑ t ∈ S, blockNu sState pos stop ctx.stopLe t u * z t| : Int) : ℚ) ≤
          (3 * (2 : ℚ) ^ 60) * (blockD1 sState pos stop ctx.stopLe u : ℚ) :=
        (htriQ.trans (Finset.sum_le_sum hterm)).trans (hsub_sum.trans hfull)
      simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hgoal'
    exact_mod_cast hleQ
  refine
    { cfgValid := ctx.cfgValid
      LPos := ctx.LPos
      LLe := ctx.LLe
      posLt := ctx.posLt
      stopLe := le_trans ctx.stopLe ctx.kLe
      sLe := ctx.sLe
      sLe96 := hs96
      dPos := fun j => (ctx.boundary.determinant ⟨pos + j.val, by have := ctx.stopLe; omega⟩).1
      dBoundL := fun j => ctx.detBound ⟨pos + j.val, by have := ctx.stopLe; omega⟩ (by dsimp; omega)
      nuBoundL := fun r u hlt =>
        lt_of_lt_of_le
          (ctx.nu_natAbs_lt_L ⟨pos + r.val, by have := ctx.stopLe; omega⟩
            ⟨pos + u.val, by have := ctx.stopLe; omega⟩ (by dsimp; omega) (by dsimp; omega))
          (Nat.pow_le_pow_right (by decide) (by omega))
      gsRatio_lll := fun u => by
        rw [mGsRatio_primal]; exact blockGsRatio_lll_pow ctx u.val u.isLt
      coordBound := hcoord
      tailBound := fun z u hsuf => by
        have h := htail z u hsuf (stop - pos)
        have heq : mPartialTailSum (primalModel sState pos stop hpos_le ctx.stopLe) z u (stop - pos) =
            mTailSum (primalModel sState pos stop hpos_le ctx.stopLe) z u := by
          unfold mPartialTailSum mTailSum
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi, Fin.lt_def]
          exact ⟨fun h => h.1, fun h => ⟨h, t.isLt⟩⟩
        rwa [heq] at h
      partialTailBound := fun z u r hsuf => by
        have h := htail z u hsuf r
        have hD_lt : (mD1 (primalModel sState pos stop hpos_le ctx.stopLe) u).natAbs < 2 ^ (32 * L) :=
          ctx.detBound ⟨pos + u.val + 1, by have := ctx.stopLe; omega⟩ (by dsimp; omega)
        have hD_pos : 0 < mD1 (primalModel sState pos stop hpos_le ctx.stopLe) u :=
          blockD1_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe u
        have hnat : (mPartialTailSum (primalModel sState pos stop hpos_le ctx.stopLe) z u r).natAbs ≤
            3 * 2 ^ 60 * (mD1 (primalModel sState pos stop hpos_le ctx.stopLe) u).natAbs := by
          have h1 : ((mPartialTailSum (primalModel sState pos stop hpos_le ctx.stopLe) z u r).natAbs : Int) ≤
              (3 * 2 ^ 60 : Int) * ((mD1 (primalModel sState pos stop hpos_le ctx.stopLe) u).natAbs : Int) := by
            rw [← Int.abs_eq_natAbs, Int.natAbs_of_nonneg hD_pos.le]; exact h
          exact_mod_cast h1
        have hlt1 : 3 * 2 ^ 60 * (mD1 (primalModel sState pos stop hpos_le ctx.stopLe) u).natAbs <
            2 ^ 128 * 2 ^ (32 * L) := by
          have h3 : 3 * 2 ^ 60 < 2 ^ 128 := by norm_num
          exact Nat.mul_lt_mul'' h3 hD_lt
        have hpow : 2 ^ 128 * 2 ^ (32 * L) = 2 ^ (32 * (L + 4)) := by
          rw [← Nat.pow_add]; congr 1; ring
        omega
      acc := ctx.acc }

/-- Direct `s ≤ 64` Primal `EnumModelCtx` (needs NO `cfg.beta ≤ 64`, only `stop - pos ≤ 64`!). -/
theorem EnumModelCtx.ofPrimal64 {cfg : BkzConfig} {regions : Option MemoryRegions}
    {L heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg L regions heap k pos stop sState) (hs64 : stop - pos ≤ 64) :
    EnumModelCtx cfg L regions heap pos stop
      (primalModel sState pos stop (by have := ctx.posLt; omega) ctx.stopLe) := by
  apply EnumModelCtx.ofPrimalY ctx (by omega) 13500 (by norm_num)
  · intro t
    have hlll := blockGsRatio_lll_pow ctx t.val t.isLt
    have hpow : ((37 : ℝ) / 50) ^ 63 ≤ ((37 : ℝ) / 50) ^ t.val :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hnum : (1 : ℝ) / (13500 : ℝ) ^ 2 ≤ ((37 : ℝ) / 50) ^ 63 := by norm_num
    exact hnum.trans (hpow.trans hlll)
  · have hpow : ((3 : ℚ) / 2) ^ (stop - pos - 1) ≤ ((3 : ℚ) / 2) ^ 63 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h63 : (13500 : ℚ) * ((3 : ℚ) / 2) ^ 63 < 3 * (2 : ℚ) ^ 60 := by norm_num
    exact (mul_le_mul_of_nonneg_left hpow (by norm_num)).trans_lt h63

/-- SlideDual `s ≤ 96` Primal `EnumModelCtx` via ANY verified `SlideDualCert` with `loNeg ≤ 139000000`! -/
theorem EnumModelCtx.ofPrimalSlideDual {cfg : BkzConfig} {regions : Option MemoryRegions}
    {L heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg L regions heap k pos stop sState) (hs96 : stop - pos ≤ 96)
    (cert : SlideDualCert) (hs_eq : cert.s = stop - pos)
    (hchk : checkSlideDualCert cert = true) (hlo : slideCertLoNegOk cert = true)
    (hprof : SlideDualProfile cert.s cert.β₁ cert.slackNat
      (fun j => Real.log (blockGsRatio sState pos stop ctx.stopLe j))) :
    EnumModelCtx cfg L regions heap pos stop
      (primalModel sState pos stop (by have := ctx.posLt; omega) ctx.stopLe) := by
  have hpos : ∀ j < cert.s, 0 < blockGsRatio sState pos stop ctx.stopLe j := fun j hj =>
    blockGsRatio_pos sState ctx.boundary.valid ctx.boundary.independent pos stop
      (by have := ctx.posLt; omega) ctx.stopLe j (by omega)
  have h64 := slideDualCert_gsRatio_ge_inv_64sq cert hchk hlo hpos hprof
  apply EnumModelCtx.ofPrimalY ctx hs96 64 (by norm_num)
  · intro t
    have h := h64 t.val (by omega)
    simpa only [Rat.cast_ofNat] using h
  · have hpow : ((3 : ℚ) / 2) ^ (stop - pos - 1) ≤ ((3 : ℚ) / 2) ^ 95 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h95 : (64 : ℚ) * ((3 : ℚ) / 2) ^ 95 < 3 * (2 : ℚ) ^ 60 := by norm_num
    exact (mul_le_mul_of_nonneg_left hpow (by norm_num)).trans_lt h95

/-! ## Section 3: Exact Dual `EnumModel` (`dualModel`) & `EnumModelCtx.ofDual` (`s ≤ 96`) -/

/-- Reversed-dual `EnumModel` realized in `det[pos..stop]` and `nu[pos+r, pos+u]` right after
`blk36_dualBackSub` + `LEAF_DUAL_TOGGLE`. -/
def dualModel {k : Nat} (sState : Hex.Internal.LLLState k k)
    (pos stop : Nat) (hpos : pos ≤ stop) (hstop : stop ≤ k) : EnumModel (stop - pos) where
  d j := (sState.d.get ⟨stop - j.val, by omega⟩ : Int)
  nu r u := if h : u.val < r.val then
      dualNuInt sState.b ⟨stop - 1 - u.val, by omega⟩ (r.val - u.val) (by dsimp; omega)
    else 0

theorem mWeight_dual_eq {k : Nat} (sState : Hex.Internal.LLLState k k) (hvalid : sState.Valid)
    (pos stop : Nat) (hpos : pos + 2 ≤ stop) (hstop : stop ≤ k) (u : Fin (stop - pos)) :
    mWeight (dualModel sState pos stop (by omega) hstop) u =
      dualWeight sState.b pos stop hstop u := by
  let s := stop - pos
  unfold mWeight mPrefixProd mSuffixProd mSuffixAcc dualModel dualWeight
  have hd_eq : ∀ j (hj : j ≤ k), (sState.d.get ⟨j, by omega⟩ : Int) =
      (Hex.GramSchmidt.Int.gramDet sState.b j hj : Int) := fun j hj => by
    exact_mod_cast hvalid.d_eq j (by omega)
  -- Rewrite prefix product to `Icc (stop - u + 1) stop`
  have hpref : (∏ v ∈ Finset.range u.val,
      if h : v ≤ s then (sState.d.get ⟨stop - v, by omega⟩ : Int) else 1) =
      ∏ j ∈ Finset.Icc (stop - u.val + 1) stop,
        (if hj : j ≤ k then (Hex.GramSchmidt.Int.gramDet sState.b j hj : Int) else 1) := by
    refine Finset.prod_nbij (fun v => stop - v) ?_ ?_ ?_ ?_
    · intro v hv; have hvu := Finset.mem_range.mp hv; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      have h1 := Finset.mem_range.mp hv₁; have h2 := Finset.mem_range.mp hv₂; dsimp only at heq; omega
    · intro j hj
      have ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
      exact ⟨stop - j, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
    · intro v hv
      have hvu := Finset.mem_range.mp hv
      rw [dite_eq_left (by dsimp [s]; omega), dite_eq_left (by omega)]
      exact hd_eq (stop - v) (by omega)
  -- Rewrite suffix product to `Icc pos (stop - u - 2)` (empty if `u = s - 1`)
  have hsuff : (∏ j ∈ Finset.range (s - 1 - u.val),
      if h : j ≤ s then (sState.d.get ⟨stop - (s - j), by omega⟩ : Int) else 1) =
      ∏ j ∈ Finset.Ico pos (stop - 1 - u.val),
        (if hj : j ≤ k then (Hex.GramSchmidt.Int.gramDet sState.b j hj : Int) else 1) := by
    refine Finset.prod_nbij (fun j => pos + j) ?_ ?_ ?_ ?_
    · intro j hj; have hju := Finset.mem_range.mp hj; exact Finset.mem_Ico.mpr ⟨by omega, by dsimp [s] at hju; omega⟩
    · intro j₁ _ j₂ _ heq; dsimp only at heq; omega
    · intro j hj
      have ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
      exact ⟨j - pos, Finset.mem_range.mpr (by dsimp [s]; omega), by dsimp only; omega⟩
    · intro j hj
      have hju := Finset.mem_range.mp hj
      rw [dite_eq_left (by dsimp [s] at hju ⊢; omega), dite_eq_left (by dsimp [s] at hju; omega)]
      have hidx : stop - (s - j) = pos + j := by dsimp [s] at hju ⊢; omega
      have hget : sState.d.get ⟨stop - (s - j), by omega⟩ = sState.d.get ⟨pos + j, by omega⟩ := by
        congr 1; exact Fin.ext hidx
      rw [hget]
      exact hd_eq (pos + j) (by dsimp [s] at hju; omega)
  rw [hpref, hsuff]
  have hdisj : Disjoint (Finset.Ico pos (stop - 1 - u.val)) (Finset.Icc (stop - u.val + 1) stop) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_Ico.mp hx1).2
    have h2 := (Finset.mem_Icc.mp hx2).1
    omega
  have hunion : Finset.Ico pos (stop - 1 - u.val) ∪ Finset.Icc (stop - u.val + 1) stop =
      (Finset.Icc pos stop).filter (fun j => j ≠ stop - 1 - u.val ∧ j ≠ stop - u.val) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc, Finset.mem_filter]
    omega
  rw [mul_comm, ← Finset.prod_union hdisj, hunion]

theorem mNumer_dual_eq {k : Nat} (sState : Hex.Internal.LLLState k k) (hvalid : sState.Valid)
    (pos stop : Nat) (hpos : pos + 2 ≤ stop) (hstop : stop ≤ k)
    (z : Fin (stop - pos) → Int) (u : Fin (stop - pos)) :
    mNumer (dualModel sState pos stop (by omega) hstop) z u =
      ∑ t ∈ Finset.Ici u,
        dualNuInt sState.b ⟨stop - 1 - u.val, by omega⟩ (t.val - u.val) (by dsimp; omega) * z t := by
  unfold mNumer mD1 mTailSum dualModel
  have hsplit : Finset.Ici u = insert u (Finset.Ioi u) := by
    ext t; simp only [Finset.mem_Ici, Finset.mem_insert, Finset.mem_Ioi, le_iff_eq_or_lt, eq_comm]
  rw [hsplit, Finset.sum_insert (by simp)]
  have hdiag : (sState.d.get ⟨stop - (u.val + 1), by omega⟩ : Int) * z u =
      dualNuInt sState.b ⟨stop - 1 - u.val, by omega⟩ (u.val - u.val) (by dsimp; omega) * z u := by
    have h0 : dualNuInt sState.b ⟨stop - 1 - u.val, by omega⟩ (u.val - u.val) (by dsimp; omega) =
        (Hex.GramSchmidt.Int.gramDet sState.b (stop - 1 - u.val) (by omega) : Int) := by
      have hsub : u.val - u.val = 0 := Nat.sub_self u.val
      generalize_proofs hp1 hp2 hp3
      revert hp2; rw [hsub]; intro hp2; simp [dualNuInt]
    rw [h0]
    have hd := hvalid.d_eq (stop - (u.val + 1)) (by omega)
    have hidx : stop - (u.val + 1) = stop - 1 - u.val := by omega
    have hdg : Hex.GramSchmidt.Int.gramDet sState.b (stop - (u.val + 1)) (by omega) =
        Hex.GramSchmidt.Int.gramDet sState.b (stop - 1 - u.val) (by omega) :=
      Hex.GramSchmidt.Int.gramDet_subst_val sState.b _ _ _ _ hidx
    rw [hd, hdg]
  rw [hdiag]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have hut : u.val < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht)
  dsimp only
  rw [dite_eq_left hut]

theorem mClearedNorm_dual_eq {k : Nat} (sState : Hex.Internal.LLLState k k) (hvalid : sState.Valid)
    (pos stop : Nat) (hpos : pos + 2 ≤ stop) (hstop : stop ≤ k) (z : Fin (stop - pos) → Int) :
    mClearedNorm (dualModel sState pos stop (by omega) hstop) z =
      dualClearedNorm sState.b pos stop hstop z := by
  unfold mClearedNorm dualClearedNorm
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mWeight_dual_eq sState hvalid pos stop hpos hstop u,
      mNumer_dual_eq sState hvalid pos stop hpos hstop z u]

theorem mUnit0_eq_dualUnit0 (s : Nat) : mUnit0 s = dualUnit0 s := rfl

theorem mGsRatio_dual_eq {k : Nat} (sState : Hex.Internal.LLLState k k)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (pos stop : Nat) (hpos : pos + 2 ≤ stop) (hstop : stop ≤ k)
    (u : Nat) (hu : u < stop - pos) :
    mGsRatio (dualModel sState pos stop (by omega) hstop) u =
      gsoNormR sState.b (stop - 1) / gsoNormR sState.b (stop - 1 - u) := by
  unfold mGsRatio
  simp only [hu, ↓reduceDIte]
  rw [mClearedNorm_dual_eq sState hvalid pos stop hpos hstop, mUnit0_eq_dualUnit0]
  have hinit_q : (dualClearedNorm sState.b pos stop hstop (dualUnit0 (stop - pos)) : ℚ) =
      (∏ j ∈ Finset.Icc pos stop,
        if hj : j ≤ k then (Hex.GramSchmidt.Int.gramDet sState.b j hj : ℚ) else 1) *
        ((Hex.GramSchmidt.Int.gramDet sState.b (stop - 1) (by omega) : ℚ) /
          (Hex.GramSchmidt.Int.gramDet sState.b stop hstop : ℚ)) := by
    rw [dualClearedNorm_eq_prod_mul_dualNormSq sState.b hind pos stop hstop,
        dualNormSq_unit0 sState.b pos stop (by omega) hstop]
  -- Compute numerator `(mWeight u) * (mD1 u)^2` via `dualClearedNorm` on `e_u` or directly via `P`!
  let P : ℚ := ∏ j ∈ Finset.Icc pos stop,
    if hj : j ≤ k then (Hex.GramSchmidt.Int.gramDet sState.b j hj : ℚ) else 1
  have hP_pos : (0 : ℚ) < P := by
    refine Finset.prod_pos fun j hj => ?_
    have hj_le : j ≤ k := (Finset.mem_Icc.mp hj).2.trans hstop
    rw [dite_eq_left hj_le]
    exact_mod_cast gramDet_pos_all sState.b hind j hj_le
  let j0 := stop - 1 - u
  let j1 := stop - u
  have hj0_pos : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet sState.b j0 (by omega) : ℚ) := by
    exact_mod_cast gramDet_pos_all sState.b hind j0 (by omega)
  have hj1_pos : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet sState.b j1 (by omega) : ℚ) := by
    exact_mod_cast gramDet_pos_all sState.b hind j1 (by omega)
  have hW_q : (mWeight (dualModel sState pos stop (by omega) hstop) ⟨u, hu⟩ : ℚ) *
      ((Hex.GramSchmidt.Int.gramDet sState.b j0 (by omega) : ℚ) *
       (Hex.GramSchmidt.Int.gramDet sState.b j1 (by omega) : ℚ)) = P := by
    rw [mWeight_dual_eq sState hvalid pos stop hpos hstop ⟨u, hu⟩]
    unfold dualWeight
    rw [Int.cast_prod]
    let S := Finset.Icc pos stop
    have hsplit : S = insert j0 (insert j1 (S.filter (fun j => j ≠ j0 ∧ j ≠ j1))) := by
      ext x; simp only [S, j0, j1, Finset.mem_Icc, Finset.mem_insert, Finset.mem_filter]; omega
    have hj0_not : j0 ∉ insert j1 (S.filter (fun j => j ≠ j0 ∧ j ≠ j1)) := by
      simp [j0, j1]; omega
    have hj1_not : j1 ∉ S.filter (fun j => j ≠ j0 ∧ j ≠ j1) := by simp [j1]
    have hP_eq : P = (Hex.GramSchmidt.Int.gramDet sState.b j0 (by omega) : ℚ) *
        ((Hex.GramSchmidt.Int.gramDet sState.b j1 (by omega) : ℚ) *
          ∏ j ∈ S.filter (fun j => j ≠ j0 ∧ j ≠ j1),
            if hj : j ≤ k then (Hex.GramSchmidt.Int.gramDet sState.b j hj : ℚ) else 1) := by
      have hprod : (∏ x ∈ S, if hj : x ≤ k then (Hex.GramSchmidt.Int.gramDet sState.b x hj : ℚ) else 1) =
          ∏ x ∈ insert j0 (insert j1 (S.filter (fun j => j ≠ j0 ∧ j ≠ j1))),
            if hj : x ≤ k then (Hex.GramSchmidt.Int.gramDet sState.b x hj : ℚ) else 1 :=
        Finset.prod_congr hsplit (fun _ _ => rfl)
      dsimp only [P]
      rw [show Finset.Icc pos stop = S from rfl, hprod, Finset.prod_insert hj0_not, Finset.prod_insert hj1_not,
          dite_eq_left (by dsimp [j0]; omega), dite_eq_left (by dsimp [j1]; omega)]
    have hprod_eq : (∏ j ∈ S.filter (fun j => j ≠ j0 ∧ j ≠ j1),
          ((if hj : j ≤ k then (Hex.GramSchmidt.Int.gramDet sState.b j hj : Int) else 1 : Int) : ℚ)) =
        ∏ j ∈ S.filter (fun j => j ≠ j0 ∧ j ≠ j1),
          if hj : j ≤ k then (Hex.GramSchmidt.Int.gramDet sState.b j hj : ℚ) else 1 := by
      refine Finset.prod_congr rfl fun j _ => ?_; split_ifs <;> simp
    rw [hprod_eq, hP_eq]; ring
  have hD1_q : (mD1 (dualModel sState pos stop (by omega) hstop) ⟨u, hu⟩ : ℚ) =
      (Hex.GramSchmidt.Int.gramDet sState.b j0 (by omega) : ℚ) := by
    dsimp only [mD1, dualModel]
    have hd := hvalid.d_eq (stop - (u + 1)) (by omega)
    have hdg := Hex.GramSchmidt.Int.gramDet_subst_val sState.b (stop - (u + 1)) j0
      (by omega) (by dsimp [j0]; omega) (by dsimp [j0]; omega)
    rw [hd, hdg]; rfl
  have hnum_q : (mWeight (dualModel sState pos stop (by omega) hstop) ⟨u, hu⟩ : ℚ) *
      (mD1 (dualModel sState pos stop (by omega) hstop) ⟨u, hu⟩ : ℚ) ^ 2 =
      P * ((Hex.GramSchmidt.Int.gramDet sState.b j0 (by omega) : ℚ) /
           (Hex.GramSchmidt.Int.gramDet sState.b j1 (by omega) : ℚ)) := by
    rw [hD1_q]
    calc (mWeight (dualModel sState pos stop (by omega) hstop) ⟨u, hu⟩ : ℚ) *
            (Hex.GramSchmidt.Int.gramDet sState.b j0 (by omega) : ℚ) ^ 2
        = ((mWeight (dualModel sState pos stop (by omega) hstop) ⟨u, hu⟩ : ℚ) *
            ((Hex.GramSchmidt.Int.gramDet sState.b j0 (by omega) : ℚ) *
             (Hex.GramSchmidt.Int.gramDet sState.b j1 (by omega) : ℚ))) *
            ((Hex.GramSchmidt.Int.gramDet sState.b j0 (by omega) : ℚ) /
             (Hex.GramSchmidt.Int.gramDet sState.b j1 (by omega) : ℚ)) := by
          field_simp [hj1_pos.ne']
      _ = P * ((Hex.GramSchmidt.Int.gramDet sState.b j0 (by omega) : ℚ) /
               (Hex.GramSchmidt.Int.gramDet sState.b j1 (by omega) : ℚ)) := by rw [hW_q]
  have hgs_last := gso_normSq_eq_div_gramDet sState.b hind ⟨stop - 1, by omega⟩
  have hgs_u := gso_normSq_eq_div_gramDet sState.b hind ⟨j0, by dsimp [j0]; omega⟩
  have hdg_last : Hex.GramSchmidt.Int.gramDet sState.b (stop - 1 + 1) (by omega) =
      Hex.GramSchmidt.Int.gramDet sState.b stop hstop :=
    Hex.GramSchmidt.Int.gramDet_subst_val sState.b _ _ _ _ (by omega)
  have hdg_u : Hex.GramSchmidt.Int.gramDet sState.b (j0 + 1) (by dsimp [j0]; omega) =
      Hex.GramSchmidt.Int.gramDet sState.b j1 (by dsimp [j1]; omega) :=
    Hex.GramSchmidt.Int.gramDet_subst_val sState.b _ _ _ _ (by dsimp [j0, j1]; omega)
  rw [hdg_last] at hgs_last
  rw [hdg_u] at hgs_u
  have hq_rat : ((mWeight (dualModel sState pos stop (by omega) hstop) ⟨u, hu⟩ : ℚ) *
      (mD1 (dualModel sState pos stop (by omega) hstop) ⟨u, hu⟩ : ℚ) ^ 2) /
      (dualClearedNorm sState.b pos stop hstop (dualUnit0 (stop - pos)) : ℚ) =
      ((Hex.GramSchmidt.Int.basis sState.b).row ⟨stop - 1, by omega⟩).normSq /
        ((Hex.GramSchmidt.Int.basis sState.b).row ⟨j0, by dsimp [j0]; omega⟩).normSq := by
    rw [hnum_q, hinit_q, hgs_last, hgs_u]
    have hdl : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet sState.b (stop - 1) (by omega) : ℚ) := by
      exact_mod_cast gramDet_pos_all sState.b hind (stop - 1) (by omega)
    have hds : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet sState.b stop hstop : ℚ) := by
      exact_mod_cast gramDet_pos_all sState.b hind stop hstop
    change (P * _) / (P * _) = _
    field_simp [hP_pos.ne', hdl.ne', hds.ne', hj0_pos.ne', hj1_pos.ne']
  have hr : ((mWeight (dualModel sState pos stop (by omega) hstop) ⟨u, hu⟩ : ℝ) *
      (mD1 (dualModel sState pos stop (by omega) hstop) ⟨u, hu⟩ : ℝ) ^ 2) /
      (dualClearedNorm sState.b pos stop hstop (dualUnit0 (stop - pos)) : ℝ) =
      ((((Hex.GramSchmidt.Int.basis sState.b).row ⟨stop - 1, by omega⟩).normSq : ℝ)) /
        ((((Hex.GramSchmidt.Int.basis sState.b).row ⟨j0, by dsimp [j0]; omega⟩).normSq : ℝ)) := by
    exact_mod_cast hq_rat
  rw [hr]
  unfold gsoNormR
  rw [dite_eq_left (by omega), dite_eq_left (by omega)]

/-- **Unified `s ≤ 96` Dual `EnumModelCtx`**: connects `DualEnumModel` directly into `blk03..blk14`! -/
theorem EnumModelCtx.ofDual {cfg : BkzConfig} {regions : Option MemoryRegions}
    {L heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg L regions heap k pos stop sState) (hs96 : stop - pos ≤ 96) :
    EnumModelCtx cfg L regions heap pos stop
      (dualModel sState pos stop (by have := ctx.posLt; omega) ctx.stopLe) := by
  have hpos_le : pos ≤ stop := by have := ctx.posLt; omega
  have hstop_pos : 0 < stop := by have := ctx.posLt; omega
  have hsize : ∀ i j : Fin k, j.val < i.val → |gsoCoeffMat sState.b i j| ≤ (1 : ℚ) / 2 := by
    intro i j hlt
    have hsr := ctx.reduced.1 i.val j.val i.isLt hlt
    dsimp only at hsr
    have hsq : |gsoCoeffMat sState.b i j| ^ 2 ≤ ((1 : ℚ) / 2) ^ 2 := by
      rw [sq_abs, sq, sq]; exact hsr
    nlinarith only [hsq, abs_nonneg (gsoCoeffMat sState.b i j)]
  have hlll_q : ∀ j, (hj : j + 1 < k) →
      ((37 : ℚ) / 50) * ((Hex.GramSchmidt.Int.basis sState.b).row ⟨j, by omega⟩).normSq ≤
        ((Hex.GramSchmidt.Int.basis sState.b).row ⟨j + 1, hj⟩).normSq := by
    intro j hj
    have hlov := ctx.reduced.2 j hj
    have hsr := ctx.reduced.1 (j + 1) j hj (by omega)
    dsimp only [Hex.Internal.LLLCore.basisNormSq] at hlov hsr
    have hprev : ((Hex.GramSchmidt.Int.basis sState.b).row ⟨j, by omega⟩).normSq > 0 :=
      gso_normSq_pos sState.b ctx.boundary.independent ⟨j, by omega⟩
    nlinarith only [hlov, hsr, hprev]
  have hgs_lll : ∀ u : Fin (stop - pos),
      ((37 : ℝ) / 50) ^ u.val ≤ mGsRatio (dualModel sState pos stop hpos_le ctx.stopLe) u.val := by
    intro u
    rw [mGsRatio_dual_eq sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.posLt ctx.stopLe u.val u.isLt]
    have hstep : ∀ m, m < stop - pos →
        ((37 : ℚ) / 50) ^ m * ((Hex.GramSchmidt.Int.basis sState.b).row ⟨stop - 1 - m, by have := ctx.stopLe; omega⟩).normSq ≤
          ((Hex.GramSchmidt.Int.basis sState.b).row ⟨stop - 1, by have := ctx.stopLe; omega⟩).normSq := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have h1 := ih (by omega)
        have h2 := hlll_q (stop - 1 - (m + 1)) (by have := ctx.stopLe; omega)
        have hidx : stop - 1 - (m + 1) + 1 = stop - 1 - m := by omega
        have hrow : ((Hex.GramSchmidt.Int.basis sState.b).row ⟨stop - 1 - (m + 1) + 1, by have := ctx.stopLe; omega⟩).normSq =
            ((Hex.GramSchmidt.Int.basis sState.b).row ⟨stop - 1 - m, by have := ctx.stopLe; omega⟩).normSq := by
          congr 2; exact Fin.ext hidx
        rw [hrow] at h2
        rw [pow_succ, mul_assoc]
        exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1
    have hm := hstep u.val u.isLt
    have hpos_u : (0 : ℝ) < gsoNormR sState.b (stop - 1 - u.val) := by
      unfold gsoNormR; rw [dite_eq_left (by have := ctx.stopLe; omega)]
      exact_mod_cast gso_normSq_pos sState.b ctx.boundary.independent ⟨stop - 1 - u.val, by have := ctx.stopLe; omega⟩
    rw [le_div_iff₀ hpos_u]
    unfold gsoNormR
    rw [dite_eq_left (by have := ctx.stopLe; omega), dite_eq_left (by have := ctx.stopLe; omega)]
    have hmR : (((((37 : ℚ) / 50) ^ u.val * ((Hex.GramSchmidt.Int.basis sState.b).row ⟨stop - 1 - u.val, by have := ctx.stopLe; omega⟩).normSq : ℚ) : ℝ)) ≤
        (((Hex.GramSchmidt.Int.basis sState.b).row ⟨stop - 1, by have := ctx.stopLe; omega⟩).normSq : ℝ) := by
      exact_mod_cast hm
    simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using hmR
  have hy_of_suf : ∀ (r : Nat) (z : Fin (stop - pos) → Int),
      mSuffixNorm (dualModel sState pos stop hpos_le ctx.stopLe) r z ≤
        mClearedNorm (dualModel sState pos stop hpos_le ctx.stopLe) (mUnit0 (stop - pos)) →
      ∀ t : Fin (stop - pos), r ≤ t.val →
        (dualYCoord sState.b pos stop ctx.stopLe z t) ^ 2 ≤ ((50 : ℚ) / 37) ^ t.val := by
    intro r z hsuf t ht
    have hterm_le : mWeight (dualModel sState pos stop hpos_le ctx.stopLe) t *
        (mNumer (dualModel sState pos stop hpos_le ctx.stopLe) z t) ^ 2 ≤
        mClearedNorm (dualModel sState pos stop hpos_le ctx.stopLe) (mUnit0 (stop - pos)) := by
      have h1 : mWeight (dualModel sState pos stop hpos_le ctx.stopLe) t *
          (mNumer (dualModel sState pos stop hpos_le ctx.stopLe) z t) ^ 2 ≤
          mSuffixNorm (dualModel sState pos stop hpos_le ctx.stopLe) r z := by
        unfold mSuffixNorm
        exact Finset.single_le_sum
          (fun u _ => mul_nonneg (mWeight_pos _ (fun j => (ctx.boundary.determinant ⟨stop - j.val, by have := ctx.stopLe; omega⟩).1) u).le (sq_nonneg _))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)
      exact h1.trans hsuf
    have hD_pos : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet sState.b (stop - 1 - t.val) (by have := ctx.stopLe; omega) : ℚ) := by
      exact_mod_cast gramDet_pos_all sState.b ctx.boundary.independent (stop - 1 - t.val) (by have := ctx.stopLe; omega)
    have hnum_y : (mNumer (dualModel sState pos stop hpos_le ctx.stopLe) z t : ℚ) =
        (Hex.GramSchmidt.Int.gramDet sState.b (stop - 1 - t.val) (by have := ctx.stopLe; omega) : ℚ) *
          dualYCoord sState.b pos stop ctx.stopLe z t := by
      rw [mNumer_dual_eq sState ctx.boundary.valid pos stop ctx.posLt ctx.stopLe z t]
      unfold dualYCoord
      rw [Int.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Int.cast_mul, dualNuInt_eq_gramDet_mul_gsoInv sState.b ctx.boundary.independent
        ⟨stop - 1 - t.val, by have := ctx.stopLe; omega⟩ (j.val - t.val) (by dsimp; omega)]
      have hsub : stop - 1 - t.val - (j.val - t.val) = stop - 1 - j.val := by
        have := Fin.le_def.mp (Finset.mem_Ici.mp hj); omega
      have hgso : gsoInv sState.b ⟨stop - 1 - t.val, by have := ctx.stopLe; omega⟩
          ⟨stop - 1 - t.val - (j.val - t.val), by have := ctx.stopLe; have := Fin.le_def.mp (Finset.mem_Ici.mp hj); omega⟩ =
          gsoInv sState.b ⟨stop - 1 - t.val, by have := ctx.stopLe; omega⟩
          ⟨stop - 1 - j.val, by have := ctx.stopLe; omega⟩ := by
        congr 1; exact Fin.ext hsub
      rw [hgso]; ring
    have hD1_eq : (mD1 (dualModel sState pos stop hpos_le ctx.stopLe) t : ℚ) =
        (Hex.GramSchmidt.Int.gramDet sState.b (stop - 1 - t.val) (by have := ctx.stopLe; omega) : ℚ) := by
      dsimp only [mD1, dualModel]
      have hd := ctx.boundary.valid.d_eq (stop - (t.val + 1)) (by have := ctx.stopLe; omega)
      have hdg := Hex.GramSchmidt.Int.gramDet_subst_val sState.b (stop - (t.val + 1)) (stop - 1 - t.val)
        (by have := ctx.stopLe; omega) (by have := ctx.stopLe; omega) (by omega)
      rw [hd, hdg]; rfl
    have hleR : ((dualYCoord sState.b pos stop ctx.stopLe z t : ℝ) ^ 2) *
        mGsRatio (dualModel sState pos stop hpos_le ctx.stopLe) t.val ≤ 1 := by
      unfold mGsRatio; rw [dite_eq_left t.isLt]
      have hR0_pos : (0 : ℝ) < (mClearedNorm (dualModel sState pos stop hpos_le ctx.stopLe) (mUnit0 (stop - pos)) : ℝ) := by
        exact_mod_cast mClearedNorm_pos_of_ne_zero _
          (fun j => (ctx.boundary.determinant ⟨stop - j.val, by have := ctx.stopLe; omega⟩).1)
          (mUnit0_ne_zero (by have := ctx.posLt; omega))
      rw [mul_div_assoc', div_le_one hR0_pos]
      have hnum_yR : (mNumer (dualModel sState pos stop hpos_le ctx.stopLe) z t : ℝ) =
          (mD1 (dualModel sState pos stop hpos_le ctx.stopLe) t : ℝ) *
            (dualYCoord sState.b pos stop ctx.stopLe z t : ℝ) := by
        have hq : (mNumer (dualModel sState pos stop hpos_le ctx.stopLe) z t : ℚ) =
            (mD1 (dualModel sState pos stop hpos_le ctx.stopLe) t : ℚ) *
              dualYCoord sState.b pos stop ctx.stopLe z t := by rw [hnum_y, hD1_eq]
        exact_mod_cast hq
      have htermR : (mWeight (dualModel sState pos stop hpos_le ctx.stopLe) t : ℝ) *
          (mNumer (dualModel sState pos stop hpos_le ctx.stopLe) z t : ℝ) ^ 2 ≤
          (mClearedNorm (dualModel sState pos stop hpos_le ctx.stopLe) (mUnit0 (stop - pos)) : ℝ) := by
        exact_mod_cast hterm_le
      rw [hnum_yR] at htermR
      linarith
    have hlll_t := hgs_lll t
    have hrat_pos : (0 : ℝ) < ((37 : ℝ) / 50) ^ t.val := by positivity
    have hsqR : (((dualYCoord sState.b pos stop ctx.stopLe z t) ^ 2 : ℚ) : ℝ) ≤
        ((((50 : ℚ) / 37) ^ t.val : ℚ) : ℝ) := by
      push_cast
      have h1 : (dualYCoord sState.b pos stop ctx.stopLe z t : ℝ) ^ 2 * ((37 : ℝ) / 50) ^ t.val ≤ 1 :=
        (mul_le_mul_of_nonneg_left hlll_t (sq_nonneg _)).trans hleR
      rw [show ((50 : ℝ) / 37) ^ t.val = 1 / ((37 : ℝ) / 50) ^ t.val by rw [one_div, ← inv_pow]; norm_num]
      rw [le_div_iff₀ hrat_pos]; linarith
    exact_mod_cast hsqR
  refine
    { cfgValid := ctx.cfgValid
      LPos := ctx.LPos
      LLe := ctx.LLe
      posLt := ctx.posLt
      stopLe := le_trans ctx.stopLe ctx.kLe
      sLe := ctx.sLe
      sLe96 := hs96
      dPos := fun j => (ctx.boundary.determinant ⟨stop - j.val, by have := ctx.stopLe; omega⟩).1
      dBoundL := fun j => ctx.detBound ⟨stop - j.val, by have := ctx.stopLe; omega⟩ (by dsimp; omega)
      nuBoundL := fun r u hlt => by
        dsimp only [dualModel]; rw [dite_eq_left hlt]
        have h56 := dualNuInt_natAbs_lt_pow56 sState.b ctx.boundary.independent hsize
          ⟨stop - 1 - u.val, by have := ctx.stopLe; omega⟩ (r.val - u.val) (by dsimp; omega) (by omega)
        dsimp only at h56
        have hD_lt : Hex.GramSchmidt.Int.gramDet sState.b (stop - 1 - u.val) (by have := ctx.stopLe; omega) <
            2 ^ (32 * L) := by
          have hd := ctx.detBound ⟨stop - 1 - u.val, by have := ctx.stopLe; omega⟩ (by dsimp; omega)
          rw [ctx.boundary.valid.d_eq (stop - 1 - u.val) (by have := ctx.stopLe; omega)] at hd
          simpa only [Int.natAbs_natCast] using hd
        have h2 : 2 ^ 56 * Hex.GramSchmidt.Int.gramDet sState.b (stop - 1 - u.val) (by have := ctx.stopLe; omega) <
            2 ^ 64 * 2 ^ (32 * L) := Nat.mul_lt_mul'' (by decide : 2 ^ 56 < 2 ^ 64) hD_lt
        have hpow : 2 ^ 64 * 2 ^ (32 * L) = 2 ^ (32 * (L + 2)) := by rw [← Nat.pow_add]; congr 1; ring
        omega
      gsRatio_lll := hgs_lll
      coordBound := fun r z hsuf u hu => by
        have h28 := dual_coord_abs_lt_pow28 sState.b hsize pos stop ctx.stopLe hs96 z u
          (fun t ht => hy_of_suf r z hsuf t (by omega))
        exact lt_trans h28 (by norm_num)
      tailBound := fun z u hsuf => by
        have h27 := dual_tailSum_abs_lt_pow27 sState.b ctx.boundary.independent hsize pos stop ctx.stopLe hs96 z u
          (fun t ht => hy_of_suf (u.val + 1) z hsuf t (by omega))
        have hsum_eq : mTailSum (dualModel sState pos stop hpos_le ctx.stopLe) z u =
            ∑ t ∈ Finset.Ioi u,
              dualNuInt sState.b ⟨stop - 1 - u.val, by have := ctx.stopLe; omega⟩ (t.val - u.val) (by dsimp; omega) * z t := by
          dsimp only [mTailSum, dualModel]
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [dite_eq_left (Fin.lt_def.mp (Finset.mem_Ioi.mp ht))]
        have hD_eq : mD1 (dualModel sState pos stop hpos_le ctx.stopLe) u =
            (Hex.GramSchmidt.Int.gramDet sState.b (stop - 1 - u.val) (by have := ctx.stopLe; omega) : Int) := by
          dsimp only [mD1, dualModel]
          have hd := ctx.boundary.valid.d_eq (stop - (u.val + 1)) (by have := ctx.stopLe; omega)
          have hdg := Hex.GramSchmidt.Int.gramDet_subst_val sState.b (stop - (u.val + 1)) (stop - 1 - u.val)
            (by have := ctx.stopLe; omega) (by have := ctx.stopLe; omega) (by omega)
          rw [hd, hdg]
        rw [hsum_eq, hD_eq]
        have hD_nn : (0 : Int) ≤ (Hex.GramSchmidt.Int.gramDet sState.b (stop - 1 - u.val) (by have := ctx.stopLe; omega) : Int) :=
          Nat.cast_nonneg _
        have hle : (2 : Int) ^ 27 ≤ 3 * (2 : Int) ^ 60 := by norm_num
        exact h27.le.trans (mul_le_mul_of_nonneg_right hle hD_nn)
      partialTailBound := fun z u r hsuf => by
        have hz28 : ∀ t : Fin (stop - pos), u.val < t.val → |z t| < (2 : Int) ^ 28 :=
          fun t ht => dual_coord_abs_lt_pow28 sState.b hsize pos stop ctx.stopLe hs96 z t
            (fun t' ht' => hy_of_suf (u.val + 1) z hsuf t' (by omega))
        have h91 := dual_partialTailSum_abs_bound96 sState.b ctx.boundary.independent hsize pos stop ctx.stopLe hs96 z u r hz28
        have hsum_eq : mPartialTailSum (dualModel sState pos stop hpos_le ctx.stopLe) z u r =
            ∑ t ∈ Finset.univ.filter (fun t : Fin (stop - pos) => u.val < t.val ∧ t.val < r),
              dualNuInt sState.b ⟨stop - 1 - u.val, by have := ctx.stopLe; omega⟩ (t.val - u.val) (by dsimp; omega) * z t := by
          dsimp only [mPartialTailSum, dualModel]
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [dite_eq_left (Finset.mem_filter.mp ht).2.1]
        rw [hsum_eq]
        have hnat : (∑ t ∈ Finset.univ.filter (fun t : Fin (stop - pos) => u.val < t.val ∧ t.val < r),
              dualNuInt sState.b ⟨stop - 1 - u.val, by have := ctx.stopLe; omega⟩ (t.val - u.val) (by dsimp; omega) * z t).natAbs ≤
            2 ^ 91 * Hex.GramSchmidt.Int.gramDet sState.b (stop - 1 - u.val) (by have := ctx.stopLe; omega) := by
          have h1 : (((∑ t ∈ Finset.univ.filter (fun t : Fin (stop - pos) => u.val < t.val ∧ t.val < r),
                dualNuInt sState.b ⟨stop - 1 - u.val, by have := ctx.stopLe; omega⟩ (t.val - u.val) (by dsimp; omega) * z t).natAbs : Nat) : Int) ≤
              (2 ^ 91 : Int) * (Hex.GramSchmidt.Int.gramDet sState.b (stop - 1 - u.val) (by have := ctx.stopLe; omega) : Int) := by
            rw [← Int.abs_eq_natAbs]; exact h91
          exact_mod_cast h1
        have hD_lt : Hex.GramSchmidt.Int.gramDet sState.b (stop - 1 - u.val) (by have := ctx.stopLe; omega) <
            2 ^ (32 * L) := by
          have hd := ctx.detBound ⟨stop - 1 - u.val, by have := ctx.stopLe; omega⟩ (by dsimp; omega)
          rw [ctx.boundary.valid.d_eq (stop - 1 - u.val) (by have := ctx.stopLe; omega)] at hd
          simpa only [Int.natAbs_natCast] using hd
        have hlt2 : 2 ^ 91 * Hex.GramSchmidt.Int.gramDet sState.b (stop - 1 - u.val) (by have := ctx.stopLe; omega) <
            2 ^ 128 * 2 ^ (32 * L) := Nat.mul_lt_mul'' (by decide : 2 ^ 91 < 2 ^ 128) hD_lt
        have hpow : 2 ^ 128 * 2 ^ (32 * L) = 2 ^ (32 * (L + 4)) := by rw [← Nat.pow_add]; congr 1; ring
        omega
      acc := ctx.acc }

/-! ## Section 4: Optimality ↔ `(99/100)` Cleanliness & Strict Determinant Drop Bridges -/

/-- Primal `blk39` non-improvement implies `PrimalClean99 sState.b pos stop`. -/
theorem primalClean99_of_enum_noImp {k : Nat} (sState : Hex.Internal.LLLState k k)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (pos stop : Nat) (hpos : pos + 2 ≤ stop) (hstop : stop ≤ k)
    (zBest : Fin (stop - pos) → Int)
    (hopt : ∀ w : Fin (stop - pos) → Int, w ≠ 0 →
      mClearedNorm (primalModel sState pos stop (by omega) hstop) zBest ≤
        mClearedNorm (primalModel sState pos stop (by omega) hstop) w)
    (hnoImp : ¬ (100 * mClearedNorm (primalModel sState pos stop (by omega) hstop) zBest <
      99 * mClearedNorm (primalModel sState pos stop (by omega) hstop) (mUnit0 (stop - pos)))) :
    PrimalClean99 sState.b pos stop := by
  intro w hw
  have h1 : 99 * rvClearedNorm sState pos stop hstop (blockUnit0 pos stop) ≤
      100 * rvClearedNorm sState pos stop hstop w := by
    have hopt' := hopt w hw
    rw [mClearedNorm_primal, mClearedNorm_primal] at hopt'
    rw [mClearedNorm_primal, mUnit0_eq_blockUnit0, mClearedNorm_primal] at hnoImp
    omega
  have ht := rvTelFactor_pos sState hvalid hind pos stop hstop
  have h2 : 99 * blockClearedNorm sState pos stop hstop (blockUnit0 pos stop) ≤
      100 * blockClearedNorm sState pos stop hstop w := by
    rw [← rvTelFactor_mul_rvClearedNorm, ← rvTelFactor_mul_rvClearedNorm]
    nlinarith
  have hP := blockProd_pos sState hvalid hind pos stop hstop
  have h3 : (99 : ℚ) * (blockClearedNorm sState pos stop hstop (blockUnit0 pos stop) : ℚ) ≤
      100 * (blockClearedNorm sState pos stop hstop w : ℚ) := by exact_mod_cast h2
  rw [bareiss_clearedNorm_eq_prod_mul_projBlockNormSq sState hvalid hind pos stop hstop,
      bareiss_clearedNorm_eq_prod_mul_projBlockNormSq sState hvalid hind pos stop hstop,
      ← projectedNormSq_eq_projBlockNormSq sState.b pos stop (by omega) hstop,
      ← projectedNormSq_eq_projBlockNormSq sState.b pos stop (by omega) hstop] at h3
  have hPQ : (0 : ℚ) < (blockProd sState pos stop hstop : ℚ) := by exact_mod_cast hP
  nlinarith only [h3, hPQ]

/-- Primal `blk39` improvement gives strict `(99/100)` drop of `projectedNormSq` (hence `100 * D'[pos+1] < 99 * D[pos+1]`). -/
theorem primal_strict_drop99_of_enum_imp {k : Nat} (sState : Hex.Internal.LLLState k k)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (pos stop : Nat) (hpos : pos + 2 ≤ stop) (hstop : stop ≤ k)
    (zBest : Fin (stop - pos) → Int)
    (himp : 100 * mClearedNorm (primalModel sState pos stop (by omega) hstop) zBest <
      99 * mClearedNorm (primalModel sState pos stop (by omega) hstop) (mUnit0 (stop - pos))) :
    (100 : ℚ) * projectedNormSq sState.b pos stop zBest <
      99 * projectedNormSq sState.b pos stop (blockUnit0 pos stop) := by
  rw [mClearedNorm_primal, mUnit0_eq_blockUnit0, mClearedNorm_primal] at himp
  have ht := rvTelFactor_pos sState hvalid hind pos stop hstop
  have h2 : 100 * blockClearedNorm sState pos stop hstop zBest <
      99 * blockClearedNorm sState pos stop hstop (blockUnit0 pos stop) := by
    rw [← rvTelFactor_mul_rvClearedNorm, ← rvTelFactor_mul_rvClearedNorm]
    nlinarith only [himp, ht]
  have hP := blockProd_pos sState hvalid hind pos stop hstop
  have h3 : (100 : ℚ) * (blockClearedNorm sState pos stop hstop zBest : ℚ) <
      99 * (blockClearedNorm sState pos stop hstop (blockUnit0 pos stop) : ℚ) := by exact_mod_cast h2
  rw [bareiss_clearedNorm_eq_prod_mul_projBlockNormSq sState hvalid hind pos stop hstop,
      bareiss_clearedNorm_eq_prod_mul_projBlockNormSq sState hvalid hind pos stop hstop,
      ← projectedNormSq_eq_projBlockNormSq sState.b pos stop (by omega) hstop,
      ← projectedNormSq_eq_projBlockNormSq sState.b pos stop (by omega) hstop] at h3
  have hPQ : (0 : ℚ) < (blockProd sState pos stop hstop : ℚ) := by exact_mod_cast hP
  nlinarith only [h3, hPQ]

/-- Dual `blk39` non-improvement implies `DualClean99 sState.b pos stop hstop`. -/
theorem dualClean99_of_enum_noImp {k : Nat} (sState : Hex.Internal.LLLState k k)
    (hvalid : sState.Valid) (pos stop : Nat) (hpos : pos + 2 ≤ stop) (hstop : stop ≤ k)
    (zBest : Fin (stop - pos) → Int)
    (hopt : ∀ w : Fin (stop - pos) → Int, w ≠ 0 →
      mClearedNorm (dualModel sState pos stop (by omega) hstop) zBest ≤
        mClearedNorm (dualModel sState pos stop (by omega) hstop) w)
    (hnoImp : ¬ (100 * mClearedNorm (dualModel sState pos stop (by omega) hstop) zBest <
      99 * mClearedNorm (dualModel sState pos stop (by omega) hstop) (mUnit0 (stop - pos)))) :
    DualClean99 sState.b pos stop hstop := by
  intro w hw
  have h1 := hopt w hw
  rw [mClearedNorm_dual_eq sState hvalid pos stop hpos hstop zBest,
      mClearedNorm_dual_eq sState hvalid pos stop hpos hstop w] at h1
  rw [mClearedNorm_dual_eq sState hvalid pos stop hpos hstop zBest,
      mClearedNorm_dual_eq sState hvalid pos stop hpos hstop (mUnit0 _),
      mUnit0_eq_dualUnit0] at hnoImp
  omega

/-- Dual `blk39` improvement gives strict `(99/100)` drop of `D[stop - 1]` after `dualInsert`! -/
theorem dualInsert_strict_drop99_of_enum_imp {k : Nat} (sState : Hex.Internal.LLLState k k)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (pos stop : Nat) (hpos : pos + 2 ≤ stop) (hstop : stop ≤ k)
    (zBest : Fin (stop - pos) → Int) (hzNe : zBest ≠ 0)
    (himp : 100 * mClearedNorm (dualModel sState pos stop (by omega) hstop) zBest <
      99 * mClearedNorm (dualModel sState pos stop (by omega) hstop) (mUnit0 (stop - pos))) :
    100 * Hex.GramSchmidt.Int.gramDet (dualInsert sState.b pos stop zBest) (stop - 1) (by omega) <
      99 * Hex.GramSchmidt.Int.gramDet sState.b (stop - 1) (by omega) := by
  rw [mClearedNorm_dual_eq sState hvalid pos stop hpos hstop,
      mClearedNorm_dual_eq sState hvalid pos stop hpos hstop, mUnit0_eq_dualUnit0] at himp
  have hP_pos : (0 : ℚ) < ∏ j ∈ Finset.Icc pos stop,
      if hj : j ≤ k then (Hex.GramSchmidt.Int.gramDet sState.b j hj : ℚ) else 1 := by
    refine Finset.prod_pos fun j hj => ?_
    have hj_le : j ≤ k := (Finset.mem_Icc.mp hj).2.trans hstop
    rw [dite_eq_left hj_le]
    exact_mod_cast gramDet_pos_all sState.b hind j hj_le
  have hq : (100 : ℚ) * (dualClearedNorm sState.b pos stop hstop zBest : ℚ) <
      99 * (dualClearedNorm sState.b pos stop hstop (dualUnit0 (stop - pos)) : ℚ) := by exact_mod_cast himp
  rw [dualClearedNorm_eq_prod_mul_dualNormSq sState.b hind pos stop hstop,
      dualClearedNorm_eq_prod_mul_dualNormSq sState.b hind pos stop hstop,
      dualNormSq_unit0 sState.b pos stop (by omega) hstop] at hq
  have hnorm_lt : (100 : ℚ) * dualNormSq sState.b pos stop hstop zBest <
      99 * ((Hex.GramSchmidt.Int.gramDet sState.b (stop - 1) (by omega) : ℚ) /
            (Hex.GramSchmidt.Int.gramDet sState.b stop hstop : ℚ)) := by nlinarith only [hq, hP_pos]
  have hle := dualInsert_gramDet_last_le sState.b hind pos stop (by omega) hstop zBest hzNe
  have hDs_pos : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet sState.b stop hstop : ℚ) := by
    exact_mod_cast gramDet_pos_all sState.b hind stop hstop
  have hltQ : ((100 * Hex.GramSchmidt.Int.gramDet (dualInsert sState.b pos stop zBest) (stop - 1) (by omega) : Nat) : ℚ) <
      ((99 * Hex.GramSchmidt.Int.gramDet sState.b (stop - 1) (by omega) : Nat) : ℚ) := by
    push_cast
    have hmul := mul_lt_mul_of_pos_right hnorm_lt hDs_pos
    have hrhs : 99 * ((Hex.GramSchmidt.Int.gramDet sState.b (stop - 1) (by omega) : ℚ) /
        (Hex.GramSchmidt.Int.gramDet sState.b stop hstop : ℚ)) *
        (Hex.GramSchmidt.Int.gramDet sState.b stop hstop : ℚ) =
        99 * (Hex.GramSchmidt.Int.gramDet sState.b (stop - 1) (by omega) : ℚ) := by
      field_simp [hDs_pos.ne']
    rw [hrhs] at hmul
    nlinarith only [hle, hmul]
  exact_mod_cast hltQ

end HermiteSVP.Bkz.W3DualModel

#print axioms HermiteSVP.Bkz.W3DualModel.slideDualCert_gsRatio_ge_inv_64sq
#print axioms HermiteSVP.Bkz.W3DualModel.EnumModelCtx.ofPrimal64
#print axioms HermiteSVP.Bkz.W3DualModel.EnumModelCtx.ofPrimalSlideDual
#print axioms HermiteSVP.Bkz.W3DualModel.EnumModelCtx.ofDual
#print axioms HermiteSVP.Bkz.W3DualModel.primalClean99_of_enum_noImp
#print axioms HermiteSVP.Bkz.W3DualModel.dualClean99_of_enum_noImp
#print axioms HermiteSVP.Bkz.W3DualModel.dualInsert_strict_drop99_of_enum_imp
