import Submission.FPEnumChernoff128
import Submission.ReverseMinkowski.EnumPairBridge

/-!
# Sharp Reverse Minkowski 2-Level DFS Cycle Bound for `fp_enum_block128` (`FPEnumRM128`)

Upgrades `FPEnumChernoff128` from 1D `theta3` per-level Chernoff bounds to **2-level Sharp
Reverse Minkowski (`ExactD2.exact_rm_d2` + Banaszczyk `rhoPrimal_shift_le`)**:

1. `rmChernoffHR` / `rmChernoffSR` & `RMChernoffProfile`: generalizes `ChernoffProfile` with
   an optional 2-level step `H(u + 3) = 1 + fZ(u + 2) + fPair(u + 1) * H(u + 1)` whenever
   `usePair (u + 1) = true`, where `fPair (u + 1)` bounds the 2D shifted Gaussian sum on
   consecutive LLL pair `(u + 1, u + 2)` via `ReverseMinkowski.EnumPairBridge.lll_pair_finset_sum_le_uncond`
   (which invokes `ReverseMinkowski.ExactD2.exact_rm_d2` and `PoissonLaguerre.complex_tsum_gaussian_upperTriangular`).
2. `ChernoffProfile.toRM`: lossless 0-overhead embedding (`usePair := fun _ => false`) for
   existing 1D cut-tree certificates.
3. `run_en128_dfs_rm` & `run_fp_enum_block128_rm`: proves `fp_enum_block128` (`2085..2531`)
   runs in `≤ cyEn128Chernoff (b - a) nodeUB` cycles under `RMChernoffProfile` and
   `FPEnum128LLL2Ok MU D a b`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

namespace HermiteSVP.Gen

open scoped BigOperators Classical
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open ReverseMinkowski.EnumPairBridge

/-! ## Section 1: 2-Level Sharp Reverse Minkowski Chernoff Recurrences & `RMChernoffProfile` -/

noncomputable def rmChernoffHR (fZ fPair : Nat → ℝ) (usePair : Nat → Bool) : Nat → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => 1 + fZ 1
  | u + 3 =>
    if usePair (u + 1) then
      1 + fZ (u + 2) + fPair (u + 1) * rmChernoffHR fZ fPair usePair (u + 1)
    else
      1 + fZ (u + 2) * rmChernoffHR fZ fPair usePair (u + 2)

noncomputable def rmChernoffSR (fZ fP fPair : Nat → ℝ) (usePair : Nat → Bool) : Nat → ℝ
  | 0 => 1
  | u + 1 => 1 + rmChernoffSR fZ fP fPair usePair u + fP (u + 1) * rmChernoffHR fZ fPair usePair (u + 1)

theorem rmChernoffHR_ge_one (fZ fPair : Nat → ℝ) (usePair : Nat → Bool)
    (hfZ : ∀ u, 0 ≤ fZ u) (hfPair : ∀ u, 0 ≤ fPair u) :
    ∀ u, (1 : ℝ) ≤ rmChernoffHR fZ fPair usePair u := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    match u with
    | 0 => exact le_rfl
    | 1 => exact le_rfl
    | 2 =>
      change (1 : ℝ) ≤ 1 + fZ 1
      linarith [hfZ 1]
    | u + 3 =>
      unfold rmChernoffHR
      split_ifs
      · have ih1 := ih (u + 1) (by omega)
        have hmul : 0 ≤ fPair (u + 1) * rmChernoffHR fZ fPair usePair (u + 1) :=
          mul_nonneg (hfPair (u + 1)) (by linarith)
        linarith [hfZ (u + 2)]
      · have ih2 := ih (u + 2) (by omega)
        have hmul : 0 ≤ fZ (u + 2) * rmChernoffHR fZ fPair usePair (u + 2) :=
          mul_nonneg (hfZ (u + 2)) (by linarith)
        linarith

theorem rmChernoffSR_ge_one (fZ fP fPair : Nat → ℝ) (usePair : Nat → Bool)
    (hfZ : ∀ u, 0 ≤ fZ u) (hfP : ∀ u, 0 ≤ fP u) (hfPair : ∀ u, 0 ≤ fPair u) :
    ∀ u, (1 : ℝ) ≤ rmChernoffSR fZ fP fPair usePair u
  | 0 => le_rfl
  | u + 1 => by
    unfold rmChernoffSR
    have ihS := rmChernoffSR_ge_one fZ fP fPair usePair hfZ hfP hfPair u
    have ihH := rmChernoffHR_ge_one fZ fPair usePair hfZ hfPair (u + 1)
    have hmul : 0 ≤ fP (u + 1) * rmChernoffHR fZ fPair usePair (u + 1) :=
      mul_nonneg (hfP (u + 1)) (by linarith)
    linarith

theorem rmChernoffSR_mono (fZ fP fPair : Nat → ℝ) (usePair : Nat → Bool)
    (hfZ : ∀ u, 0 ≤ fZ u) (hfP : ∀ u, 0 ≤ fP u) (hfPair : ∀ u, 0 ≤ fPair u)
    {u₁ u₂ : Nat} (hle : u₁ ≤ u₂) :
    rmChernoffSR fZ fP fPair usePair u₁ ≤ rmChernoffSR fZ fP fPair usePair u₂ := by
  induction hle with
  | refl => exact le_rfl
  | @step m _ ih =>
    change rmChernoffSR fZ fP fPair usePair u₁ ≤
      1 + rmChernoffSR fZ fP fPair usePair m + fP (m + 1) * rmChernoffHR fZ fPair usePair (m + 1)
    have hH := rmChernoffHR_ge_one fZ fPair usePair hfZ hfPair (m + 1)
    have hmul : 0 ≤ fP (m + 1) * rmChernoffHR fZ fPair usePair (m + 1) :=
      mul_nonneg (hfP (m + 1)) (by linarith)
    linarith

theorem rmChernoffHR_false (fZ fPair : Nat → ℝ) :
    ∀ u, rmChernoffHR fZ fPair (fun _ => false) u = chernoffHR fZ u
  | 0 => rfl
  | 1 => rfl
  | 2 => by simp [rmChernoffHR, chernoffHR]
  | u + 3 => by
      rw [rmChernoffHR]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [rmChernoffHR_false fZ fPair (u + 2)]; rfl

theorem rmChernoffSR_false (fZ fP fPair : Nat → ℝ) :
    ∀ u, rmChernoffSR fZ fP fPair (fun _ => false) u = chernoffSR fZ fP u
  | 0 => rfl
  | u + 1 => by
      simp only [rmChernoffSR, chernoffSR]
      rw [rmChernoffSR_false fZ fP fPair u, rmChernoffHR_false fZ fPair (u + 1)]

/-- 2-level Sharp Reverse Minkowski Chernoff profile for a block of length `q`. -/
structure RMChernoffProfile (q : Nat) (gsRatio : Nat → ℝ) where
  c : ℝ
  hc_pos : 0 < c
  fZ : Nat → ℝ
  fP : Nat → ℝ
  fPair : Nat → ℝ
  usePair : Nat → Bool
  hfZ_nn : ∀ u, 0 ≤ fZ u
  hfP_nn : ∀ u, 0 ≤ fP u
  hfPair_nn : ∀ u, 0 ≤ fPair u
  hfZ : ∀ u < q, theta3 (c * gsRatio u) ≤ fZ u
  hfP : ∀ u < q, (theta3 (c * gsRatio u) - 1) / 2 ≤ fP u
  hfPair : ∀ u, u + 1 < q → usePair u = true →
    max ((theta3 (c * Real.sqrt (gsRatio u * gsRatio (u + 1)))) ^ 2)
        (theta3 (c * gsRatio u) * theta3 (c * (((945 : ℝ) / 1000) ^ 2 * gsRatio u))) ≤ fPair u
  nodeUB : Nat
  hnodeUB : Real.exp c * rmChernoffSR fZ fP fPair usePair (q - 1) ≤ (nodeUB : ℝ)

/-- Lossless embedding of any 1D `ChernoffProfile` into `RMChernoffProfile` (`usePair = false`). -/
noncomputable def ChernoffProfile.toRM {q : Nat} {gsRatio : Nat → ℝ}
    (ch : ChernoffProfile q gsRatio) : RMChernoffProfile q gsRatio where
  c := ch.c
  hc_pos := ch.hc_pos
  fZ := ch.fZ
  fP := ch.fP
  fPair := fun _ => 0
  usePair := fun _ => false
  hfZ_nn := ch.hfZ_nn
  hfP_nn := ch.hfP_nn
  hfPair_nn := fun _ => le_rfl
  hfZ := ch.hfZ
  hfP := ch.hfP
  hfPair := fun _ _ h => by simp at h
  nodeUB := ch.nodeUB
  hnodeUB := by rw [rmChernoffSR_false]; exact ch.hnodeUB

/-- Local 2D LLL precondition on adjacent pairs `(a + j, a + j + 1)` of `(MU, D)` for `fp_enum_block128`. -/
structure FPEnum128LLL2Ok (MU : Nat → Nat → Int) (D : Nat → Int) (a b : Nat) : Prop where
  hmu_adj : ∀ j, j + 1 < b - a → |(MU (a + j + 1) (a + j) : ℝ) / (2 : ℝ) ^ FP_ENUM_P| ≤ 502 / 1000
  hlov_adj : ∀ j, j + 1 < b - a →
    (945 / 1000 : ℝ) * (D (a + j) : ℝ) ≤
      ((MU (a + j + 1) (a + j) : ℝ) / (2 : ℝ) ^ FP_ENUM_P) ^ 2 * (D (a + j) : ℝ) + (D (a + j + 1) : ℝ)
  halpha_adj : ∀ j, j + 1 < b - a → (D (a + j) : ℝ) ≤ (144 / 100 : ℝ) * (D (a + j + 1) : ℝ)

/-! ## Section 2: Sharp Reverse Minkowski Weighted DFS Helpers -/

private theorem exp_eleven_hundredths_le_rm : Real.exp ((11 : ℝ) / 100) ≤ (9 : ℝ) / 8 := by
  have h1 := exp_le_expUpperRat (by norm_num : (0 : Rat) ≤ (11 : Rat) / 100) 6 0 (by omega) (by norm_num)
  have h2 : expUpperRat 6 0 ((11 : Rat) / 100) ≤ (9 : Rat) / 8 := by
    norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]
  have h2R : (expUpperRat 6 0 ((11 : Rat) / 100) : ℝ) ≤ ((9 : Rat) / 8 : Rat) := by exact_mod_cast h2
  have h1' : Real.exp ((11 : ℝ) / 100) ≤ (expUpperRat 6 0 ((11 : Rat) / 100) : ℝ) := by
    simpa [Rat.cast_div, Rat.cast_ofNat] using h1
  have h98 : (((9 : Rat) / 8 : Rat) : ℝ) = (9 : ℝ) / 8 := by norm_num
  linarith

private theorem finset_sum_ne_zero_exp_neg_sq_le_two_fP_rm {a : ℝ} (ha : 0 < a) (S : Finset ℤ) :
    ∑ t ∈ S.erase 0, Real.exp (-a * (t : ℝ) ^ 2) ≤ theta3 a - 1 := by
  let Spos : Finset ℤ := (S.erase 0).filter (fun t => 0 < t)
  let Sneg : Finset ℤ := (S.erase 0).filter (fun t => t < 0)
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]; intro t h1 h2; simp only [Spos, Sneg, Finset.mem_filter] at h1 h2; omega
  have hunion : S.erase 0 = Spos ∪ Sneg := by
    ext t; simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · intro ⟨hne, hm⟩; rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · exact Or.inr ⟨⟨hne, hm⟩, hlt⟩
      · exact absurd rfl hne
      · exact Or.inl ⟨⟨hne, hm⟩, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  rw [hunion, Finset.sum_union hdisj]
  have hpos_le : ∑ t ∈ Spos, Real.exp (-a * (t : ℝ) ^ 2) ≤ (theta3 a - 1) / 2 := by
    let Npos : Finset ℕ := Spos.image Int.toNat
    have heq : ∑ t ∈ Spos, Real.exp (-a * (t : ℝ) ^ 2) = ∑ k ∈ Npos, Real.exp (-a * (k : ℝ) ^ 2) := by
      symm; rw [Finset.sum_image (fun x hx y hy hxy => by
        simp only [Finset.mem_coe, Spos, Finset.mem_filter] at hx hy
        have hx1 : (x.toNat : Int) = x := Int.toNat_of_nonneg (by omega)
        have hy1 : (y.toNat : Int) = y := Int.toNat_of_nonneg (by omega); omega)]
      refine Finset.sum_congr rfl fun t ht => ?_
      simp only [Spos, Finset.mem_filter] at ht
      have hcast : ((t.toNat : ℕ) : ℝ) = (t : ℝ) := by
        have hI : (t.toNat : Int) = t := Int.toNat_of_nonneg (by omega); exact_mod_cast hI
      rw [hcast]
    rw [heq]; exact finset_sum_pos_exp_neg_sq_le_theta3 ha Npos fun k hk => by
      rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩; simp only [Spos, Finset.mem_filter] at ht; omega
  have hneg_le : ∑ t ∈ Sneg, Real.exp (-a * (t : ℝ) ^ 2) ≤ (theta3 a - 1) / 2 := by
    let Nneg : Finset ℕ := Sneg.image (fun t => (-t).toNat)
    have heq : ∑ t ∈ Sneg, Real.exp (-a * (t : ℝ) ^ 2) = ∑ k ∈ Nneg, Real.exp (-a * (k : ℝ) ^ 2) := by
      symm; rw [Finset.sum_image (fun x hx y hy hxy => by
        simp only [Finset.mem_coe, Sneg, Finset.mem_filter] at hx hy
        have hx1 : ((-x).toNat : Int) = -x := Int.toNat_of_nonneg (by omega)
        have hy1 : ((-y).toNat : Int) = -y := Int.toNat_of_nonneg (by omega); omega)]
      refine Finset.sum_congr rfl fun t ht => ?_
      simp only [Sneg, Finset.mem_filter] at ht
      have hcast : (((-t).toNat : ℕ) : ℝ) = -(t : ℝ) := by
        have hI : ((-t).toNat : Int) = -t := Int.toNat_of_nonneg (by omega); exact_mod_cast hI
      rw [hcast, neg_sq]
    rw [heq]; exact finset_sum_pos_exp_neg_sq_le_theta3 ha Nneg fun k hk => by
      rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩; simp only [Sneg, Finset.mem_filter] at ht; omega
  linarith

private noncomputable def fp128RMWeight (D : Nat → Int) (a q : Nat) (R0 : Int) (R_ref : ℝ)
    (ch : RMChernoffProfile q (fun j => (D (a + j) : ℝ) / R_ref))
    (r : Nat) (x_suf : Nat → Int) (rem : Int) : ℝ :=
  let Rtop := fpPadRem FP_ENUM_P D a q R0
  let lam := ch.c * (Rtop / R_ref)
  let u := fpPadRem FP_ENUM_P D a (r + 1) rem / Rtop
  if ∀ t, r < t → t < q → x_suf t = 0 then
    (cyEn128Node q : ℝ) * Real.exp (lam * u) * rmChernoffSR ch.fZ ch.fP ch.fPair ch.usePair r
  else
    (cyEn128Node q : ℝ) * Real.exp (lam * u) * rmChernoffHR ch.fZ ch.fPair ch.usePair (r + 1)

private noncomputable def fp128RMCost (D : Nat → Int) (a q : Nat) (R0 : Int) (R_ref : ℝ)
    (ch : RMChernoffProfile q (fun j => (D (a + j) : ℝ) / R_ref))
    (r : Nat) (x_suf : Nat → Int) (rem : Int) : Nat :=
  Nat.floor (fp128RMWeight D a q R0 R_ref ch r x_suf rem) - cyEn128EdgeStep

private theorem fpPadRem_u_step_rm {P : Nat} {D : Nat → Int} {a r : Nat} {Rtop : ℝ} {rem sj xr : Int}
    (hRtop : 0 < Rtop) (hDr : 0 < D (a + r)) :
    fpPadRem P D a r (rem - fpTerm P (D (a + r)) sj xr) / Rtop ≤
      fpPadRem P D a (r + 1) rem / Rtop - ((xr : ℝ) + (sj : ℝ) / (2 : ℝ) ^ P) ^ 2 * (D (a + r) : ℝ) / Rtop := by
  have hstep := fpPadRem_step (P := P) (D := D) (a := a) (r := r) (rem := rem) (sj := sj) (xr := xr) hDr
  rw [← sub_div]
  exact (div_lt_div_of_pos_right hstep hRtop).le

private theorem fpPadRem_R0_pos_rm {MU : Nat → Nat → Int} {D : Nat → Int} {a b : Nat} {R0 : Int}
    (harith : FPEnum128ArithOk MU D a b) (hR0_pos : 0 < R0) :
    0 < fpPadRem FP_ENUM_P D a (b - a) R0 :=
  lt_of_lt_of_le (Int.cast_pos.mpr hR0_pos) (fpPadRem_ge_rem (fun j hj => harith.hD_pos hj))

private theorem fp128RMWeight_ge_node {D : Nat → Int} {a q r : Nat} {R0 : Int} {R_ref : ℝ}
    {ch : RMChernoffProfile q (fun j => (D (a + j) : ℝ) / R_ref)}
    {x_suf : Nat → Int} {rem : Int}
    (hD : ∀ j < q, 0 < D (a + j)) (hRref : 0 < R_ref) (hRtop : 0 < fpPadRem FP_ENUM_P D a q R0) (hrq : r < q) (hrem : 0 < rem) :
    (cyEn128Node q : ℝ) ≤ fp128RMWeight D a q R0 R_ref ch r x_suf rem := by
  have hpad : (0 : ℝ) < fpPadRem FP_ENUM_P D a (r + 1) rem :=
    lt_of_lt_of_le (Int.cast_pos.mpr hrem) (fpPadRem_ge_rem (fun j hj => hD j (by omega)))
  have hexp : 1 ≤ Real.exp (ch.c * (fpPadRem FP_ENUM_P D a q R0 / R_ref) *
      (fpPadRem FP_ENUM_P D a (r + 1) rem / fpPadRem FP_ENUM_P D a q R0)) :=
    Real.one_le_exp (mul_nonneg (mul_nonneg ch.hc_pos.le (div_nonneg hRtop.le hRref.le)) (div_nonneg hpad.le hRtop.le))
  have hN : (0 : ℝ) ≤ (cyEn128Node q : ℝ) := Nat.cast_nonneg _
  unfold fp128RMWeight
  split_ifs
  · have hS := rmChernoffSR_ge_one ch.fZ ch.fP ch.fPair ch.usePair ch.hfZ_nn ch.hfP_nn ch.hfPair_nn r
    nlinarith [mul_nonneg hN (le_trans zero_le_one hexp)]
  · have hH := rmChernoffHR_ge_one ch.fZ ch.fPair ch.usePair ch.hfZ_nn ch.hfPair_nn (r + 1)
    nlinarith [mul_nonneg hN (le_trans zero_le_one hexp)]

private theorem fp128RMCost_add_edge_le {D : Nat → Int} {a q r : Nat} {R0 : Int} {R_ref : ℝ}
    {ch : RMChernoffProfile q (fun j => (D (a + j) : ℝ) / R_ref)}
    {x_suf : Nat → Int} {rem : Int}
    (hD : ∀ j < q, 0 < D (a + j)) (hRref : 0 < R_ref) (hRtop : 0 < fpPadRem FP_ENUM_P D a q R0) (hrq : r < q) (hrem : 0 < rem) :
    ((cyEn128EdgeStep + fp128RMCost D a q R0 R_ref ch r x_suf rem : Nat) : ℝ) ≤
      fp128RMWeight D a q R0 R_ref ch r x_suf rem := by
  have hge := fp128RMWeight_ge_node (R0 := R0) (ch := ch) (x_suf := x_suf) hD hRref hRtop hrq hrem
  have hEdge_le : cyEn128EdgeStep ≤ cyEn128Node q := by unfold cyEn128Node; omega
  have hEdge_le_fl : cyEn128EdgeStep ≤ Nat.floor (fp128RMWeight D a q R0 R_ref ch r x_suf rem) :=
    le_trans hEdge_le (Nat.le_floor hge)
  unfold fp128RMCost
  rw [Nat.add_sub_of_le hEdge_le_fl]
  exact Nat.floor_le (le_trans (Nat.cast_nonneg _) hge)

/-- Decomposition of `fpSj` at level `j + 1` when `x1 = fun u => if u = j + 2 then t1 else x_suf u`:
    `fpSj(j + 1, x1) = t1 * MU(a + j + 2, a + j + 1) + ∑_{u ∈ [j + 3, q)} x_suf u * MU(a + u, a + j + 1)`. -/
private theorem fpSj_update_succ (MU : Nat → Nat → Int) (a j q : Nat) (hq : j + 2 < q)
    (x_suf : Nat → Int) (t1 : Int) :
    fpSj MU a (j + 1) q (fun u => if u = j + 2 then t1 else x_suf u) =
      t1 * MU (a + (j + 2)) (a + (j + 1)) +
      ∑ u ∈ Finset.Ico (j + 3) q, x_suf u * MU (a + u) (a + (j + 1)) := by
  unfold fpSj
  have hIco : Finset.Ico (j + 2) q = insert (j + 2) (Finset.Ico (j + 3) q) := by
    ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnotmem : (j + 2) ∉ Finset.Ico (j + 3) q := by simp
  rw [hIco, Finset.sum_insert hnotmem]
  dsimp only
  rw [ite_eq_left rfl]
  congr 1
  refine Finset.sum_congr rfl fun u hu => ?_
  have hne : u ≠ j + 2 := by rw [Finset.mem_Ico] at hu; omega
  rw [ite_eq_right hne]

/-- Algebraic helper: one-level cost splitting for `run_en128_int_loop_gen`. -/
private theorem int_loop_cost_split_rm (D : Nat → Int) (a q j : Nat)
    (childCost : (Nat → Int) → Int → Nat) (x_suf : Nat → Int) (sj rem lo hi : Int)
    (hcard4 : (Finset.Icc lo hi).card ≤
      ((Finset.Icc lo hi).filter (fun t => 1 ≤ rem - fpTerm FP_ENUM_P (D (a + (j + 1))) sj t)).card + 4) :
    cyEn128Fresh q + ((∑ t ∈ Finset.Icc lo hi, int128IterCostGen D a j childCost x_suf sj rem t) + cyEn128TailUp) + cyEn128EdgeStep ≤
      cyEn128Node q + ∑ t ∈ (Finset.Icc lo hi).filter (fun t => 1 ≤ rem - fpTerm FP_ENUM_P (D (a + (j + 1))) sj t),
        (cyEn128EdgeStep + childCost (fun u => if u = j + 1 then t else x_suf u)
          (rem - fpTerm FP_ENUM_P (D (a + (j + 1))) sj t)) := by
  let S_pass := (Finset.Icc lo hi).filter (fun t => 1 ≤ rem - fpTerm FP_ENUM_P (D (a + (j + 1))) sj t)
  have hsum_split : ∑ t ∈ Finset.Icc lo hi, int128IterCostGen D a j childCost x_suf sj rem t ≤
      (Finset.Icc lo hi).card * cyEn128TryFailCost +
        ∑ t ∈ S_pass, (cyEn128TryInt + childCost (fun u => if u = j + 1 then t else x_suf u) (rem - fpTerm FP_ENUM_P (D (a + (j + 1))) sj t)) := by
    have hle : ∑ t ∈ Finset.Icc lo hi, int128IterCostGen D a j childCost x_suf sj rem t ≤
        ∑ t ∈ Finset.Icc lo hi, (cyEn128TryFailCost +
          if 1 ≤ rem - fpTerm FP_ENUM_P (D (a + (j + 1))) sj t then
            cyEn128TryInt + childCost (fun u => if u = j + 1 then t else x_suf u) (rem - fpTerm FP_ENUM_P (D (a + (j + 1))) sj t)
          else 0) :=
      Finset.sum_le_sum fun t _ => by
        unfold int128IterCostGen; dsimp only []
        split_ifs
        · exact Nat.le_add_left _ _
        · exact Nat.le_add_right _ _
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.sum_filter] at hle
    exact hle
  have hcard_mul : (Finset.Icc lo hi).card * cyEn128TryFailCost ≤ S_pass.card * cyEn128TryFailCost + 4 * cyEn128TryFailCost := by
    have := Nat.mul_le_mul_right cyEn128TryFailCost hcard4; rwa [Nat.add_mul] at this
  have hsum_edge : ∑ t ∈ S_pass, (cyEn128EdgeStep + childCost (fun u => if u = j + 1 then t else x_suf u)
        (rem - fpTerm FP_ENUM_P (D (a + (j + 1))) sj t)) =
      S_pass.card * cyEn128TryFailCost +
        ∑ t ∈ S_pass, (cyEn128TryInt + childCost (fun u => if u = j + 1 then t else x_suf u)
          (rem - fpTerm FP_ENUM_P (D (a + (j + 1))) sj t)) := by
    unfold cyEn128EdgeStep
    have hrew : ∀ t ∈ S_pass, cyEn128TryFailCost + cyEn128TryInt + childCost (fun u => if u = j + 1 then t else x_suf u)
        (rem - fpTerm FP_ENUM_P (D (a + (j + 1))) sj t) =
        cyEn128TryFailCost + (cyEn128TryInt + childCost (fun u => if u = j + 1 then t else x_suf u)
          (rem - fpTerm FP_ENUM_P (D (a + (j + 1))) sj t)) := fun _ _ => Nat.add_assoc _ _ _
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hnode_ge : cyEn128Fresh q + cyEn128TailUp + 4 * cyEn128TryFailCost + cyEn128EdgeStep ≤ cyEn128Node q := le_max_left _ _
  have hsum_all := Nat.add_le_add_right hcard_mul (∑ t ∈ S_pass, (cyEn128TryInt + childCost (fun u => if u = j + 1 then t else x_suf u)
    (rem - fpTerm FP_ENUM_P (D (a + (j + 1))) sj t)))
  calc cyEn128Fresh q + ((∑ t ∈ Finset.Icc lo hi, int128IterCostGen D a j childCost x_suf sj rem t) + cyEn128TailUp) + cyEn128EdgeStep
      ≤ cyEn128Fresh q + (((Finset.Icc lo hi).card * cyEn128TryFailCost +
          ∑ t ∈ S_pass, (cyEn128TryInt + childCost (fun u => if u = j + 1 then t else x_suf u)
            (rem - fpTerm FP_ENUM_P (D (a + (j + 1))) sj t))) + cyEn128TailUp) + cyEn128EdgeStep :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right hsum_split cyEn128TailUp) (cyEn128Fresh q)) cyEn128EdgeStep
    _ ≤ cyEn128Fresh q + (S_pass.card * cyEn128TryFailCost + 4 * cyEn128TryFailCost +
          ∑ t ∈ S_pass, (cyEn128TryInt + childCost (fun u => if u = j + 1 then t else x_suf u)
            (rem - fpTerm FP_ENUM_P (D (a + (j + 1))) sj t)) + cyEn128TailUp) + cyEn128EdgeStep :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right hsum_all cyEn128TailUp) (cyEn128Fresh q)) cyEn128EdgeStep
    _ = (cyEn128Fresh q + cyEn128TailUp + 4 * cyEn128TryFailCost + cyEn128EdgeStep) +
          (S_pass.card * cyEn128TryFailCost +
            ∑ t ∈ S_pass, (cyEn128TryInt + childCost (fun u => if u = j + 1 then t else x_suf u)
              (rem - fpTerm FP_ENUM_P (D (a + (j + 1))) sj t))) := by ring
    _ ≤ cyEn128Node q + ∑ t ∈ S_pass, (cyEn128EdgeStep + childCost (fun u => if u = j + 1 then t else x_suf u)
          (rem - fpTerm FP_ENUM_P (D (a + (j + 1))) sj t)) := by rw [← hsum_edge]; exact Nat.add_le_add_right hnode_ge _

/-! ## Section 3: Master 2-Level Sharp Reverse Minkowski DFS & Block Enumeration Theorems -/

private theorem run_en128_dfs_rm {regions : MemoryRegions} {k : Nat}
    (elay : EnumLocLayout regions k) (MU : Nat → Nat → Int) (D : Nat → Int)
    {a b ret : Nat} {R0 : Int} {R_ref : ℝ}
    (hab : b ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (harith : FPEnum128ArithOk MU D a b)
    (hlll2 : FPEnum128LLL2Ok MU D a b)
    (hR0_pos : 0 < R0) (hR0_le : R0 ≤ fpRem0 (D a)) (hRref_pos : 0 < R_ref)
    (ch : RMChernoffProfile (b - a) (fun j => (D (a + j) : ℝ) / R_ref))
    (hfZ0 : ch.fZ 0 ≤ 3) :
    ∀ (r : Nat), r < b - a →
      ∀ (x_suf bestX0 : Nat → Int) (rem bestRem0 : Int) (s : State),
        0 < rem →
        rem = R0 - fpTailRho FP_ENUM_P MU D a (r + 1) (b - a) x_suf →
        BestInv128 MU D a (b - a) R0 bestRem0 bestX0 →
        s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_fresh) →
        FPRegsLoc elay s →
        Enum128Static elay MU D a b ret R0 s →
        rdW s (elay.eb + 24) = BitVec.ofNat 64 r →
        rdW s (elay.nzAddr r) = BitVec.ofNat 64 (if ∃ t, r < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0) →
        getS s (elay.remAddr (r + 1)) FP_ENUM_L_W = rem →
        (∀ u, r < u → u < b - a → getS s (elay.xAddr u) 2 = x_suf u) →
        getS s elay.bestRemAddr FP_ENUM_L_W = bestRem0 →
        (∀ t < b - a, getS s (elay.bestXAddr t) 2 = bestX0 t) →
        ∃ (sf : State) (bestRem1 : Int) (bestX1 : Nat → Int),
          GuardedRunsLe regions s sf
            (fp128RMCost D a (b - a) R0 R_ref ch r x_suf rem)
            (fp128RMCost D a (b - a) R0 R_ref ch r x_suf rem) ∧
          FPRegsLoc elay sf ∧
          MemExcept s sf (Enum128DfsMod elay r) ∧
          (r + 1 < b - a →
            sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_next) ∧
            rdW sf (elay.eb + 24) = BitVec.ofNat 64 (r + 1)) ∧
          (r + 1 = b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * ret)) ∧
          getS sf elay.bestRemAddr FP_ENUM_L_W = bestRem1 ∧
          (∀ t < b - a, getS sf (elay.bestXAddr t) 2 = bestX1 t) ∧
          BestInv128 MU D a (b - a) R0 bestRem1 bestX1 ∧
          bestRem1 ≤ bestRem0 ∧
          (∀ y : Nat → Int,
            (∀ u, r < u → u < b - a → y u = x_suf u) →
            LeadingPos (b - a) y →
            fpRho FP_ENUM_P MU D a (b - a) y < R0 →
            bestRem1 ≤ fpRho FP_ENUM_P MU D a (b - a) y) := by
  classical
  have hP_ge128 : 128 ≤ FP_ENUM_P := by decide
  obtain ⟨P2R, hP2R_eq⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ FP_ENUM_P := ⟨_, rfl⟩
  have hRtop := fpPadRem_R0_pos_rm harith hR0_pos
  obtain ⟨Rtop, hRtop_eq⟩ : ∃ x : ℝ, x = fpPadRem FP_ENUM_P D a (b - a) R0 := ⟨_, rfl⟩
  have hRtop_pos' : 0 < Rtop := hRtop_eq.symm ▸ hRtop
  obtain ⟨lam, hlam_eq⟩ : ∃ x : ℝ, x = ch.c * (Rtop / R_ref) := ⟨_, rfl⟩
  have hlam_pos : 0 < lam := by rw [hlam_eq]; exact mul_pos ch.hc_pos (div_pos hRtop_pos' hRref_pos)
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih_dfs =>
  by_cases hr0 : r = 0
  · subst hr0
    intro hrq x_suf bestX0 rem bestRem0 s hrem_pos hrem_eq hbest0 hpc hregs hst hcur hnz hrem_mem hx_mem hbr_mem hbx_mem
    have hDr_ge : (2 : Int) ^ 64 ≤ D (a + 0) := harith.hD_ge 0 hrq
    have hDr_pos : 0 < D (a + 0) := harith.hD_pos hrq
    have hDr_R : (0 : ℝ) < (D (a + 0) : ℝ) := Int.cast_pos.mpr hDr_pos
    have hrem_lt_D : rem < 2 ^ 14 * D (a + 0) := by
      have hnn := fpTailRho_nonneg (P := FP_ENUM_P) (MU := MU) (D := D) (a := a) (r := 1) (q := b - a) (fun j _ hj => harith.hD_pos hj) x_suf
      linarith [harith.hrem0_ratio 0 hrq]
    let sj := fpSj MU a 0 (b - a) x_suf
    obtain ⟨sh, hsh_eq⟩ : ∃ x : ℝ, x = (sj : ℝ) / (2 : ℝ) ^ FP_ENUM_P := ⟨_, rfl⟩
    let lo := fpLoFast FP_ENUM_P (D (a + 0)) rem sj
    let lo_eff := if ∀ u, 0 < u → u < b - a → x_suf u = 0 then 0 else lo
    let hi := fpHiFast FP_ENUM_P (D (a + 0)) rem sj
    obtain ⟨s2, r_fr, hpc2, hregs2, hmem2, hst2, hcur2, hlo2, hhi2, hnz2, hsj2, hrem2, hxu2, hbr2, hbx2⟩ :=
      run_en128_fresh_pair elay hrq hab harith hR0_le hrem_pos hrem_eq hpc hregs hst hcur hnz hrem_mem hx_mem hbr_mem hbx_mem
    have hlo_le_eff : lo ≤ lo_eff := by
      dsimp only [lo_eff]; split_ifs with hzero
      · have hsj0 : sj = 0 := by
          dsimp only [sj]; unfold fpSj
          exact Finset.sum_eq_zero fun t ht => by rw [Finset.mem_Ico] at ht; rw [hzero t (by omega) ht.2, zero_mul]
        dsimp only [lo]; rw [hsj0]; exact fpLoFast_zero_le_zero FP_ENUM_P (D (a + 0)) rem
      · exact le_rfl
    have hlo_le_hi : lo_eff ≤ hi := by
      dsimp only [lo_eff]; split_ifs with hzero
      · have hsj0 : sj = 0 := by
          dsimp only [sj]; unfold fpSj
          exact Finset.sum_eq_zero fun t ht => by rw [Finset.mem_Ico] at ht; rw [hzero t (by omega) ht.2, zero_mul]
        dsimp only [hi]; rw [hsj0]; exact zero_le_fpHiFast_zero FP_ENUM_P (D (a + 0)) rem
      · exact fpLoFast_le_fpHiFast
    have hcard_eq : (hi + 1 - lo_eff).toNat = (Finset.Icc lo_eff hi).card := by rw [Int.card_Icc]
    obtain ⟨sf, bRem1, bX1, r_lp, hregsf, hmem_lp, hlt_f, heq_f, hbrf, hbxf, hbInv1, hble1, hmin_lp⟩ :=
      run_en128_leaf_loop elay hrq hab hret harith hR0_le hrem_pos hrem_eq rfl
        (Finset.Icc lo_eff hi).card lo_eff s2 bestRem0 bestX0 hlo_le_eff (Int.le_add_one hlo_le_hi) hcard_eq
        hbest0 hpc2 hregs2 hst2 hcur2 hlo2 hhi2 hnz2 hsj2 hrem2 hxu2 hbr2 hbx2
    let S_pass : Finset ℤ := (Finset.Icc lo_eff hi).filter (fun t => 1 ≤ rem - fpTerm FP_ENUM_P (D (a + 0)) sj t)
    have hcard4 : (Finset.Icc lo_eff hi).card ≤ S_pass.card + 4 :=
      card_Icc_sub_le_pass_add_four hlo_le_eff (fp_card_Icc_le_pass_add_four_fast hP_ge128 hDr_ge hrem_pos hrem_lt_D)
    obtain ⟨u0, hu0_eq⟩ : ∃ x : ℝ, x = fpPadRem FP_ENUM_P D a 1 rem / Rtop := ⟨_, rfl⟩
    have hu0_pos : 0 < u0 := by
      rw [hu0_eq]; exact div_pos (lt_of_lt_of_le (Int.cast_pos.mpr hrem_pos) (fpPadRem_ge_rem (fun j hj => harith.hD_pos (by omega)))) hRtop_pos'
    have hexp_ge1 : 1 ≤ Real.exp (lam * u0) := Real.one_le_exp (mul_nonneg hlam_pos.le hu0_pos.le)
    have hSpass_le : (S_pass.card : ℝ) ≤ Real.exp (lam * u0) * 3 := by
      have hstep : ∀ t ∈ S_pass, ((t : ℝ) + sh) ^ 2 * ((D (a + 0) : ℝ) / Rtop) ≤ u0 := by
        intro t ht
        have h1 : 0 < rem - fpTerm FP_ENUM_P (D (a + 0)) sj t := lt_of_lt_of_le Int.zero_lt_one (Finset.mem_filter.mp ht).2
        have htm := fp_term_lower_real (P := FP_ENUM_P) (D_r := D (a + 0)) (sj := sj) (xr := t) hDr_pos
        rw [← hsh_eq, ← hP2R_eq] at htm
        have hpad : fpPadRem FP_ENUM_P D a 1 rem = (rem : ℝ) + ((D (a + 0) : ℝ) / P2R + 1) := by
          unfold fpPadRem fpDelta; rw [Finset.sum_range_one, ← hP2R_eq]
        have hlt_pad : ((t : ℝ) + sh) ^ 2 * (D (a + 0) : ℝ) < fpPadRem FP_ENUM_P D a 1 rem := by
          have hrem_gt : (fpTerm FP_ENUM_P (D (a + 0)) sj t : ℝ) < (rem : ℝ) := Int.cast_lt.mpr (sub_pos.mp h1)
          linarith only [htm, hpad, hrem_gt]
        rw [hu0_eq, mul_div_assoc', div_le_div_iff_of_pos_right hRtop_pos']; exact hlt_pad.le
      have hsum1 : (S_pass.card : ℝ) ≤ ∑ t ∈ S_pass, Real.exp (lam * (u0 - ((t : ℝ) + sh) ^ 2 * ((D (a + 0) : ℝ) / Rtop))) := by
        have hcard_sum : (S_pass.card : ℝ) = ∑ _t ∈ S_pass, (1 : ℝ) := by simp
        rw [hcard_sum]; exact Finset.sum_le_sum fun t ht => Real.one_le_exp (mul_nonneg hlam_pos.le (sub_nonneg.mpr (hstep t ht)))
      have hsum2 : ∑ t ∈ S_pass, Real.exp (lam * (u0 - ((t : ℝ) + sh) ^ 2 * ((D (a + 0) : ℝ) / Rtop))) =
          Real.exp (lam * u0) * ∑ t ∈ S_pass, Real.exp (-(ch.c * ((D (a + 0) : ℝ) / R_ref)) * ((t : ℝ) + sh) ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_; rw [← Real.exp_add]; apply congrArg Real.exp
        have hlam_mul : lam * (((t : ℝ) + sh) ^ 2 * ((D (a + 0) : ℝ) / Rtop)) =
            ch.c * ((D (a + 0) : ℝ) / R_ref) * ((t : ℝ) + sh) ^ 2 := by rw [hlam_eq]; field_simp [hRtop_pos'.ne', hRref_pos.ne']
        linarith only [show lam * (u0 - ((t : ℝ) + sh) ^ 2 * ((D (a + 0) : ℝ) / Rtop)) =
          lam * u0 - lam * (((t : ℝ) + sh) ^ 2 * ((D (a + 0) : ℝ) / Rtop)) by ring, hlam_mul]
      have hth := finset_sum_exp_neg_sq_le_theta3 (a := ch.c * ((D (a + 0) : ℝ) / R_ref))
        (mul_pos ch.hc_pos (div_pos hDr_R hRref_pos)) sh S_pass
      have hth3 : theta3 (ch.c * ((D (a + 0) : ℝ) / R_ref)) ≤ 3 := (ch.hfZ 0 hrq).trans hfZ0
      have hmul := mul_le_mul_of_nonneg_left (hth.trans hth3) (Real.exp_pos (lam * u0)).le
      linarith only [hsum1, hsum2, hmul]
    have htot_le : ((cyEn128Fresh (b - a) + ((Finset.Icc lo_eff hi).card * cyEn128TryLeaf (b - a) + cyEn128TailUp) + cyEn128EdgeStep : Nat) : ℝ) ≤
        fp128RMWeight D a (b - a) R0 R_ref ch 0 x_suf rem := by
      have hnode_ge : (cyEn128Fresh (b - a) + cyEn128TailUp + 7 * cyEn128TryLeaf (b - a) + cyEn128EdgeStep : Nat) ≤ cyEn128Node (b - a) := le_max_right _ _
      have hnode_geR : ((cyEn128Fresh (b - a) + cyEn128TailUp + 7 * cyEn128TryLeaf (b - a) + cyEn128EdgeStep : Nat) : ℝ) ≤ (cyEn128Node (b - a) : ℝ) := by exact_mod_cast hnode_ge
      have hcard_R : ((Finset.Icc lo_eff hi).card : ℝ) ≤ (S_pass.card : ℝ) + 4 := by exact_mod_cast hcard4
      have hleaf_nn : (0 : ℝ) ≤ (cyEn128TryLeaf (b - a) : ℝ) := Nat.cast_nonneg _
      have h1 : ((cyEn128Fresh (b - a) + ((Finset.Icc lo_eff hi).card * cyEn128TryLeaf (b - a) + cyEn128TailUp) + cyEn128EdgeStep : Nat) : ℝ) ≤
          ((cyEn128Fresh (b - a) + cyEn128TailUp + 7 * cyEn128TryLeaf (b - a) + cyEn128EdgeStep : Nat) : ℝ) * Real.exp (lam * u0) := by
        push_cast
        have hm1 := mul_le_mul_of_nonneg_right hcard_R hleaf_nn
        have hm2 := mul_le_mul_of_nonneg_right hSpass_le hleaf_nn
        have hbase_nn : (0 : ℝ) ≤ (cyEn128Fresh (b - a) : ℝ) + (cyEn128TailUp : ℝ) + 4 * (cyEn128TryLeaf (b - a) : ℝ) + (cyEn128EdgeStep : ℝ) := by positivity
        have hm3 := mul_le_mul_of_nonneg_left hexp_ge1 hbase_nn
        linarith only [hm1, hm2, hm3]
      have h2 : (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u0) ≤ fp128RMWeight D a (b - a) R0 R_ref ch 0 x_suf rem := by
        unfold fp128RMWeight; simp only [zero_add]; rw [← hRtop_eq, ← hlam_eq, ← hu0_eq]; split_ifs
        · simp only [rmChernoffSR, mul_one]; exact le_rfl
        · simp only [rmChernoffHR, mul_one]; exact le_rfl
      exact h1.trans ((mul_le_mul_of_nonneg_right hnode_geR (Real.exp_pos _).le).trans h2)
    have hcy_le : cyEn128Fresh (b - a) + ((Finset.Icc lo_eff hi).card * cyEn128TryLeaf (b - a) + cyEn128TailUp) ≤
        fp128RMCost D a (b - a) R0 R_ref ch 0 x_suf rem := Nat.le_sub_of_add_le (Nat.le_floor htot_le)
    refine ⟨sf, bRem1, bX1, (r_fr.thenDo r_lp).mono hcy_le hcy_le, hregsf, hmem2.trans hmem_lp, hlt_f, heq_f, hbrf, hbxf, hbInv1, hble1, ?_⟩
    intro y hy_u hy_lp hy_tree
    have hterm_lt : fpTerm FP_ENUM_P (D (a + 0)) sj (y 0) < rem := by
      have hrho_y : fpRho FP_ENUM_P MU D a (b - a) y = fpTerm FP_ENUM_P (D (a + 0)) sj (y 0) + fpTailRho FP_ENUM_P MU D a 1 (b - a) x_suf := by
        unfold fpRho; rw [fpTailRho_succ128 hrq, fpSj_congr_tail128 (fun u hu1 hu2 => hy_u u hu1 hu2),
          fpTailRho_congr128 (fun u hu1 hu2 => hy_u u (by omega) hu2)]
      linarith only [hrem_eq, hy_tree, hrho_y]
    have hiv := fp_interval_sound_fast hP_ge128 hDr_ge hrem_pos hterm_lt
    have hy_nz : ∃ t < b - a, y t ≠ 0 := by rcases hy_lp with ⟨t, ht, hpos, _⟩; exact ⟨t, ht, by omega⟩
    have hlo_y : lo_eff ≤ y 0 := by
      dsimp only [lo_eff]; split_ifs with hzero
      · rcases hy_lp with ⟨t, ht, hpos, _⟩
        have ht0 : t = 0 := by
          by_contra hne
          have := hy_u t (by omega) ht; have := hzero t (by omega) ht; omega
        subst ht0; omega
      · exact hiv.1
    exact hmin_lp y hy_u hlo_y hiv.2 hy_nz hy_tree
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    intro hrq x_suf bestX0 rem bestRem0 s hrem_pos hrem_eq hbest0 hpc hregs hst hcur hnz hrem_mem hx_mem hbr_mem hbx_mem
    have hDr_ge : (2 : Int) ^ 64 ≤ D (a + (j + 1)) := harith.hD_ge (j + 1) hrq
    have hDr_pos : 0 < D (a + (j + 1)) := harith.hD_pos hrq
    have hDr_R : (0 : ℝ) < (D (a + (j + 1)) : ℝ) := Int.cast_pos.mpr hDr_pos
    have hrem_lt_D : rem < 2 ^ 14 * D (a + (j + 1)) := by
      have hnn := fpTailRho_nonneg (P := FP_ENUM_P) (MU := MU) (D := D) (a := a) (r := j + 2) (q := b - a) (fun l _ hl => harith.hD_pos hl) x_suf
      linarith [harith.hrem0_ratio (j + 1) hrq]
    let sj := fpSj MU a (j + 1) (b - a) x_suf
    obtain ⟨sh, hsh_eq⟩ : ∃ x : ℝ, x = (sj : ℝ) / (2 : ℝ) ^ FP_ENUM_P := ⟨_, rfl⟩
    let lo := fpLoFast FP_ENUM_P (D (a + (j + 1))) rem sj
    let lo_eff := if ∀ u, j + 1 < u → u < b - a → x_suf u = 0 then 0 else lo
    let hi := fpHiFast FP_ENUM_P (D (a + (j + 1))) rem sj
    obtain ⟨s2, r_fr, hpc2, hregs2, hmem2, hst2, hcur2, hlo2, hhi2, hnz2, hsj2, hrem2, hxu2, hbr2, hbx2⟩ :=
      run_en128_fresh_pair elay hrq hab harith hR0_le hrem_pos hrem_eq hpc hregs hst hcur hnz hrem_mem hx_mem hbr_mem hbx_mem
    have hlo_le_eff : lo ≤ lo_eff := by
      dsimp only [lo_eff]; split_ifs with hzero
      · have hsj0 : sj = 0 := by
          dsimp only [sj]; unfold fpSj
          exact Finset.sum_eq_zero fun t ht => by rw [Finset.mem_Ico] at ht; rw [hzero t (by omega) ht.2, zero_mul]
        dsimp only [lo]; rw [hsj0]; exact fpLoFast_zero_le_zero FP_ENUM_P (D (a + (j + 1))) rem
      · exact le_rfl
    have hlo_le_hi : lo_eff ≤ hi := by
      dsimp only [lo_eff]; split_ifs with hzero
      · have hsj0 : sj = 0 := by
          dsimp only [sj]; unfold fpSj
          exact Finset.sum_eq_zero fun t ht => by rw [Finset.mem_Ico] at ht; rw [hzero t (by omega) ht.2, zero_mul]
        dsimp only [hi]; rw [hsj0]; exact zero_le_fpHiFast_zero FP_ENUM_P (D (a + (j + 1))) rem
      · exact fpLoFast_le_fpHiFast
    have hcard_eq : (hi + 1 - lo_eff).toNat = (Finset.Icc lo_eff hi).card := by rw [Int.card_Icc]
    let S_pass : Finset ℤ := (Finset.Icc lo_eff hi).filter (fun t => 1 ≤ rem - fpTerm FP_ENUM_P (D (a + (j + 1))) sj t)
    have hcard4 : (Finset.Icc lo_eff hi).card ≤ S_pass.card + 4 :=
      card_Icc_sub_le_pass_add_four hlo_le_eff (fp_card_Icc_le_pass_add_four_fast hP_ge128 hDr_ge hrem_pos hrem_lt_D)
    obtain ⟨u_hi, huhi_eq⟩ : ∃ x : ℝ, x = fpPadRem FP_ENUM_P D a (j + 2) rem / Rtop := ⟨_, rfl⟩
    have hu_pos : 0 < u_hi := by
      rw [huhi_eq]; exact div_pos (lt_of_lt_of_le (Int.cast_pos.mpr hrem_pos) (fpPadRem_ge_rem (fun l hl => harith.hD_pos (by omega)))) hRtop_pos'
    have hexp_ge1 : 1 ≤ Real.exp (lam * u_hi) := Real.one_le_exp (mul_nonneg hlam_pos.le hu_pos.le)
    have hchild_u : ∀ t ∈ S_pass,
        let rem' := rem - fpTerm FP_ENUM_P (D (a + (j + 1))) sj t
        0 < rem' ∧
        lam * (fpPadRem FP_ENUM_P D a (j + 1) rem' / Rtop) ≤
          lam * u_hi - (ch.c * ((D (a + (j + 1)) : ℝ) / R_ref)) * ((t : ℝ) + sh) ^ 2 := by
      intro t ht
      have hrem'_pos : 0 < rem - fpTerm FP_ENUM_P (D (a + (j + 1))) sj t := lt_of_lt_of_le Int.zero_lt_one (Finset.mem_filter.mp ht).2
      have hst_u := fpPadRem_u_step_rm (P := FP_ENUM_P) (D := D) (a := a) (r := j + 1) (Rtop := Rtop)
        (rem := rem) (sj := sj) (xr := t) hRtop_pos' hDr_pos
      refine ⟨hrem'_pos, ?_⟩
      rw [← hsh_eq, ← huhi_eq] at hst_u
      have hmul := mul_le_mul_of_nonneg_left hst_u hlam_pos.le
      have halg : lam * (u_hi - ((t : ℝ) + sh) ^ 2 * (D (a + (j + 1)) : ℝ) / Rtop) =
          lam * u_hi - (ch.c * ((D (a + (j + 1)) : ℝ) / R_ref)) * ((t : ℝ) + sh) ^ 2 := by
        have hlam_term : lam * (((t : ℝ) + sh) ^ 2 * (D (a + (j + 1)) : ℝ) / Rtop) =
            ch.c * ((D (a + (j + 1)) : ℝ) / R_ref) * ((t : ℝ) + sh) ^ 2 := by
          rw [hlam_eq]; field_simp [hRtop_pos'.ne', hRref_pos.ne']
        linarith only [show lam * (u_hi - ((t : ℝ) + sh) ^ 2 * (D (a + (j + 1)) : ℝ) / Rtop) =
          lam * u_hi - lam * (((t : ℝ) + sh) ^ 2 * (D (a + (j + 1)) : ℝ) / Rtop) by ring, hlam_term]
      linarith only [hmul, halg]
    -- Check if we are in the 2-level Sharp Reverse Minkowski branch:
    -- `¬∀ u > j + 1, x_suf u = 0`, `j = m + 1`, and `ch.usePair (m + 1) = true`!
    by_cases hpair_br : (¬∀ u, j + 1 < u → u < b - a → x_suf u = 0) ∧ 1 ≤ j ∧ ch.usePair j = true
    · -- === 2-LEVEL SHARP REVERSE MINKOWSKI BRANCH (`ExactD2.exact_rm_d2` + `rhoPrimal_shift_le`) ===
      obtain ⟨hzero, hj1, huse⟩ := hpair_br
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hlo_eff_eq : lo_eff = lo := if_neg hzero
      let childCost0 : (Nat → Int) → Int → Nat := fun x0 rem0 => fp128RMCost D a (b - a) R0 R_ref ch m x0 rem0
      let childCost1 : (Nat → Int) → Int → Nat := fun x1 rem1 =>
        let sj1 := fpSj MU a (m + 1) (b - a) x1
        let lo1 := if ∀ u, m + 1 < u → u < b - a → x1 u = 0 then 0 else fpLoFast FP_ENUM_P (D (a + (m + 1))) rem1 sj1
        let hi1 := fpHiFast FP_ENUM_P (D (a + (m + 1))) rem1 sj1
        cyEn128Fresh (b - a) + ((∑ t0 ∈ Finset.Icc lo1 hi1, int128IterCostGen D a m childCost0 x1 sj1 rem1 t0) + cyEn128TailUp)
      have hchild1_run : ∀ (x1 bestX1 : Nat → Int) (rem1 bestRem1 : Int) (s1 : State),
          0 < rem1 → rem1 = R0 - fpTailRho FP_ENUM_P MU D a (m + 2) (b - a) x1 →
          BestInv128 MU D a (b - a) R0 bestRem1 bestX1 →
          s1.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_fresh) →
          FPRegsLoc elay s1 → Enum128Static elay MU D a b ret R0 s1 →
          rdW s1 (elay.eb + 24) = BitVec.ofNat 64 (m + 1) →
          rdW s1 (elay.nzAddr (m + 1)) = BitVec.ofNat 64 (if ∃ t, m + 1 < t ∧ t < b - a ∧ x1 t ≠ 0 then 1 else 0) →
          getS s1 (elay.remAddr (m + 2)) FP_ENUM_L_W = rem1 →
          (∀ u, m + 1 < u → u < b - a → getS s1 (elay.xAddr u) 2 = x1 u) →
          getS s1 elay.bestRemAddr FP_ENUM_L_W = bestRem1 →
          (∀ t < b - a, getS s1 (elay.bestXAddr t) 2 = bestX1 t) →
          ∃ (sf1 : State) (bR1 : Int) (bX1 : Nat → Int),
            GuardedRunsLe regions s1 sf1 (childCost1 x1 rem1) (childCost1 x1 rem1) ∧
            FPRegsLoc elay sf1 ∧
            MemExcept s1 sf1 (Enum128DfsMod elay (m + 1)) ∧
            (m + 2 < b - a → sf1.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_next) ∧ rdW sf1 (elay.eb + 24) = BitVec.ofNat 64 (m + 2)) ∧
            (m + 2 = b - a → sf1.pc = BitVec.ofNat 64 (4096 + 4 * ret)) ∧
            getS sf1 elay.bestRemAddr FP_ENUM_L_W = bR1 ∧
            (∀ t < b - a, getS sf1 (elay.bestXAddr t) 2 = bX1 t) ∧
            BestInv128 MU D a (b - a) R0 bR1 bX1 ∧
            bR1 ≤ bestRem1 ∧
            (∀ y : Nat → Int, (∀ u, m + 1 < u → u < b - a → y u = x1 u) →
              LeadingPos (b - a) y → fpRho FP_ENUM_P MU D a (b - a) y < R0 →
              bR1 ≤ fpRho FP_ENUM_P MU D a (b - a) y) := by
        intro x1 bestX1 rem1 bestRem1 s1 hrem1_pos hrem1_eq hbest1 hpc1 hregs1 hst1 hcur1 hnz1 hrem1_mem hx1_mem hbr1_mem hbx1_mem
        have hm1_lt : m + 1 < b - a := by omega
        have hD1_ge : (2 : Int) ^ 64 ≤ D (a + (m + 1)) := harith.hD_ge (m + 1) hm1_lt
        let sj1 := fpSj MU a (m + 1) (b - a) x1
        let lo1_raw := fpLoFast FP_ENUM_P (D (a + (m + 1))) rem1 sj1
        let lo1 := if ∀ u, m + 1 < u → u < b - a → x1 u = 0 then 0 else lo1_raw
        let hi1 := fpHiFast FP_ENUM_P (D (a + (m + 1))) rem1 sj1
        obtain ⟨s1b, r_fr1, hpc1b, hregs1b, hmem1b, hst1b, hcur1b, hlo1b, hhi1b, hnz1b, hsj1b, hrem1b, hxu1b, hbr1b, hbx1b⟩ :=
          run_en128_fresh_pair elay hm1_lt hab harith hR0_le hrem1_pos hrem1_eq hpc1 hregs1 hst1 hcur1 hnz1 hrem1_mem hx1_mem hbr1_mem hbx1_mem
        have hlo1_raw_le : lo1_raw ≤ lo1 := by
          dsimp only [lo1]; split_ifs with hz1
          · have hsj0 : sj1 = 0 := by
              dsimp only [sj1]; unfold fpSj
              exact Finset.sum_eq_zero fun t ht => by rw [Finset.mem_Ico] at ht; rw [hz1 t (by omega) ht.2, zero_mul]
            dsimp only [lo1_raw]; rw [hsj0]; exact fpLoFast_zero_le_zero FP_ENUM_P (D (a + (m + 1))) rem1
          · exact le_rfl
        have hlo1_le : lo1 ≤ hi1 := by
          dsimp only [lo1]; split_ifs with hz1
          · have hsj0 : sj1 = 0 := by
              dsimp only [sj1]; unfold fpSj
              exact Finset.sum_eq_zero fun t ht => by rw [Finset.mem_Ico] at ht; rw [hz1 t (by omega) ht.2, zero_mul]
            dsimp only [hi1]; rw [hsj0]; exact zero_le_fpHiFast_zero FP_ENUM_P (D (a + (m + 1))) rem1
          · exact fpLoFast_le_fpHiFast
        have hcard1_eq : (hi1 + 1 - lo1).toNat = (Finset.Icc lo1 hi1).card := by rw [Int.card_Icc]
        obtain ⟨sf1, bR1, bX1, r_lp1, hregsf1, hmem_lp1, hlt_f1, heq_f1, hbrf1, hbxf1, hbInv1, hble1, hmin_lp1⟩ :=
          run_en128_int_loop_gen elay childCost0 (LeadingPos (b - a)) hm1_lt hab hret harith hR0_le hrem1_pos hrem1_eq rfl
            (ih_dfs m (by omega) (by omega))
            (Finset.Icc lo1 hi1).card lo1 s1b bestRem1 bestX1 hlo1_raw_le (Int.le_add_one hlo1_le) hcard1_eq
            hbest1 hpc1b hregs1b hst1b hcur1b hlo1b hhi1b hnz1b hsj1b hrem1b hxu1b hbr1b hbx1b
        refine ⟨sf1, bR1, bX1, r_fr1.thenDo r_lp1, hregsf1, hmem1b.trans hmem_lp1, hlt_f1, heq_f1, hbrf1, hbxf1, hbInv1, hble1, ?_⟩
        intro y hy_u hy_lp hy_tree
        have hterm_lt1 : fpTerm FP_ENUM_P (D (a + (m + 1))) sj1 (y (m + 1)) < rem1 := by
          have htail_le := fpTailRho_le_fpRho128 (P := FP_ENUM_P) (MU := MU) (D := D) (a := a) (s := m + 1) (q := b - a) (x := y) (fun l hl => harith.hD_pos hl)
          have htail_y : fpTailRho FP_ENUM_P MU D a (m + 1) (b - a) y =
              fpTerm FP_ENUM_P (D (a + (m + 1))) sj1 (y (m + 1)) + fpTailRho FP_ENUM_P MU D a (m + 2) (b - a) x1 := by
            rw [fpTailRho_succ128 hm1_lt, fpSj_congr_tail128 (fun u hu1 hu2 => hy_u u hu1 hu2),
              fpTailRho_congr128 (fun u hu1 hu2 => hy_u u (by omega) hu2)]
          linarith only [hrem1_eq, hy_tree, htail_le, htail_y]
        have hiv1 := fp_interval_sound_fast hP_ge128 hD1_ge hrem1_pos hterm_lt1
        have hlo1_y : lo1 ≤ y (m + 1) := by
          dsimp only [lo1]; split_ifs with hz1
          · rcases hy_lp with ⟨t, ht, hpos, htop⟩
            rcases lt_trichotomy t (m + 1) with hlt | rfl | hgt
            · rw [htop (m + 1) hlt hm1_lt]
            · omega
            · have := hy_u t hgt ht; have := hz1 t hgt ht; omega
          · exact hiv1.1
        exact hmin_lp1 y hy_u hlo1_y hiv1.2 hy_lp hy_tree
      obtain ⟨sf, bRem1, bX1, r_lp, hregsf, hmem_lp, hlt_f, heq_f, hbrf, hbxf, hbInv1, hble1, hmin_lp⟩ :=
        run_en128_int_loop_gen elay childCost1 (LeadingPos (b - a)) hrq hab hret harith hR0_le hrem_pos hrem_eq rfl
          hchild1_run
          (Finset.Icc lo_eff hi).card lo_eff s2 bestRem0 bestX0 hlo_le_eff (Int.le_add_one hlo_le_hi) hcard_eq
          hbest0 hpc2 hregs2 hst2 hcur2 hlo2 hhi2 hnz2 hsj2 hrem2 hxu2 hbr2 hbx2
      have hsum_le_edge := int_loop_cost_split_rm D a (b - a) (m + 1) childCost1 x_suf sj rem lo_eff hi hcard4
      -- Now split each `t1 ∈ S_pass` at level `m + 1`!
      have hD1_pos : 0 < D (a + (m + 1)) := harith.hD_pos (by omega)
      have hD1_R : (0 : ℝ) < (D (a + (m + 1)) : ℝ) := Int.cast_pos.mpr hD1_pos
      let x1_fn : ℤ → (Nat → Int) := fun t1 u => if u = m + 2 then t1 else x_suf u
      let rem1_fn : ℤ → Int := fun t1 => rem - fpTerm FP_ENUM_P (D (a + (m + 2))) sj t1
      let sj1_fn : ℤ → Int := fun t1 => fpSj MU a (m + 1) (b - a) (x1_fn t1)
      let S1_pass : ℤ → Finset ℤ := fun t1 =>
        let lo1 := fpLoFast FP_ENUM_P (D (a + (m + 1))) (rem1_fn t1) (sj1_fn t1)
        let hi1 := fpHiFast FP_ENUM_P (D (a + (m + 1))) (rem1_fn t1) (sj1_fn t1)
        (Finset.Icc lo1 hi1).filter (fun t0 => 1 ≤ rem1_fn t1 - fpTerm FP_ENUM_P (D (a + (m + 1))) (sj1_fn t1) t0)
      have hlevel1_split : ∀ t1 ∈ S_pass,
          cyEn128EdgeStep + childCost1 (x1_fn t1) (rem1_fn t1) ≤
            cyEn128Node (b - a) +
              ∑ t0 ∈ S1_pass t1,
                (cyEn128EdgeStep + childCost0 (fun u => if u = m + 1 then t0 else x1_fn t1 u)
                  (rem1_fn t1 - fpTerm FP_ENUM_P (D (a + (m + 1))) (sj1_fn t1) t0)) := by
        intro t1 ht1
        have hrem1_pos : 0 < rem1_fn t1 := (hchild_u t1 ht1).1
        have hrem1_lt : rem1_fn t1 < 2 ^ 14 * D (a + (m + 1)) := by
          have hnn := fpTailRho_nonneg (P := FP_ENUM_P) (MU := MU) (D := D) (a := a) (r := m + 2) (q := b - a) (fun l _ hl => harith.hD_pos hl) (x1_fn t1)
          have htm_nn := fpTerm_nonneg (P := FP_ENUM_P) (D_r := D (a + (m + 2))) (sj := sj) (xr := t1) hDr_pos
          have hrem1_le : rem1_fn t1 ≤ R0 := by
            have hnn2 := fpTailRho_nonneg (P := FP_ENUM_P) (MU := MU) (D := D) (a := a) (r := m + 3) (q := b - a) (fun l _ hl => harith.hD_pos hl) x_suf
            dsimp only [rem1_fn]; linarith
          linarith [harith.hrem0_ratio (m + 1) (by omega)]
        have hcard1 := fp_card_Icc_le_pass_add_four_fast (sj := sj1_fn t1) hP_ge128 (harith.hD_ge (m + 1) (by omega)) hrem1_pos hrem1_lt
        have hsp := int_loop_cost_split_rm D a (b - a) m childCost0 (x1_fn t1) (sj1_fn t1) (rem1_fn t1)
          (fpLoFast FP_ENUM_P (D (a + (m + 1))) (rem1_fn t1) (sj1_fn t1))
          (fpHiFast FP_ENUM_P (D (a + (m + 1))) (rem1_fn t1) (sj1_fn t1)) hcard1
        have hx1_not0 : ¬∀ u, m + 1 < u → u < b - a → x1_fn t1 u = 0 := fun h => by
          apply hzero; intro u hu1 hu2; have := h u (by omega) hu2; simp [x1_fn, show u ≠ m + 2 by omega] at this; exact this
        dsimp only [childCost1, S1_pass]
        rw [if_neg hx1_not0]
        linarith
      -- Sum `hlevel1_split` over `t1 ∈ S_pass`!
      have htot_nat :
          cyEn128Node (b - a) + ∑ t1 ∈ S_pass, (cyEn128EdgeStep + childCost1 (x1_fn t1) (rem1_fn t1)) ≤
            cyEn128Node (b - a) + S_pass.card * cyEn128Node (b - a) +
              ∑ t1 ∈ S_pass, ∑ t0 ∈ S1_pass t1,
                (cyEn128EdgeStep + childCost0 (fun u => if u = m + 1 then t0 else x1_fn t1 u)
                  (rem1_fn t1 - fpTerm FP_ENUM_P (D (a + (m + 1))) (sj1_fn t1) t0)) := by
        have h1 : ∑ t1 ∈ S_pass, (cyEn128EdgeStep + childCost1 (x1_fn t1) (rem1_fn t1)) ≤
            S_pass.card * cyEn128Node (b - a) +
              ∑ t1 ∈ S_pass, ∑ t0 ∈ S1_pass t1,
                (cyEn128EdgeStep + childCost0 (fun u => if u = m + 1 then t0 else x1_fn t1 u)
                  (rem1_fn t1 - fpTerm FP_ENUM_P (D (a + (m + 1))) (sj1_fn t1) t0)) := by
          calc _ ≤ ∑ t1 ∈ S_pass, (cyEn128Node (b - a) +
                ∑ t0 ∈ S1_pass t1,
                  (cyEn128EdgeStep + childCost0 (fun u => if u = m + 1 then t0 else x1_fn t1 u)
                    (rem1_fn t1 - fpTerm FP_ENUM_P (D (a + (m + 1))) (sj1_fn t1) t0))) :=
                Finset.sum_le_sum hlevel1_split
            _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        rw [Nat.add_assoc]
        exact Nat.add_le_add_left h1 (cyEn128Node (b - a))
      -- Bound `S_pass.card` by `exp(lam * u_hi) * fZ (m + 2)` via 1D `theta3`!
      have hSpass_card_le : (S_pass.card : ℝ) ≤ Real.exp (lam * u_hi) * ch.fZ (m + 2) := by
        have h1 : (S_pass.card : ℝ) ≤
            ∑ t1 ∈ S_pass, Real.exp (lam * u_hi - (ch.c * ((D (a + (m + 2)) : ℝ) / R_ref)) * ((t1 : ℝ) + sh) ^ 2) := by
          have hcs : (S_pass.card : ℝ) = ∑ _t ∈ S_pass, (1 : ℝ) := by simp
          rw [hcs]
          refine Finset.sum_le_sum fun t1 ht1 => ?_
          have h1u := (hchild_u t1 ht1).2
          have hpad_pos : 0 < fpPadRem FP_ENUM_P D a (m + 2) (rem1_fn t1) :=
            lt_of_lt_of_le (Int.cast_pos.mpr (hchild_u t1 ht1).1) (fpPadRem_ge_rem (fun l hl => harith.hD_pos (by omega)))
          have hnn : 0 ≤ lam * (fpPadRem FP_ENUM_P D a (m + 2) (rem1_fn t1) / Rtop) :=
            mul_nonneg hlam_pos.le (div_pos hpad_pos hRtop_pos').le
          exact Real.one_le_exp (le_trans hnn h1u)
        have h2 : ∑ t1 ∈ S_pass, Real.exp (lam * u_hi - (ch.c * ((D (a + (m + 2)) : ℝ) / R_ref)) * ((t1 : ℝ) + sh) ^ 2) =
            Real.exp (lam * u_hi) * ∑ t1 ∈ S_pass, Real.exp (-(ch.c * ((D (a + (m + 2)) : ℝ) / R_ref)) * ((t1 : ℝ) + sh) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t1 _ => ?_
          rw [← Real.exp_add, sub_eq_add_neg, neg_mul]
        have h3 := finset_sum_exp_neg_sq_le_theta3 (mul_pos ch.hc_pos (div_pos hDr_R hRref_pos)) sh S_pass
        have h4 := h3.trans (ch.hfZ (m + 2) hrq)
        have h5 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (lam * u_hi)).le
        linarith only [h1, h2, h5]
      -- Bound the double sum over `(t1, t0)` via **Exact 2D Sharp Reverse Minkowski (`ExactD2.exact_rm_d2`)**!
      let mu_adj : ℝ := (MU (a + (m + 2)) (a + (m + 1)) : ℝ) / P2R
      let xi0 : ℝ := ((∑ u ∈ Finset.Ico (m + 3) (b - a), x_suf u * MU (a + u) (a + (m + 1)) : Int) : ℝ) / P2R
      have hsj1_split : ∀ t1 : ℤ, (sj1_fn t1 : ℝ) / P2R = mu_adj * (t1 : ℝ) + xi0 := by
        intro t1
        dsimp only [sj1_fn, x1_fn, mu_adj, xi0]
        rw [fpSj_update_succ MU a m (b - a) hrq x_suf t1]
        push_cast; ring
      have hdouble_term : ∀ t1 ∈ S_pass, ∀ t0 ∈ S1_pass t1,
          ((cyEn128EdgeStep + childCost0 (fun u => if u = m + 1 then t0 else x1_fn t1 u)
              (rem1_fn t1 - fpTerm FP_ENUM_P (D (a + (m + 1))) (sj1_fn t1) t0) : Nat) : ℝ) ≤
            (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * rmChernoffHR ch.fZ ch.fPair ch.usePair (m + 1) *
              Real.exp (-ch.c * ((D (a + (m + 1)) : ℝ) * ((t0 : ℝ) + mu_adj * (t1 : ℝ) + xi0) ^ 2 +
                                 (D (a + (m + 2)) : ℝ) * ((t1 : ℝ) + sh) ^ 2) / R_ref) := by
        intro t1 ht1 t0 ht0
        have hrem0_pos : 0 < rem1_fn t1 - fpTerm FP_ENUM_P (D (a + (m + 1))) (sj1_fn t1) t0 :=
          lt_of_lt_of_le Int.zero_lt_one (Finset.mem_filter.mp ht0).2
        have hle_w := fp128RMCost_add_edge_le (R0 := R0) (ch := ch) (r := m)
          (x_suf := fun u => if u = m + 1 then t0 else x1_fn t1 u)
          (fun l hl => harith.hD_pos hl) hRref_pos hRtop (by omega) hrem0_pos
        have hnot0 : ¬∀ u, m < u → u < b - a → (if u = m + 1 then t0 else x1_fn t1 u) = 0 := fun h => by
          apply hzero; intro u hu1 hu2
          have := h u (by omega) hu2
          simp [x1_fn, show u ≠ m + 1 by omega, show u ≠ m + 2 by omega] at this
          exact this
        have hst0 := fpPadRem_u_step_rm (P := FP_ENUM_P) (D := D) (a := a) (r := m + 1) (Rtop := Rtop)
          (rem := rem1_fn t1) (sj := sj1_fn t1) (xr := t0) hRtop_pos' hD1_pos
        have hmul0 := mul_le_mul_of_nonneg_left hst0 hlam_pos.le
        have h1u := (hchild_u t1 ht1).2
        have hstep_comb :
            lam * (fpPadRem FP_ENUM_P D a (m + 1) (rem1_fn t1 - fpTerm FP_ENUM_P (D (a + (m + 1))) (sj1_fn t1) t0) / Rtop) ≤
            lam * u_hi + (-ch.c * ((D (a + (m + 1)) : ℝ) * ((t0 : ℝ) + mu_adj * (t1 : ℝ) + xi0) ^ 2 +
                                   (D (a + (m + 2)) : ℝ) * ((t1 : ℝ) + sh) ^ 2) / R_ref) := by
          have hsj_eq : (sj1_fn t1 : ℝ) / (2 : ℝ) ^ FP_ENUM_P = mu_adj * (t1 : ℝ) + xi0 := by
            rw [← hP2R_eq]; exact hsj1_split t1
          rw [hsj_eq] at hmul0
          have hlam_term0 : lam * (((t0 : ℝ) + (mu_adj * (t1 : ℝ) + xi0)) ^ 2 * (D (a + (m + 1)) : ℝ) / Rtop) =
              ch.c * ((D (a + (m + 1)) : ℝ) * ((t0 : ℝ) + mu_adj * (t1 : ℝ) + xi0) ^ 2) / R_ref := by
            rw [hlam_eq]; field_simp [hRtop_pos'.ne', hRref_pos.ne']; ring
          have hmul0' : lam * (fpPadRem FP_ENUM_P D a (m + 1) (rem1_fn t1 - fpTerm FP_ENUM_P (D (a + (m + 1))) (sj1_fn t1) t0) / Rtop) ≤
              lam * (fpPadRem FP_ENUM_P D a (m + 2) (rem1_fn t1) / Rtop) -
              ch.c * ((D (a + (m + 1)) : ℝ) * ((t0 : ℝ) + mu_adj * (t1 : ℝ) + xi0) ^ 2) / R_ref := by
            linarith only [hmul0, hlam_term0, show lam * (fpPadRem FP_ENUM_P D a (m + 2) (rem1_fn t1) / Rtop -
              ((t0 : ℝ) + (mu_adj * (t1 : ℝ) + xi0)) ^ 2 * (D (a + (m + 1)) : ℝ) / Rtop) =
              lam * (fpPadRem FP_ENUM_P D a (m + 2) (rem1_fn t1) / Rtop) -
              lam * (((t0 : ℝ) + (mu_adj * (t1 : ℝ) + xi0)) ^ 2 * (D (a + (m + 1)) : ℝ) / Rtop) by ring]
          have hcomb_alg :
              lam * u_hi - ch.c * ((D (a + (m + 2)) : ℝ) / R_ref) * ((t1 : ℝ) + sh) ^ 2 -
                ch.c * ((D (a + (m + 1)) : ℝ) * ((t0 : ℝ) + mu_adj * (t1 : ℝ) + xi0) ^ 2) / R_ref =
              lam * u_hi + (-ch.c * ((D (a + (m + 1)) : ℝ) * ((t0 : ℝ) + mu_adj * (t1 : ℝ) + xi0) ^ 2 +
                                     (D (a + (m + 2)) : ℝ) * ((t1 : ℝ) + sh) ^ 2) / R_ref) := by ring
          linarith only [hmul0', h1u, hcomb_alg]
        have hexp_le := Real.exp_le_exp.mpr hstep_comb
        rw [Real.exp_add] at hexp_le
        unfold fp128RMWeight at hle_w
        rw [ite_eq_right hnot0, ← hRtop_eq, ← hlam_eq] at hle_w
        have hH_nn := le_trans zero_le_one (rmChernoffHR_ge_one ch.fZ ch.fPair ch.usePair ch.hfZ_nn ch.hfPair_nn (m + 1))
        have hmul_w := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg (cyEn128Node (b - a)))) hH_nn
        have hrew : (cyEn128Node (b - a) : ℝ) * (Real.exp (lam * u_hi) *
              Real.exp (-ch.c * ((D (a + (m + 1)) : ℝ) * ((t0 : ℝ) + mu_adj * (t1 : ℝ) + xi0) ^ 2 +
                                 (D (a + (m + 2)) : ℝ) * ((t1 : ℝ) + sh) ^ 2) / R_ref)) *
              rmChernoffHR ch.fZ ch.fPair ch.usePair (m + 1) =
            (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * rmChernoffHR ch.fZ ch.fPair ch.usePair (m + 1) *
              Real.exp (-ch.c * ((D (a + (m + 1)) : ℝ) * ((t0 : ℝ) + mu_adj * (t1 : ℝ) + xi0) ^ 2 +
                                 (D (a + (m + 2)) : ℝ) * ((t1 : ℝ) + sh) ^ 2) / R_ref) := by ring
        linarith only [hle_w, hmul_w, hrew]
      -- Flatten double sum into `S_pair : Finset (ℤ × ℤ)` and apply `lll_pair_finset_sum_le_uncond`!
      let S_pair : Finset (ℤ × ℤ) := S_pass.biUnion (fun t1 => (S1_pass t1).image (fun t0 => (t0, t1)))
      have hflat :
          (∑ t1 ∈ S_pass, ∑ t0 ∈ S1_pass t1,
            Real.exp (-ch.c * ((D (a + (m + 1)) : ℝ) * ((t0 : ℝ) + mu_adj * (t1 : ℝ) + xi0) ^ 2 +
                               (D (a + (m + 2)) : ℝ) * ((t1 : ℝ) + sh) ^ 2) / R_ref)) =
          ∑ p ∈ S_pair,
            Real.exp (-ch.c * ((D (a + (m + 1)) : ℝ) * ((p.1 : ℝ) + mu_adj * (p.2 : ℝ) + xi0) ^ 2 +
                               (D (a + (m + 2)) : ℝ) * ((p.2 : ℝ) + sh) ^ 2) / R_ref) := by
        dsimp only [S_pair]
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun t1 _ => ?_
          rw [Finset.sum_image]
          intro x _ y _ hxy; exact (Prod.mk.inj hxy).1
        · intro t1 _ t2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨_, _, hEq⟩
          exact hne (Prod.mk.inj hEq).2.symm
      have hrm_pair_sum :
          (∑ p ∈ S_pair,
            Real.exp (-ch.c * ((D (a + (m + 1)) : ℝ) * ((p.1 : ℝ) + mu_adj * (p.2 : ℝ) + xi0) ^ 2 +
                               (D (a + (m + 2)) : ℝ) * ((p.2 : ℝ) + sh) ^ 2) / R_ref)) ≤
          ch.fPair (m + 1) := by
        have hmu_b : |mu_adj| ≤ 502 / 1000 := by
          dsimp only [mu_adj]; rw [hP2R_eq]
          simpa only [Nat.add_assoc] using hlll2.hmu_adj (m + 1) hrq
        have hlov_b : (945 / 1000 : ℝ) * (D (a + (m + 1)) : ℝ) ≤
            mu_adj ^ 2 * (D (a + (m + 1)) : ℝ) + (D (a + (m + 2)) : ℝ) := by
          dsimp only [mu_adj]; rw [hP2R_eq]
          simpa only [Nat.add_assoc] using hlll2.hlov_adj (m + 1) hrq
        have halp_b : (D (a + (m + 1)) : ℝ) ≤ (144 / 100 : ℝ) * (D (a + (m + 2)) : ℝ) := by
          simpa only [Nat.add_assoc] using hlll2.halpha_adj (m + 1) hrq
        have hrm_u := lll_pair_finset_sum_le_uncond
          (D0 := (D (a + (m + 1)) : ℝ)) (D1 := (D (a + (m + 2)) : ℝ)) (μ := mu_adj)
          (c := ch.c) (R_ref := R_ref)
          (g0 := (D (a + (m + 1)) : ℝ) / R_ref) (g1 := (D (a + (m + 2)) : ℝ) / R_ref)
          (ξ0 := xi0) (ξ1 := sh)
          (by rw [div_mul_cancel₀ _ hRref_pos.ne'])
          (by rw [div_mul_cancel₀ _ hRref_pos.ne'])
          (div_pos hD1_R hRref_pos) (div_pos hDr_R hRref_pos) ch.hc_pos hRref_pos
          hmu_b hlov_b halp_b S_pair
        exact hrm_u.trans (ch.hfPair (m + 1) hrq huse)
      have hdouble_real :
          ((∑ t1 ∈ S_pass, ∑ t0 ∈ S1_pass t1,
              (cyEn128EdgeStep + childCost0 (fun u => if u = m + 1 then t0 else x1_fn t1 u)
                (rem1_fn t1 - fpTerm FP_ENUM_P (D (a + (m + 1))) (sj1_fn t1) t0)) : Nat) : ℝ) ≤
            (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * rmChernoffHR ch.fZ ch.fPair ch.usePair (m + 1) *
              ch.fPair (m + 1) := by
        rw [Nat.cast_sum]
        have h1 : (∑ t1 ∈ S_pass, ((∑ t0 ∈ S1_pass t1,
              (cyEn128EdgeStep + childCost0 (fun u => if u = m + 1 then t0 else x1_fn t1 u)
                (rem1_fn t1 - fpTerm FP_ENUM_P (D (a + (m + 1))) (sj1_fn t1) t0)) : Nat) : ℝ)) ≤
            ∑ t1 ∈ S_pass, ∑ t0 ∈ S1_pass t1,
              ((cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * rmChernoffHR ch.fZ ch.fPair ch.usePair (m + 1) *
                Real.exp (-ch.c * ((D (a + (m + 1)) : ℝ) * ((t0 : ℝ) + mu_adj * (t1 : ℝ) + xi0) ^ 2 +
                                   (D (a + (m + 2)) : ℝ) * ((t1 : ℝ) + sh) ^ 2) / R_ref)) :=
          Finset.sum_le_sum fun t1 ht1 => by
            rw [Nat.cast_sum]; exact Finset.sum_le_sum fun t0 ht0 => hdouble_term t1 ht1 t0 ht0
        have h2 : (∑ t1 ∈ S_pass, ∑ t0 ∈ S1_pass t1,
              ((cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * rmChernoffHR ch.fZ ch.fPair ch.usePair (m + 1) *
                Real.exp (-ch.c * ((D (a + (m + 1)) : ℝ) * ((t0 : ℝ) + mu_adj * (t1 : ℝ) + xi0) ^ 2 +
                                   (D (a + (m + 2)) : ℝ) * ((t1 : ℝ) + sh) ^ 2) / R_ref))) =
            (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * rmChernoffHR ch.fZ ch.fPair ch.usePair (m + 1) *
              (∑ t1 ∈ S_pass, ∑ t0 ∈ S1_pass t1,
                Real.exp (-ch.c * ((D (a + (m + 1)) : ℝ) * ((t0 : ℝ) + mu_adj * (t1 : ℝ) + xi0) ^ 2 +
                                   (D (a + (m + 2)) : ℝ) * ((t1 : ℝ) + sh) ^ 2) / R_ref)) := by
          simp_rw [← Finset.mul_sum]
        rw [h2, hflat] at h1
        have hcoeff_nn : 0 ≤ (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * rmChernoffHR ch.fZ ch.fPair ch.usePair (m + 1) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
            (le_trans zero_le_one (rmChernoffHR_ge_one ch.fZ ch.fPair ch.usePair ch.hfZ_nn ch.hfPair_nn (m + 1)))
        exact h1.trans (mul_le_mul_of_nonneg_left hrm_pair_sum hcoeff_nn)
      have hweight_tot :
          ((cyEn128Node (b - a) + ∑ t1 ∈ S_pass, (cyEn128EdgeStep + childCost1 (x1_fn t1) (rem1_fn t1)) : Nat) : ℝ) ≤
            fp128RMWeight D a (b - a) R0 R_ref ch (m + 2) x_suf rem := by
        have htotR : ((cyEn128Node (b - a) + ∑ t1 ∈ S_pass, (cyEn128EdgeStep + childCost1 (x1_fn t1) (rem1_fn t1)) : Nat) : ℝ) ≤
            (cyEn128Node (b - a) : ℝ) + (S_pass.card : ℝ) * (cyEn128Node (b - a) : ℝ) +
              ((∑ t1 ∈ S_pass, ∑ t0 ∈ S1_pass t1,
                (cyEn128EdgeStep + childCost0 (fun u => if u = m + 1 then t0 else x1_fn t1 u)
                  (rem1_fn t1 - fpTerm FP_ENUM_P (D (a + (m + 1))) (sj1_fn t1) t0)) : Nat) : ℝ) := by
          have hc : ((cyEn128Node (b - a) + ∑ t1 ∈ S_pass, (cyEn128EdgeStep + childCost1 (x1_fn t1) (rem1_fn t1)) : Nat) : ℝ) ≤
              ((cyEn128Node (b - a) + S_pass.card * cyEn128Node (b - a) +
                ∑ t1 ∈ S_pass, ∑ t0 ∈ S1_pass t1,
                  (cyEn128EdgeStep + childCost0 (fun u => if u = m + 1 then t0 else x1_fn t1 u)
                    (rem1_fn t1 - fpTerm FP_ENUM_P (D (a + (m + 1))) (sj1_fn t1) t0)) : Nat) : ℝ) := by exact_mod_cast htot_nat
          simpa only [Nat.cast_add, Nat.cast_mul] using hc
        unfold fp128RMWeight
        rw [ite_eq_right hzero, ← hRtop_eq, ← hlam_eq, ← huhi_eq]
        simp only [rmChernoffHR, huse, ↓reduceIte]
        have hm1 := mul_le_mul_of_nonneg_left hexp_ge1 (Nat.cast_nonneg (cyEn128Node (b - a)) : (0 : ℝ) ≤ _)
        have hm2 := mul_le_mul_of_nonneg_right hSpass_card_le (Nat.cast_nonneg (cyEn128Node (b - a)) : (0 : ℝ) ≤ _)
        have hrew : (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) *
              (1 + ch.fZ (m + 2) + ch.fPair (m + 1) * rmChernoffHR ch.fZ ch.fPair ch.usePair (m + 1)) =
            (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) +
            Real.exp (lam * u_hi) * ch.fZ (m + 2) * (cyEn128Node (b - a) : ℝ) +
            (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * rmChernoffHR ch.fZ ch.fPair ch.usePair (m + 1) *
              ch.fPair (m + 1) := by ring
        linarith only [htotR, hdouble_real, hm1, hm2, hrew]
      have hcy_le : cyEn128Fresh (b - a) + ((∑ t ∈ Finset.Icc lo_eff hi, int128IterCostGen D a (m + 1) childCost1 x_suf sj rem t) + cyEn128TailUp) ≤
          fp128RMCost D a (b - a) R0 R_ref ch (m + 2) x_suf rem :=
        Nat.le_sub_of_add_le (le_trans hsum_le_edge (Nat.le_floor hweight_tot))
      refine ⟨sf, bRem1, bX1, (r_fr.thenDo r_lp).mono hcy_le hcy_le, hregsf, hmem2.trans hmem_lp, hlt_f, heq_f, hbrf, hbxf, hbInv1, hble1, ?_⟩
      intro y hy_u hy_lp hy_tree
      have hterm_lt : fpTerm FP_ENUM_P (D (a + (m + 2))) sj (y (m + 2)) < rem := by
        have htail_le := fpTailRho_le_fpRho128 (P := FP_ENUM_P) (MU := MU) (D := D) (a := a) (s := m + 2) (q := b - a) (x := y) (fun l hl => harith.hD_pos hl)
        have htail_y : fpTailRho FP_ENUM_P MU D a (m + 2) (b - a) y =
            fpTerm FP_ENUM_P (D (a + (m + 2))) sj (y (m + 2)) + fpTailRho FP_ENUM_P MU D a (m + 3) (b - a) x_suf := by
          rw [fpTailRho_succ128 hrq, fpSj_congr_tail128 (fun u hu1 hu2 => hy_u u hu1 hu2),
            fpTailRho_congr128 (fun u hu1 hu2 => hy_u u (by omega) hu2)]
        linarith only [hrem_eq, hy_tree, htail_le, htail_y]
      have hiv := fp_interval_sound_fast hP_ge128 hDr_ge hrem_pos hterm_lt
      exact hmin_lp y hy_u (by rw [hlo_eff_eq]; exact hiv.1) hiv.2 hy_lp hy_tree
    · -- === 1-LEVEL BRANCH (zero suffix, or `j = 0`, or `usePair j = false`) ===
      let childCost : (Nat → Int) → Int → Nat := fun x_c remc => fp128RMCost D a (b - a) R0 R_ref ch j x_c remc
      obtain ⟨sf, bRem1, bX1, r_lp, hregsf, hmem_lp, hlt_f, heq_f, hbrf, hbxf, hbInv1, hble1, hmin_lp⟩ :=
        run_en128_int_loop_gen elay childCost (LeadingPos (b - a)) hrq hab hret harith hR0_le hrem_pos hrem_eq rfl
          (ih_dfs j (Nat.lt_succ_self j) (by omega))
          (Finset.Icc lo_eff hi).card lo_eff s2 bestRem0 bestX0 hlo_le_eff (Int.le_add_one hlo_le_hi) hcard_eq
          hbest0 hpc2 hregs2 hst2 hcur2 hlo2 hhi2 hnz2 hsj2 hrem2 hxu2 hbr2 hbx2
      have hsum_le_edge := int_loop_cost_split_rm D a (b - a) j childCost x_suf sj rem lo_eff hi hcard4
      have hweight_tot : ((cyEn128Node (b - a) + ∑ t ∈ S_pass, (cyEn128EdgeStep + childCost (fun u => if u = j + 1 then t else x_suf u)
            (rem - fpTerm FP_ENUM_P (D (a + (j + 1))) sj t)) : Nat) : ℝ) ≤
          fp128RMWeight D a (b - a) R0 R_ref ch (j + 1) x_suf rem := by
        have hsum_real : ((∑ t ∈ S_pass, (cyEn128EdgeStep + childCost (fun u => if u = j + 1 then t else x_suf u)
              (rem - fpTerm FP_ENUM_P (D (a + (j + 1))) sj t)) : Nat) : ℝ) ≤
            ∑ t ∈ S_pass, fp128RMWeight D a (b - a) R0 R_ref ch j (fun u => if u = j + 1 then t else x_suf u)
              (rem - fpTerm FP_ENUM_P (D (a + (j + 1))) sj t) := by
          rw [Nat.cast_sum]; refine Finset.sum_le_sum fun t ht => ?_; dsimp only [childCost]
          exact fp128RMCost_add_edge_le (R0 := R0) (ch := ch) (fun l hl => harith.hD_pos hl) hRref_pos hRtop (by omega) (hchild_u t ht).1
        rw [Nat.cast_add]
        by_cases hzero : ∀ u, j + 1 < u → u < b - a → x_suf u = 0
        · have hsj0 : sj = 0 := by
            dsimp only [sj]; unfold fpSj
            exact Finset.sum_eq_zero fun t ht => by rw [Finset.mem_Ico] at ht; rw [hzero t (by omega) ht.2, zero_mul]
          have hsh0 : sh = 0 := by rw [hsh_eq, hsj0]; simp
          have hSpass_nn : ∀ t ∈ S_pass, 0 ≤ t := fun t ht => by
            have hmem := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
            dsimp only [lo_eff] at hmem; rw [if_pos hzero] at hmem; exact hmem
          have hsum_split0 :
              ∑ t ∈ S_pass, fp128RMWeight D a (b - a) R0 R_ref ch j (fun u => if u = j + 1 then t else x_suf u)
                (rem - fpTerm FP_ENUM_P (D (a + (j + 1))) sj t) ≤
              (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * rmChernoffSR ch.fZ ch.fP ch.fPair ch.usePair j +
              (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * rmChernoffHR ch.fZ ch.fPair ch.usePair (j + 1) * ch.fP (j + 1) := by
            have h0_term : ∀ t ∈ S_pass, t = 0 →
                fp128RMWeight D a (b - a) R0 R_ref ch j (fun u => if u = j + 1 then t else x_suf u)
                  (rem - fpTerm FP_ENUM_P (D (a + (j + 1))) sj t) ≤
                (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * rmChernoffSR ch.fZ ch.fP ch.fPair ch.usePair j := by
              intro t ht ht0; subst ht0
              have hall0 : ∀ u, j < u → u < b - a → (if u = j + 1 then (0 : Int) else x_suf u) = 0 := fun u hu1 hu2 => by
                by_cases heq : u = j + 1
                · simp [heq]
                · simp [heq, hzero u (by omega) hu2]
              unfold fp128RMWeight; rw [ite_eq_left hall0, ← hRtop_eq, ← hlam_eq]
              have hu_le : lam * (fpPadRem FP_ENUM_P D a (j + 1) (rem - fpTerm FP_ENUM_P (D (a + (j + 1))) sj 0) / Rtop) ≤ lam * u_hi := by
                have h1 := (hchild_u 0 ht).2; rw [hsh0, Int.cast_zero, zero_add, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at h1; exact h1
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu_le) (Nat.cast_nonneg _))
                (le_trans zero_le_one (rmChernoffSR_ge_one ch.fZ ch.fP ch.fPair ch.usePair ch.hfZ_nn ch.hfP_nn ch.hfPair_nn j))
            have hnz_term : ∀ t ∈ S_pass.erase 0,
                fp128RMWeight D a (b - a) R0 R_ref ch j (fun u => if u = j + 1 then t else x_suf u)
                  (rem - fpTerm FP_ENUM_P (D (a + (j + 1))) sj t) ≤
                (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * rmChernoffHR ch.fZ ch.fPair ch.usePair (j + 1) *
                  Real.exp (-(ch.c * ((D (a + (j + 1)) : ℝ) / R_ref)) * (t : ℝ) ^ 2) := by
              intro t ht
              have ht_ne : t ≠ 0 := (Finset.mem_erase.mp ht).1
              have ht_in : t ∈ S_pass := (Finset.mem_erase.mp ht).2
              have hnot0 : ¬∀ u, j < u → u < b - a → (if u = j + 1 then t else x_suf u) = 0 := fun h => by
                have := h (j + 1) (Nat.lt_succ_self j) hrq; simp [ht_ne] at this
              unfold fp128RMWeight; rw [ite_eq_right hnot0, ← hRtop_eq, ← hlam_eq]
              have h1 := (hchild_u t ht_in).2; rw [hsh0, add_zero] at h1
              have hexp_le := Real.exp_le_exp.mpr h1
              rw [Real.exp_sub, div_eq_mul_inv (Real.exp (lam * u_hi)), ← Real.exp_neg] at hexp_le
              have hmul2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg (cyEn128Node (b - a))))
                (le_trans zero_le_one (rmChernoffHR_ge_one ch.fZ ch.fPair ch.usePair ch.hfZ_nn ch.hfPair_nn (j + 1)))
              have hrew : (cyEn128Node (b - a) : ℝ) * (Real.exp (lam * u_hi) *
                    Real.exp (-(ch.c * ((D (a + (j + 1)) : ℝ) / R_ref) * (t : ℝ) ^ 2))) * rmChernoffHR ch.fZ ch.fPair ch.usePair (j + 1) =
                  (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * rmChernoffHR ch.fZ ch.fPair ch.usePair (j + 1) *
                    Real.exp (-(ch.c * ((D (a + (j + 1)) : ℝ) / R_ref)) * (t : ℝ) ^ 2) := by
                rw [show -(ch.c * ((D (a + (j + 1)) : ℝ) / R_ref) * (t : ℝ) ^ 2) =
                      -(ch.c * ((D (a + (j + 1)) : ℝ) / R_ref)) * (t : ℝ) ^ 2 by ring]; ring
              linarith only [hmul2, hrew]
            have hnz_sum : ∑ t ∈ S_pass.erase 0,
                fp128RMWeight D a (b - a) R0 R_ref ch j (fun u => if u = j + 1 then t else x_suf u)
                  (rem - fpTerm FP_ENUM_P (D (a + (j + 1))) sj t) ≤
                (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * rmChernoffHR ch.fZ ch.fPair ch.usePair (j + 1) * ch.fP (j + 1) := by
              have h1 := Finset.sum_le_sum hnz_term; rw [← Finset.mul_sum] at h1
              have h2 := finset_sum_nonneg_ne_zero_exp_neg_sq_le_fP128 (mul_pos ch.hc_pos (div_pos hDr_R hRref_pos)) S_pass hSpass_nn
              have h3 : (theta3 (ch.c * ((D (a + (j + 1)) : ℝ) / R_ref)) - 1) / 2 ≤ ch.fP (j + 1) := ch.hfP (j + 1) hrq
              exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3)
                (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
                  (le_trans zero_le_one (rmChernoffHR_ge_one ch.fZ ch.fPair ch.usePair ch.hfZ_nn ch.hfPair_nn (j + 1)))))
            by_cases h0m : (0 : ℤ) ∈ S_pass
            · rw [← Finset.add_sum_erase _ _ h0m]; linarith only [h0_term 0 h0m rfl, hnz_sum]
            · rw [← Finset.erase_eq_of_notMem h0m]
              have hS_nn : 0 ≤ (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * rmChernoffSR ch.fZ ch.fP ch.fPair ch.usePair j :=
                mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
                  (le_trans zero_le_one (rmChernoffSR_ge_one ch.fZ ch.fP ch.fPair ch.usePair ch.hfZ_nn ch.hfP_nn ch.hfPair_nn j))
              linarith only [hnz_sum, hS_nn]
          unfold fp128RMWeight; rw [ite_eq_left hzero, ← hRtop_eq, ← hlam_eq, ← huhi_eq]; simp only [rmChernoffSR]
          have hN_nn : (0 : ℝ) ≤ (cyEn128Node (b - a) : ℝ) := Nat.cast_nonneg _
          have hm1 := mul_le_mul_of_nonneg_left hexp_ge1 hN_nn
          have hrew : (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) *
                (1 + rmChernoffSR ch.fZ ch.fP ch.fPair ch.usePair j + ch.fP (j + 1) * rmChernoffHR ch.fZ ch.fPair ch.usePair (j + 1)) =
              (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) +
              (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * rmChernoffSR ch.fZ ch.fP ch.fPair ch.usePair j +
              (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * rmChernoffHR ch.fZ ch.fPair ch.usePair (j + 1) * ch.fP (j + 1) := by ring
          linarith only [hsum_real, hsum_split0, hm1, hrew]
        · have hnz_all : ∀ t ∈ S_pass,
              fp128RMWeight D a (b - a) R0 R_ref ch j (fun u => if u = j + 1 then t else x_suf u)
                (rem - fpTerm FP_ENUM_P (D (a + (j + 1))) sj t) ≤
              (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * rmChernoffHR ch.fZ ch.fPair ch.usePair (j + 1) *
                Real.exp (-(ch.c * ((D (a + (j + 1)) : ℝ) / R_ref)) * ((t : ℝ) + sh) ^ 2) := by
            intro t ht
            have hnot0 : ¬∀ u, j < u → u < b - a → (if u = j + 1 then t else x_suf u) = 0 := fun h => by
              apply hzero; intro u hu1 hu2; have := h u (by omega) hu2; simp [show u ≠ j + 1 by omega] at this; exact this
            unfold fp128RMWeight; rw [ite_eq_right hnot0, ← hRtop_eq, ← hlam_eq]
            have hexp_le := Real.exp_le_exp.mpr (hchild_u t ht).2
            rw [Real.exp_sub, div_eq_mul_inv (Real.exp (lam * u_hi)), ← Real.exp_neg] at hexp_le
            have hmul2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg (cyEn128Node (b - a))))
              (le_trans zero_le_one (rmChernoffHR_ge_one ch.fZ ch.fPair ch.usePair ch.hfZ_nn ch.hfPair_nn (j + 1)))
            have hrew : (cyEn128Node (b - a) : ℝ) * (Real.exp (lam * u_hi) *
                  Real.exp (-(ch.c * ((D (a + (j + 1)) : ℝ) / R_ref) * ((t : ℝ) + sh) ^ 2))) * rmChernoffHR ch.fZ ch.fPair ch.usePair (j + 1) =
                (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * rmChernoffHR ch.fZ ch.fPair ch.usePair (j + 1) *
                  Real.exp (-(ch.c * ((D (a + (j + 1)) : ℝ) / R_ref)) * ((t : ℝ) + sh) ^ 2) := by
              rw [show -(ch.c * ((D (a + (j + 1)) : ℝ) / R_ref) * ((t : ℝ) + sh) ^ 2) =
                    -(ch.c * ((D (a + (j + 1)) : ℝ) / R_ref)) * ((t : ℝ) + sh) ^ 2 by ring]; ring
            linarith only [hmul2, hrew]
          have hsum_nz : ∑ t ∈ S_pass,
              fp128RMWeight D a (b - a) R0 R_ref ch j (fun u => if u = j + 1 then t else x_suf u)
                (rem - fpTerm FP_ENUM_P (D (a + (j + 1))) sj t) ≤
              (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * rmChernoffHR ch.fZ ch.fPair ch.usePair (j + 1) * ch.fZ (j + 1) := by
            have h1 := Finset.sum_le_sum hnz_all; rw [← Finset.mul_sum] at h1
            have h2 := finset_sum_exp_neg_sq_le_theta3 (mul_pos ch.hc_pos (div_pos hDr_R hRref_pos)) sh S_pass
            exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (ch.hfZ (j + 1) hrq))
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
                (le_trans zero_le_one (rmChernoffHR_ge_one ch.fZ ch.fPair ch.usePair ch.hfZ_nn ch.hfPair_nn (j + 1)))))
          have hHR_step : rmChernoffHR ch.fZ ch.fPair ch.usePair (j + 2) =
              1 + ch.fZ (j + 1) * rmChernoffHR ch.fZ ch.fPair ch.usePair (j + 1) := by
            cases j with
            | zero => simp [rmChernoffHR]
            | succ m =>
              have huse_f : ch.usePair (m + 1) = false := by
                cases h : ch.usePair (m + 1)
                · rfl
                · exfalso; exact hpair_br ⟨hzero, by omega, h⟩
              simp [rmChernoffHR, huse_f]
          unfold fp128RMWeight; rw [ite_eq_right hzero, ← hRtop_eq, ← hlam_eq, ← huhi_eq, hHR_step]
          have hm1 := mul_le_mul_of_nonneg_left hexp_ge1 (Nat.cast_nonneg (cyEn128Node (b - a)) : (0 : ℝ) ≤ _)
          have hrew : (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * (1 + ch.fZ (j + 1) * rmChernoffHR ch.fZ ch.fPair ch.usePair (j + 1)) =
              (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) +
              (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * rmChernoffHR ch.fZ ch.fPair ch.usePair (j + 1) * ch.fZ (j + 1) := by ring
          linarith only [hsum_real, hsum_nz, hm1, hrew]
      have hcy_le : cyEn128Fresh (b - a) + ((∑ t ∈ Finset.Icc lo_eff hi, int128IterCostGen D a j childCost x_suf sj rem t) + cyEn128TailUp) ≤
          fp128RMCost D a (b - a) R0 R_ref ch (j + 1) x_suf rem :=
        Nat.le_sub_of_add_le (le_trans hsum_le_edge (Nat.le_floor hweight_tot))
      refine ⟨sf, bRem1, bX1, (r_fr.thenDo r_lp).mono hcy_le hcy_le, hregsf, hmem2.trans hmem_lp, hlt_f, heq_f, hbrf, hbxf, hbInv1, hble1, ?_⟩
      intro y hy_u hy_lp hy_tree
      have hterm_lt : fpTerm FP_ENUM_P (D (a + (j + 1))) sj (y (j + 1)) < rem := by
        have htail_le := fpTailRho_le_fpRho128 (P := FP_ENUM_P) (MU := MU) (D := D) (a := a) (s := j + 1) (q := b - a) (x := y) (fun l hl => harith.hD_pos hl)
        have htail_y : fpTailRho FP_ENUM_P MU D a (j + 1) (b - a) y =
            fpTerm FP_ENUM_P (D (a + (j + 1))) sj (y (j + 1)) + fpTailRho FP_ENUM_P MU D a (j + 2) (b - a) x_suf := by
          rw [fpTailRho_succ128 hrq, fpSj_congr_tail128 (fun u hu1 hu2 => hy_u u hu1 hu2),
            fpTailRho_congr128 (fun u hu1 hu2 => hy_u u (by omega) hu2)]
        linarith only [hrem_eq, hy_tree, htail_le, htail_y]
      have hiv := fp_interval_sound_fast hP_ge128 hDr_ge hrem_pos hterm_lt
      have hlo_y : lo_eff ≤ y (j + 1) := by
        dsimp only [lo_eff]; split_ifs with hzero
        · rcases hy_lp with ⟨t, ht, hpos, htop⟩
          rcases lt_trichotomy t (j + 1) with hlt | rfl | hgt
          · rw [htop (j + 1) hlt hrq]
          · omega
          · have := hy_u t hgt ht; have := hzero t hgt ht; omega
        · exact hiv.1
      exact hmin_lp y hy_u hlo_y hiv.2 hy_lp hy_tree

/-- **Master Sharp Reverse Minkowski `fp_enum_block128` Theorem (`2085..2531` + `lbl_ce_clamp`):**
Runs `fp_enum_block128` in `≤ cyEn128Chernoff (b - a) nodeUB` cycles under an `RMChernoffProfile`
using `ReverseMinkowski.ExactD2.exact_rm_d2` + `rhoPrimal_shift_le` on 2D LLL-reduced pairs! -/
theorem run_fp_enum_block128_rm {regions : MemoryRegions} {k : Nat}
    (elay : EnumLocLayout regions k) (MU : Nat → Nat → Int) (D : Nat → Int)
    {a b ret nodeUB : Nat} {s : State}
    (hab : b ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (harith : FPEnum128ArithOk MU D a b)
    (hlll2 : FPEnum128LLL2Ok MU D a b)
    (hch : ∀ R0 : Int, 0 < R0 → R0 ≤ fpRem0 (D a) →
      (∀ m, 2 ≤ m → m ≤ b - a →
        (R0 : ℝ) ≤ ((ceGammaNum144 m : ℝ) / 1024) * (10049 / 10000 : ℝ) *
          (∏ j ∈ Finset.range m, (D (a + j) : ℝ)) ^ ((1 : ℝ) / (m : ℝ))) →
      (R0 = fpRem0 (D a) ∨
        ∃ m0, 2 ≤ m0 ∧ m0 ≤ b - a ∧
          (1012 / 1000 : ℝ) * (gammaBarRatCE144 m0 : ℝ) *
            (∏ j ∈ Finset.range m0, (D (a + j) : ℝ)) ^ ((1 : ℝ) / (m0 : ℝ)) ≤ (R0 : ℝ)) →
      ∃ (R_ref : ℝ) (ch : RMChernoffProfile (b - a) (fun j => (D (a + j) : ℝ) / R_ref)),
        0 < R_ref ∧ ch.nodeUB ≤ nodeUB ∧ ch.c ≤ 55 ∧ ch.fZ 0 ≤ 3 ∧
        fpPadRem FP_ENUM_P D a (b - a) R0 ≤ (1002 / 1000 : ℝ) * R_ref)
    (hex_lt : ∀ R0 : Int, 0 < R0 → R0 ≤ fpRem0 (D a) →
      (R0 = fpRem0 (D a) ∨
        ∃ m0, 2 ≤ m0 ∧ m0 ≤ b - a ∧
          (1012 / 1000 : ℝ) * (gammaBarRatCE144 m0 : ℝ) *
            (∏ j ∈ Finset.range m0, (D (a + j) : ℝ)) ^ ((1 : ℝ) / (m0 : ℝ)) ≤ (R0 : ℝ)) →
      ∃ y0 : Nat → Int, (∃ t < b - a, y0 t ≠ 0) ∧ fpRho FP_ENUM_P MU D a (b - a) y0 < R0)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_enum_block128))
    (hregs : FPRegsLoc elay s)
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 b)
    (htone : getS s (elay.slot 20) FP_ENUM_L_W = 1)
    (hD_mem : ∀ j < b - a, getS s (elay.dAddr (a + j)) FP_ENUM_L_W = D (a + j))
    (hMU_mem : ∀ i j, i < b - a → j < i → getS s (elay.muAddr (a + i) (a + j)) FP_ENUM_L_MU = MU (a + i) (a + j)) :
    ∃ (sf : State) (bestX : Nat → Int),
      GuardedRunsLe regions s sf (cyEn128Chernoff (b - a) nodeUB) (cyEn128Chernoff (b - a) nodeUB) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegsLoc elay sf ∧
      MemExcept s sf (EnumLocAllMod elay) ∧
      EnumLocPtrs elay a b sf ∧
      getS sf elay.bestRemAddr FP_ENUM_L_W = fpRho FP_ENUM_P MU D a (b - a) bestX ∧
      (∀ t < b - a, getS sf (elay.bestXAddr t) 2 = bestX t) ∧
      (∃ t < b - a, bestX t ≠ 0) ∧
      (∀ y : Nat → Int, (∃ t < b - a, y t ≠ 0) →
        fpRho FP_ENUM_P MU D a (b - a) bestX ≤ fpRho FP_ENUM_P MU D a (b - a) y) := by
  have hq_pos := harith.hq_pos
  have hq_le := harith.hq_le
  have hge_eb : elay.slot 20 + 8 * FP_ENUM_L_W ≤ elay.eb := elay.slot20_le_eb
  have htb_eq := elay.htb_eq
  have hge_d : elay.slot 20 + 8 * FP_ENUM_L_W ≤ elay.dBase := elay.slot20_le_dBase
  have hge_mu : elay.slot 20 + 8 * FP_ENUM_L_W ≤ elay.muBase := elay.slot20_le_muBase
  have hsub1 : b - a - 1 + 1 = b - a := by omega
  have hbm1_lt : b - a - 1 < b - a := by omega
  have hnot_nz0 : ¬∃ t, b - a - 1 < t ∧ t < b - a ∧ (0 : Int) ≠ 0 := by intro ⟨t, h1, h2, _⟩; omega
  have hslot20_disj : ∀ w < FP_ENUM_L_W, ¬ EnumLocAllMod elay (elay.slot 20 + 8 * w) := fun w hw h => by
    unfold EnumLocAllMod EnumLocScratchMod InRange at h; rcases h with (h|h|h|h)|h|h <;>
      (simp [EnumLocLayout.slot, EnumLocLayout.tb] at h hge_eb; first | done | omega)
  have hd_ok_disj : ∀ j < b - a, BufOk regions (elay.dAddr (a + j)) FP_ENUM_L_W true ∧
      ∀ w < FP_ENUM_L_W, ¬ EnumLocAllMod elay (elay.dAddr (a + j) + 8 * w) := fun j hj => by
    refine ⟨elay.dAddr_ok (r := a + j) (by omega), fun w hw h => ?_⟩
    have hlt_eb : elay.dAddr (a + j) + 8 * FP_ENUM_L_W ≤ elay.eb := by
      have hqN := elay.hqN; have hmu := elay.dBase_le_muBase
      have h1 : (a + j) * (8 * FP_ENUM_L_W) + 8 * FP_ENUM_L_W ≤ FP_MAX_Q * (8 * FP_ENUM_L_W) := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      simp only [EnumLocLayout.eb, EnumLocLayout.dAddr]; omega
    unfold EnumLocAllMod EnumLocScratchMod InRange at h; rcases h with (h|h|h|h)|h|h <;>
      (simp [EnumLocLayout.dAddr, EnumLocLayout.slot, EnumLocLayout.tb] at h hge_d hlt_eb; omega)
  have hmu_ok_disj : ∀ i j, i < b - a → j < i → BufOk regions (elay.muAddr (a + i) (a + j)) FP_ENUM_L_MU true ∧
      ∀ w < FP_ENUM_L_MU, ¬ EnumLocAllMod elay (elay.muAddr (a + i) (a + j) + 8 * w) := fun i j hi hij => by
    refine ⟨elay.muAddr_ok (i := a + i) (j := a + j) (by omega) (by omega), fun w hw h => ?_⟩
    have hlt : elay.muAddr (a + i) (a + j) + 8 * w < elay.eb := by
      have hm_lt := elay.muTriIdx_lt (i := a + i) (j := a + j) (by omega) (by omega)
      have h1 : elay.muTriIdx (a + i) (a + j) * FP_ENUM_L_MU + w < (k * (k - 1) / 2) * FP_ENUM_L_MU := by have := Nat.mul_le_mul_right FP_ENUM_L_MU hm_lt; rw [Nat.succ_mul] at this; omega
      have h2 : elay.muTriIdx (a + i) (a + j) * (8 * FP_ENUM_L_MU) + 8 * w < (k * (k - 1) / 2) * (8 * FP_ENUM_L_MU) := by have := Nat.mul_le_mul_left 8 h1; linarith
      simp only [EnumLocLayout.eb, EnumLocLayout.muAddr]; linarith
    unfold EnumLocAllMod EnumLocScratchMod InRange at h
    rcases h with (h|h|h|h)|h|h <;> (simp [EnumLocLayout.muAddr, EnumLocLayout.slot, EnumLocLayout.tb] at h hge_mu hlt; omega)
  obtain ⟨s1, R0, r1, hpc1, hregs1, hmem1, hptrs1, hra1, hcur_1, hrem0_1, hbr_1, hremq_1, hbx_1, hnz_1,
      hR0_pos, hR0_le, hR0_ub, hR0_lb⟩ :=
    run_en128_init elay hq_pos hab hq_le (fun j hj => ⟨harith.hD_ge j hj, harith.hD_lt j hj⟩)
      harith.hDa_mul1001_lt hpc hregs hra hx10 hx11 htone hD_mem
  obtain ⟨R_ref, ch, hRref_pos, hch_ub, hc55, hfZ0, hRtop_le⟩ := hch R0 hR0_pos hR0_le hR0_ub hR0_lb
  obtain ⟨y0, hy0_nz, hy0_lt⟩ := hex_lt R0 hR0_pos hR0_le hR0_lb
  have hRtop := fpPadRem_R0_pos_rm harith hR0_pos
  have hst1 : Enum128Static elay MU D a b ret R0 s1 := {
    hptrs := hptrs1
    hra := hra1
    htone := by
      have hok : BufOk regions (elay.slot 20) FP_ENUM_L_W true := by simpa using elay.slot_ok (idx := 20) (w := 1) (by decide)
      rw [hmem1.getS_eq hok.lt_pow64 hslot20_disj, htone]
    hrem0 := hrem0_1
    hD := fun j hj => by
      obtain ⟨hok, hdisj⟩ := hd_ok_disj j hj
      rw [hmem1.getS_eq hok.lt_pow64 hdisj, hD_mem j hj]
    hMU := fun i j hi hij => by
      obtain ⟨hok, hdisj⟩ := hmu_ok_disj i j hi hij
      rw [hmem1.getS_eq hok.lt_pow64 hdisj, hMU_mem i j hi hij] }
  have hno_u : ∀ u, b - a - 1 < u → u < b - a → False := fun u h1 h2 => Nat.not_lt.mpr (Nat.le_sub_one_of_lt h2) h1
  obtain ⟨sf, bestRem1, bestX1, r2, hregsf, hmem2, _, heq_f, hbrf, hbxf, hbInv1, _, hmin1⟩ :=
    run_en128_dfs_rm elay MU D hab hret harith hlll2 hR0_pos hR0_le hRref_pos ch hfZ0 (b - a - 1) hbm1_lt
      (fun _ => 0) (fun t => if t = 0 then 1 else 0) R0 R0 s1
      hR0_pos (by rw [hsub1, fpTailRho_self, sub_zero])
      ⟨hR0_pos.le, le_rfl, fun hlt => (lt_irrefl _ hlt).elim⟩
      hpc1 hregs1 hst1 hcur_1
      (by simpa only [hnot_nz0, ↓reduceIte] using hnz_1)
      (by simpa only [hsub1] using hremq_1)
      (fun u hu1 hu2 => (hno_u u hu1 hu2).elim) hbr_1 hbx_1
  have hmin_all : ∀ y : Nat → Int, (∃ t < b - a, y t ≠ 0) → fpRho FP_ENUM_P MU D a (b - a) y < R0 →
      bestRem1 ≤ fpRho FP_ENUM_P MU D a (b - a) y := fun y hy_nz hy_lt => by
    rcases exists_leadingPos_or_neg hy_nz with hlp | hlp_neg
    · exact hmin1 y (fun u hu1 hu2 => (hno_u u hu1 hu2).elim) hlp hy_lt
    · have hneg_eq := fpRho_neg FP_ENUM_P MU D a (b - a) y
      rw [← hneg_eq] at hy_lt ⊢
      exact hmin1 (fun u => -y u) (fun u hu1 hu2 => (hno_u u hu1 hu2).elim) hlp_neg hy_lt
  have hbest_lt : bestRem1 < R0 := lt_of_le_of_lt (hmin_all y0 hy0_nz hy0_lt) hy0_lt
  obtain ⟨hbest_nz, hbest_eq⟩ := hbInv1.2.2 hbest_lt
  have hmem_all : MemExcept s sf (EnumLocAllMod elay) := hmem1.trans (hmem2.mono fun _ h => enum128DfsMod_to_all elay (hbm1_lt.trans_le hq_le) h)
  have hptrs_f : EnumLocPtrs elay a b sf := enumPtrs_of_dfsMod128 (hbm1_lt.trans_le hq_le) hptrs1 hmem2
  have hroot_le : fp128RMCost D a (b - a) R0 R_ref ch (b - a - 1) (fun _ => 0) R0 ≤
      (9 * cyEn128Node (b - a) * ch.nodeUB + 7) / 8 := by
    unfold fp128RMCost
    have hu_eq : fpPadRem FP_ENUM_P D a (b - a - 1 + 1) R0 / fpPadRem FP_ENUM_P D a (b - a) R0 = 1 := by
      rw [hsub1]; exact div_self hRtop.ne'
    have hlam_le : ch.c * (fpPadRem FP_ENUM_P D a (b - a) R0 / R_ref) ≤ ch.c + 11 / 100 := by
      have hrat : fpPadRem FP_ENUM_P D a (b - a) R0 / R_ref ≤ 1002 / 1000 := (div_le_iff₀ hRref_pos).mpr hRtop_le
      have hmul := mul_le_mul_of_nonneg_left hrat ch.hc_pos.le; linarith only [hmul, hc55]
    have hexp_le : Real.exp (ch.c * (fpPadRem FP_ENUM_P D a (b - a) R0 / R_ref) * 1) ≤ (9 / 8 : ℝ) * Real.exp ch.c := by
      rw [mul_one]
      calc Real.exp (ch.c * (fpPadRem FP_ENUM_P D a (b - a) R0 / R_ref))
          ≤ Real.exp (ch.c + 11 / 100) := Real.exp_le_exp.mpr hlam_le
        _ = Real.exp ch.c * Real.exp (11 / 100) := Real.exp_add _ _
        _ ≤ Real.exp ch.c * (9 / 8) := mul_le_mul_of_nonneg_left exp_eleven_hundredths_le_rm (Real.exp_pos _).le
        _ = (9 / 8) * Real.exp ch.c := mul_comm _ _
    have hw_le : fp128RMWeight D a (b - a) R0 R_ref ch (b - a - 1) (fun _ => 0) R0 ≤
        ((9 * cyEn128Node (b - a) * ch.nodeUB : Nat) : ℝ) / 8 := by
      unfold fp128RMWeight; rw [ite_eq_left (fun _ _ _ => rfl), hu_eq]
      have hS_nn := le_trans zero_le_one (rmChernoffSR_ge_one ch.fZ ch.fP ch.fPair ch.usePair ch.hfZ_nn ch.hfP_nn ch.hfPair_nn (b - a - 1))
      have h1 : (cyEn128Node (b - a) : ℝ) * Real.exp (ch.c * (fpPadRem FP_ENUM_P D a (b - a) R0 / R_ref) * 1) *
            rmChernoffSR ch.fZ ch.fP ch.fPair ch.usePair (b - a - 1) ≤
          (cyEn128Node (b - a) : ℝ) * ((9 / 8 : ℝ) * Real.exp ch.c) * rmChernoffSR ch.fZ ch.fP ch.fPair ch.usePair (b - a - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg _)) hS_nn
      have h2 : (cyEn128Node (b - a) : ℝ) * ((9 / 8 : ℝ) * Real.exp ch.c) * rmChernoffSR ch.fZ ch.fP ch.fPair ch.usePair (b - a - 1) =
          (9 / 8 : ℝ) * (cyEn128Node (b - a) : ℝ) * (Real.exp ch.c * rmChernoffSR ch.fZ ch.fP ch.fPair ch.usePair (b - a - 1)) := by ring
      have h3 := mul_le_mul_of_nonneg_left ch.hnodeUB (by positivity : (0 : ℝ) ≤ (9 / 8 : ℝ) * (cyEn128Node (b - a) : ℝ))
      have h4 : (9 / 8 : ℝ) * (cyEn128Node (b - a) : ℝ) * (ch.nodeUB : ℝ) = ((9 * cyEn128Node (b - a) * ch.nodeUB : Nat) : ℝ) / 8 := by push_cast; ring
      linarith only [h1, h2, h3, h4]
    have hfl_le : Nat.floor (fp128RMWeight D a (b - a) R0 R_ref ch (b - a - 1) (fun _ => 0) R0) ≤
        (9 * cyEn128Node (b - a) * ch.nodeUB + 7) / 8 := by
      have hdiv : ((9 * cyEn128Node (b - a) * ch.nodeUB : Nat) : ℝ) / 8 ≤ (((9 * cyEn128Node (b - a) * ch.nodeUB + 7) / 8 : Nat) : ℝ) := by
        have hN : 9 * cyEn128Node (b - a) * ch.nodeUB ≤ 8 * ((9 * cyEn128Node (b - a) * ch.nodeUB + 7) / 8) := by
          have := Nat.div_add_mod (9 * cyEn128Node (b - a) * ch.nodeUB + 7) 8
          have := Nat.mod_lt (9 * cyEn128Node (b - a) * ch.nodeUB + 7) (by decide : 0 < 8)
          linarith
        have hR : ((9 * cyEn128Node (b - a) * ch.nodeUB : Nat) : ℝ) ≤ 8 * (((9 * cyEn128Node (b - a) * ch.nodeUB + 7) / 8 : Nat) : ℝ) := by exact_mod_cast hN
        linarith only [hR]
      exact Nat.floor_le_of_le (hw_le.trans hdiv)
    exact Nat.sub_le_of_le_add (le_trans hfl_le (Nat.le_add_right _ _))
  have hcy_all : cyEn128Init (b - a) + fp128RMCost D a (b - a) R0 R_ref ch (b - a - 1) (fun _ => 0) R0 ≤
      cyEn128Chernoff (b - a) nodeUB :=
    (Nat.add_le_add_left hroot_le _).trans (cyEn128Chernoff_mono le_rfl hch_ub)
  refine ⟨sf, bestX1, (r1.thenDo r2).mono hcy_all hcy_all, heq_f hsub1, hregsf, hmem_all, hptrs_f,
    hbrf.trans hbest_eq.symm, hbxf, hbest_nz, ?_⟩
  intro y hy_nz; rw [hbest_eq]
  by_cases hlt : fpRho FP_ENUM_P MU D a (b - a) y < R0
  · exact hmin_all y hy_nz hlt
  · exact le_trans hbInv1.2.1 (not_lt.mp hlt)

end HermiteSVP.Gen
