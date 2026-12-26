import Submission.GenFPEnum128Steps
import Submission.Bkz.BkzChernoffPrecond
import Submission.Bkz.BkzChernoffFarkas

/-!
# Chernoff-Tight Cycle Bound for Fast `int128` Fincke-Pohst (`FPEnumChernoff128`)

Bridges `fp_enum_block128` (`GenFPEnum128Init`, `GenFPEnum128Fresh`, `GenFPEnum128Steps`,
`FPEnumFastMath`) directly to `HermiteSVP.Bkz.Chernoff.ChernoffProfile`:
1. `cyEn128Node q` (`≈ 3.2M` cycles at `q = 104, FP_L_W = 94` — **35× faster** than `FP-SlideDual-96`!).
2. `run_en128_dfs_chernoff`: strong induction on level `r ∈ [0, q)` using `fp_interval_sound_fast`
   and `fp_card_Icc_le_pass_add_three_fast`.
3. `run_fp_enum_block128_chernoff`: proves `fp_enum_block128` (`2085..2531`) runs in at most
   `cyEn128Chernoff (b - a) ch.nodeUB := cyEn128Init (b - a) + (1057 * cyEn128Node (b - a) * ch.nodeUB + 499) / 500`
   cycles, returning the exact global `int128` minimizer `bestX` and live `bestRemAddr = fpRho bestX`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

namespace HermiteSVP.Gen

open scoped BigOperators Classical
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas

/-! ## Section 1: Exact Per-Node Cycle Cost & Total Chernoff Cycle Bound -/

/-- Overhead paid on each passing child edge (`tryFail` + `tryInt`). -/
def cyEn128EdgeStep : Nat := cyEn128TryFailCost + cyEn128TryInt

/-- Unified per-node cycle constant for `fp_enum_block128` (`≈ 3.2M` cycles at `q = 104`). -/
def cyEn128Node (q : Nat) : Nat :=
  max (cyEn128Fresh q + cyEn128TailUp + 3 * cyEn128TryFailCost + cyEn128EdgeStep)
      (cyEn128Fresh q + cyEn128TailUp + 4 * cyEn128TryLeaf q + 100 + cyEn128EdgeStep)

/-- Total Chernoff cycle bound for `fp_enum_block128` (`≤ cyEn128Init q + (1057/500) * cyEn128Node q * nodeUB`). -/
def cyEn128Chernoff (q nodeUB : Nat) : Nat :=
  cyEn128Init q + (1057 * cyEn128Node q * nodeUB + 499) / 500

theorem cyEn128Node_mono {q₁ q₂ : Nat} (h : q₁ ≤ q₂) : cyEn128Node q₁ ≤ cyEn128Node q₂ := by
  unfold cyEn128Node cyEn128Fresh cyEn128FreshSj cyEn128TryLeaf cyEn128Leaf
  have h1 : q₁ * cyEn128SjStep ≤ q₂ * cyEn128SjStep := Nat.mul_le_mul_right _ h
  omega

theorem cyEn128Init_mono {q₁ q₂ : Nat} (h : q₁ ≤ q₂) : cyEn128Init q₁ ≤ cyEn128Init q₂ := by
  unfold cyEn128Init; omega

theorem cyEn128Chernoff_mono {q₁ q₂ n₁ n₂ : Nat} (hq : q₁ ≤ q₂) (hn : n₁ ≤ n₂) :
    cyEn128Chernoff q₁ n₁ ≤ cyEn128Chernoff q₂ n₂ := by
  unfold cyEn128Chernoff
  have hi := cyEn128Init_mono hq
  have hnode := cyEn128Node_mono hq
  have hmul : 1057 * cyEn128Node q₁ * n₁ ≤ 1057 * cyEn128Node q₂ * n₂ :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 1057 hnode) hn
  have hdiv : (1057 * cyEn128Node q₁ * n₁ + 499) / 500 ≤ (1057 * cyEn128Node q₂ * n₂ + 499) / 500 :=
    Nat.div_le_div_right (by omega)
  omega

/-! ## Section 2: `exp(11/100) ≤ 9/8` & Symmetry-Breaking Gaussian Sum -/

private theorem exp_5511_100000_le1057 : Real.exp ((5511 : ℝ) / 100000) ≤ (1057 : ℝ) / 1000 := by
  have h1 := exp_le_expUpperRat (by norm_num : (0 : Rat) ≤ (5511 : Rat) / 100000) 10 0 (by decide) (by norm_num)
  have h2 : expUpperRat 10 0 ((5511 : Rat) / 100000) ≤ (1057 : Rat) / 1000 := by
    norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]
  have h2R : (expUpperRat 10 0 ((5511 : Rat) / 100000) : ℝ) ≤ ((1057 : Rat) / 1000 : Rat) := by exact_mod_cast h2
  have h1' : Real.exp ((5511 : ℝ) / 100000) ≤ (expUpperRat 10 0 ((5511 : Rat) / 100000) : ℝ) := by
    simpa [Rat.cast_div, Rat.cast_ofNat] using h1
  have hE : (((1057 : Rat) / 1000 : Rat) : ℝ) = (1057 : ℝ) / 1000 := by norm_num
  linarith

private theorem finset_sum_ne_zero_exp_neg_sq_le_two_fP128 {a : ℝ} (ha : 0 < a) (S : Finset ℤ) :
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
      have hcast : ((t.toNat : ℕ) : ℝ) = (t : ℝ) := by have hI : (t.toNat : Int) = t := Int.toNat_of_nonneg (by omega); exact_mod_cast hI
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
      have hcast : (((-t).toNat : ℕ) : ℝ) = -(t : ℝ) := by have hI : ((-t).toNat : Int) = -t := Int.toNat_of_nonneg (by omega); exact_mod_cast hI
      rw [hcast, neg_sq]
    rw [heq]; exact finset_sum_pos_exp_neg_sq_le_theta3 ha Nneg fun k hk => by
      rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩; simp only [Sneg, Finset.mem_filter] at ht; omega
  linarith

/-! ## Section 3: Master Chernoff-Weighted DFS & Block Enumeration Theorems -/

private noncomputable def fp128ChernoffWeight (D : Nat → Int) (a q : Nat)
    (ch : ChernoffProfile q (fun j => (D (a + j) : ℝ) / (D a : ℝ)))
    (r : Nat) (x_suf : Nat → Int) (rem : Int) : ℝ :=
  let lam := ch.c * (fpRTop FP_P D a q / (D a : ℝ))
  let u := fpPadRem FP_P D a (r + 1) rem / fpRTop FP_P D a q
  if ∀ t, r < t → t < q → x_suf t = 0 then
    2 * (cyEn128Node q : ℝ) * Real.exp (lam * u) * chernoffSR ch.fZ ch.fP r
  else
    (cyEn128Node q : ℝ) * Real.exp (lam * u) * chernoffHR ch.fZ (r + 1)

private noncomputable def fp128ChernoffCost (D : Nat → Int) (a q : Nat)
    (ch : ChernoffProfile q (fun j => (D (a + j) : ℝ) / (D a : ℝ)))
    (r : Nat) (x_suf : Nat → Int) (rem : Int) : Nat :=
  Nat.floor (fp128ChernoffWeight D a q ch r x_suf rem) - cyEn128EdgeStep

private theorem fpRTop_pos_of_arith {MU : Nat → Nat → Int} {D : Nat → Int} {a b : Nat}
    (harith : FPEnum128ArithOk MU D a b) : 0 < fpRTop FP_P D a (b - a) := by
  have hDa_pos : 0 < D a := by simpa using harith.hD_pos harith.hq_pos
  have hrem0_pos : 0 < fpRem0 (D a) := lt_trans hDa_pos (fpRem0_gt hDa_pos)
  unfold fpRTop
  exact lt_of_lt_of_le (Int.cast_pos.mpr hrem0_pos) (fpPadRem_ge_rem (fun j hj => harith.hD_pos hj))

private theorem fp128ChernoffWeight_ge_node {D : Nat → Int} {a q r : Nat}
    {ch : ChernoffProfile q (fun j => (D (a + j) : ℝ) / (D a : ℝ))}
    {x_suf : Nat → Int} {rem : Int}
    (hD : ∀ j < q, 0 < D (a + j)) (hRtop : 0 < fpRTop FP_P D a q) (hrq : r < q) (hrem : 0 < rem) :
    (cyEn128Node q : ℝ) ≤ fp128ChernoffWeight D a q ch r x_suf rem := by
  have hDa : (0 : ℝ) < (D a : ℝ) := by exact_mod_cast (by simpa using hD 0 (by omega))
  have hpad : (0 : ℝ) < fpPadRem FP_P D a (r + 1) rem :=
    lt_of_lt_of_le (Int.cast_pos.mpr hrem) (fpPadRem_ge_rem (fun j hj => hD j (by omega)))
  have hexp : 1 ≤ Real.exp (ch.c * (fpRTop FP_P D a q / (D a : ℝ)) *
      (fpPadRem FP_P D a (r + 1) rem / fpRTop FP_P D a q)) :=
    Real.one_le_exp (mul_nonneg (mul_nonneg ch.hc_pos.le (div_nonneg hRtop.le hDa.le)) (div_nonneg hpad.le hRtop.le))
  have hN : (0 : ℝ) ≤ (cyEn128Node q : ℝ) := Nat.cast_nonneg _
  unfold fp128ChernoffWeight
  split_ifs
  · have hS := chernoffSR_ge_one ch.fZ ch.fP ch.hfZ_nn ch.hfP_nn r
    nlinarith [mul_nonneg hN (le_trans zero_le_one hexp)]
  · have hH := chernoffHR_ge_one ch.fZ ch.hfZ_nn (r + 1)
    nlinarith [mul_nonneg hN (le_trans zero_le_one hexp)]

private theorem fp128ChernoffCost_add_edge_le {D : Nat → Int} {a q r : Nat}
    {ch : ChernoffProfile q (fun j => (D (a + j) : ℝ) / (D a : ℝ))}
    {x_suf : Nat → Int} {rem : Int}
    (hD : ∀ j < q, 0 < D (a + j)) (hRtop : 0 < fpRTop FP_P D a q) (hrq : r < q) (hrem : 0 < rem) :
    ((cyEn128EdgeStep + fp128ChernoffCost D a q ch r x_suf rem : Nat) : ℝ) ≤
      fp128ChernoffWeight D a q ch r x_suf rem := by
  have hge := fp128ChernoffWeight_ge_node (ch := ch) (x_suf := x_suf) hD hRtop hrq hrem
  have hEdge_le : cyEn128EdgeStep ≤ cyEn128Node q := by unfold cyEn128Node; omega
  have hEdge_le_fl : cyEn128EdgeStep ≤ Nat.floor (fp128ChernoffWeight D a q ch r x_suf rem) :=
    le_trans hEdge_le (Nat.le_floor hge)
  unfold fp128ChernoffCost
  rw [Nat.add_sub_of_le hEdge_le_fl]
  exact Nat.floor_le (le_trans (Nat.cast_nonneg _) hge)

private theorem run_en128_dfs_chernoff {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (MU : Nat → Nat → Int) (D : Nat → Int)
    {a b ret : Nat}
    (hab : b ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (harith : FPEnum128ArithOk MU D a b)
    (ch : ChernoffProfile (b - a) (fun j => (D (a + j) : ℝ) / (D a : ℝ)))
    (hfZ0 : ch.fZ 0 ≤ 1 + 1 / 10000) :
    ∀ (r : Nat), r < b - a →
      ∀ (x_suf bestX0 : Nat → Int) (rem bestRem0 : Int) (s : State),
        0 < rem →
        rem = fpRem0 (D a) - fpTailRho FP_P MU D a (r + 1) (b - a) x_suf →
        BestInv128 MU D a (b - a) bestRem0 bestX0 →
        s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_fresh) →
        FPRegs elay.toFPLayout s →
        Enum128Static elay MU D a b ret s →
        rdW s (elay.eb + 24) = BitVec.ofNat 64 r →
        rdW s (elay.nzAddr r) = BitVec.ofNat 64 (if ∃ t, r < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0) →
        getS s (elay.remAddr (r + 1)) FP_L_W = rem →
        (∀ u, r < u → u < b - a → getS s (elay.xAddr u) 2 = x_suf u) →
        getS s elay.bestRemAddr FP_L_W = bestRem0 →
        (∀ t < b - a, getS s (elay.bestXAddr t) 2 = bestX0 t) →
        ∃ (sf : State) (bestRem1 : Int) (bestX1 : Nat → Int),
          GuardedRunsLe regions s sf
            (fp128ChernoffCost D a (b - a) ch r x_suf rem)
            (fp128ChernoffCost D a (b - a) ch r x_suf rem) ∧
          FPRegs elay.toFPLayout sf ∧
          MemExcept s sf (Enum128DfsMod elay r) ∧
          (r + 1 < b - a →
            sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_next) ∧
            rdW sf (elay.eb + 24) = BitVec.ofNat 64 (r + 1)) ∧
          (r + 1 = b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * ret)) ∧
          getS sf elay.bestRemAddr FP_L_W = bestRem1 ∧
          (∀ t < b - a, getS sf (elay.bestXAddr t) 2 = bestX1 t) ∧
          BestInv128 MU D a (b - a) bestRem1 bestX1 ∧
          bestRem1 ≤ bestRem0 ∧
          (∀ y : Nat → Int,
            (∀ u, r < u → u < b - a → y u = x_suf u) →
            (∃ t < b - a, y t ≠ 0) →
            fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
            bestRem1 ≤ fpRho FP_P MU D a (b - a) y) := by
  classical
  have hP_ge128 : 128 ≤ FP_P := by decide
  obtain ⟨P2R, hP2R_eq⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ FP_P := ⟨_, rfl⟩
  have hRtop := fpRTop_pos_of_arith harith
  have hDa_pos : 0 < D a := by simpa using harith.hD_pos harith.hq_pos
  have hDa_R : (0 : ℝ) < (D a : ℝ) := Int.cast_pos.mpr hDa_pos
  obtain ⟨Rtop, hRtop_eq⟩ : ∃ x : ℝ, x = fpRTop FP_P D a (b - a) := ⟨_, rfl⟩
  have hRtop_pos' : 0 < Rtop := hRtop_eq.symm ▸ hRtop
  obtain ⟨lam, hlam_eq⟩ : ∃ x : ℝ, x = ch.c * (Rtop / (D a : ℝ)) := ⟨_, rfl⟩
  have hlam_pos : 0 < lam := by rw [hlam_eq]; exact mul_pos ch.hc_pos (div_pos hRtop_pos' hDa_R)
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
      have hnn := fpTailRho_nonneg (P := FP_P) (MU := MU) (D := D) (a := a) (r := 1) (q := b - a) (fun j _ hj => harith.hD_pos hj) x_suf
      linarith [harith.hrem0_ratio 0 hrq]
    let sj := fpSj MU a 0 (b - a) x_suf
    obtain ⟨sh, hsh_eq⟩ : ∃ x : ℝ, x = (sj : ℝ) / (2 : ℝ) ^ FP_P := ⟨_, rfl⟩
    let lo := fpLoFast FP_P (D (a + 0)) rem sj
    let hi := fpHiFast FP_P (D (a + 0)) rem sj
    obtain ⟨s2, r_fr, hpc2, hregs2, hmem2, hst2, hcur2, hlo2, hhi2, hnz2, hsj2, hrem2, hxu2, hbr2, hbx2⟩ :=
      run_en128_fresh_pair elay hrq hab harith hrem_pos hrem_eq hpc hregs hst hcur hnz hrem_mem hx_mem hbr_mem hbx_mem
    have hlo_le_hi : lo ≤ hi := fpLoFast_le_fpHiFast
    have hcard_eq : (hi + 1 - lo).toNat = (Finset.Icc lo hi).card := by rw [Int.card_Icc]
    obtain ⟨sf, bRem1, bX1, r_lp, hregsf, hmem_lp, hlt_f, heq_f, hbrf, hbxf, hbInv1, hble1, hmin_lp⟩ :=
      run_en128_leaf_loop elay hrq hab hret harith hrem_pos hrem_eq rfl
        (Finset.Icc lo hi).card lo s2 bestRem0 bestX0 le_rfl (Int.le_add_one hlo_le_hi) hcard_eq
        hbest0 hpc2 hregs2 hst2 hcur2 hlo2 hhi2 hnz2 hsj2 hrem2 hxu2 hbr2 hbx2
    let S_pass : Finset ℤ := (Finset.Icc lo hi).filter (fun t => 1 ≤ rem - fpTerm FP_P (D (a + 0)) sj t)
    have hcard3 : (Finset.Icc lo hi).card ≤ S_pass.card + 3 :=
      fp_card_Icc_le_pass_add_three_fast hP_ge128 hDr_ge hrem_pos hrem_lt_D
    obtain ⟨u0, hu0_eq⟩ : ∃ x : ℝ, x = fpPadRem FP_P D a 1 rem / Rtop := ⟨_, rfl⟩
    have hu0_pos : 0 < u0 := by
      rw [hu0_eq]; exact div_pos (lt_of_lt_of_le (Int.cast_pos.mpr hrem_pos) (fpPadRem_ge_rem (fun j hj => harith.hD_pos (by omega)))) hRtop_pos'
    have hexp_ge1 : 1 ≤ Real.exp (lam * u0) := Real.one_le_exp (mul_nonneg hlam_pos.le hu0_pos.le)
    have hSpass_le : (S_pass.card : ℝ) ≤ Real.exp (lam * u0) * (1 + 1 / 10000) := by
      have hstep : ∀ t ∈ S_pass, ((t : ℝ) + sh) ^ 2 * ((D (a + 0) : ℝ) / Rtop) ≤ u0 := by
        intro t ht
        have h1 : 0 < rem - fpTerm FP_P (D (a + 0)) sj t := lt_of_lt_of_le Int.zero_lt_one (Finset.mem_filter.mp ht).2
        have htm := fp_term_lower_real (P := FP_P) (D_r := D (a + 0)) (sj := sj) (xr := t) hDr_pos
        rw [← hsh_eq, ← hP2R_eq] at htm
        have hpad : fpPadRem FP_P D a 1 rem = (rem : ℝ) + ((D (a + 0) : ℝ) / P2R + 1) := by
          unfold fpPadRem fpDelta; rw [Finset.sum_range_one, ← hP2R_eq]
        have hlt_pad : ((t : ℝ) + sh) ^ 2 * (D (a + 0) : ℝ) < fpPadRem FP_P D a 1 rem := by
          have hrem_gt : (fpTerm FP_P (D (a + 0)) sj t : ℝ) < (rem : ℝ) := Int.cast_lt.mpr (sub_pos.mp h1)
          linarith only [htm, hpad, hrem_gt]
        rw [hu0_eq, mul_div_assoc', div_le_div_iff_of_pos_right hRtop_pos']; exact hlt_pad.le
      have hsum1 : (S_pass.card : ℝ) ≤ ∑ t ∈ S_pass, Real.exp (lam * (u0 - ((t : ℝ) + sh) ^ 2 * ((D (a + 0) : ℝ) / Rtop))) := by
        have hcard_sum : (S_pass.card : ℝ) = ∑ _t ∈ S_pass, (1 : ℝ) := by simp
        rw [hcard_sum]; exact Finset.sum_le_sum fun t ht => Real.one_le_exp (mul_nonneg hlam_pos.le (sub_nonneg.mpr (hstep t ht)))
      have hsum2 : ∑ t ∈ S_pass, Real.exp (lam * (u0 - ((t : ℝ) + sh) ^ 2 * ((D (a + 0) : ℝ) / Rtop))) =
          Real.exp (lam * u0) * ∑ t ∈ S_pass, Real.exp (-(ch.c * ((D (a + 0) : ℝ) / (D a : ℝ))) * ((t : ℝ) + sh) ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_; rw [← Real.exp_add]; apply congrArg Real.exp
        have hlam_mul : lam * (((t : ℝ) + sh) ^ 2 * ((D (a + 0) : ℝ) / Rtop)) =
            ch.c * ((D (a + 0) : ℝ) / (D a : ℝ)) * ((t : ℝ) + sh) ^ 2 := by rw [hlam_eq]; field_simp [hRtop_pos'.ne', hDa_R.ne']
        linarith only [show lam * (u0 - ((t : ℝ) + sh) ^ 2 * ((D (a + 0) : ℝ) / Rtop)) =
          lam * u0 - lam * (((t : ℝ) + sh) ^ 2 * ((D (a + 0) : ℝ) / Rtop)) by ring, hlam_mul]
      have hth := finset_sum_exp_neg_sq_le_theta3 (a := ch.c * ((D (a + 0) : ℝ) / (D a : ℝ)))
        (mul_pos ch.hc_pos (div_pos hDr_R hDa_R)) sh S_pass
      have hth3 : theta3 (ch.c * ((D (a + 0) : ℝ) / (D a : ℝ))) ≤ 1 + 1 / 10000 := (ch.hfZ 0 hrq).trans hfZ0
      have hmul := mul_le_mul_of_nonneg_left (hth.trans hth3) (Real.exp_pos (lam * u0)).le
      linarith only [hsum1, hsum2, hmul]
    have htot_le : ((cyEn128Fresh (b - a) + ((Finset.Icc lo hi).card * cyEn128TryLeaf (b - a) + cyEn128TailUp) + cyEn128EdgeStep : Nat) : ℝ) ≤
        fp128ChernoffWeight D a (b - a) ch 0 x_suf rem := by
      have hnode_ge : (cyEn128Fresh (b - a) + cyEn128TailUp + 4 * cyEn128TryLeaf (b - a) + 100 + cyEn128EdgeStep : Nat) ≤ cyEn128Node (b - a) := le_max_right _ _
      have hnode_geR : ((cyEn128Fresh (b - a) + cyEn128TailUp + 4 * cyEn128TryLeaf (b - a) + 100 + cyEn128EdgeStep : Nat) : ℝ) ≤ (cyEn128Node (b - a) : ℝ) := by exact_mod_cast hnode_ge
      have hcard_R : ((Finset.Icc lo hi).card : ℝ) ≤ (S_pass.card : ℝ) + 3 := by exact_mod_cast hcard3
      have hleaf_nn : (0 : ℝ) ≤ (cyEn128TryLeaf (b - a) : ℝ) := Nat.cast_nonneg _
      have hleaf_le_nat : cyEn128TryLeaf (b - a) ≤ 1000000 := by
        have hq_le := harith.hq_le
        unfold cyEn128TryLeaf cyEn128TryPass cyEn128TryFail cyEn128Leaf cyEn128Next
        unfold FP_MAX_Q at hq_le
        unfold FP_L_W FP_P_WORDS
        omega
      have hleaf_le : (cyEn128TryLeaf (b - a) : ℝ) ≤ 1000000 := by exact_mod_cast hleaf_le_nat
      have hEps : (1 / 10000 : ℝ) * (cyEn128TryLeaf (b - a) : ℝ) ≤ 100 := by
        have h := mul_le_mul_of_nonneg_left hleaf_le (by norm_num : (0 : ℝ) ≤ 1 / 10000)
        norm_num at h ⊢
        linarith only [h]
      have hEpsE := mul_le_mul_of_nonneg_left hEps (Real.exp_pos (lam * u0)).le
      have h1 : ((cyEn128Fresh (b - a) + ((Finset.Icc lo hi).card * cyEn128TryLeaf (b - a) + cyEn128TailUp) + cyEn128EdgeStep : Nat) : ℝ) ≤
          ((cyEn128Fresh (b - a) + cyEn128TailUp + 4 * cyEn128TryLeaf (b - a) + 100 + cyEn128EdgeStep : Nat) : ℝ) * Real.exp (lam * u0) := by
        push_cast
        have hm1 := mul_le_mul_of_nonneg_right hcard_R hleaf_nn
        have hm2 := mul_le_mul_of_nonneg_right hSpass_le hleaf_nn
        have hbase_nn : (0 : ℝ) ≤ (cyEn128Fresh (b - a) : ℝ) + (cyEn128TailUp : ℝ) + 3 * (cyEn128TryLeaf (b - a) : ℝ) + (cyEn128EdgeStep : ℝ) := by positivity
        have hm3 := mul_le_mul_of_nonneg_left hexp_ge1 hbase_nn
        linarith only [hm1, hm2, hm3, hEpsE]
      have h2 : (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u0) ≤ fp128ChernoffWeight D a (b - a) ch 0 x_suf rem := by
        unfold fp128ChernoffWeight; rw [← hRtop_eq, ← hlam_eq, ← hu0_eq]; split_ifs
        · simp only [chernoffSR, mul_one]; have hpos : 0 ≤ (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u0) := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le; linarith only [hpos]
        · simp only [chernoffHR, mul_one]; exact le_rfl
      exact h1.trans ((mul_le_mul_of_nonneg_right hnode_geR (Real.exp_pos _).le).trans h2)
    have hcy_le : cyEn128Fresh (b - a) + ((Finset.Icc lo hi).card * cyEn128TryLeaf (b - a) + cyEn128TailUp) ≤
        fp128ChernoffCost D a (b - a) ch 0 x_suf rem := Nat.le_sub_of_add_le (Nat.le_floor htot_le)
    refine ⟨sf, bRem1, bX1, (r_fr.thenDo r_lp).mono hcy_le hcy_le, hregsf, hmem2.trans hmem_lp, hlt_f, heq_f, hbrf, hbxf, hbInv1, hble1, ?_⟩
    intro y hy_u hy_nz hy_tree
    have hterm_lt : fpTerm FP_P (D (a + 0)) sj (y 0) < rem := by
      have hrho_y : fpRho FP_P MU D a (b - a) y = fpTerm FP_P (D (a + 0)) sj (y 0) + fpTailRho FP_P MU D a 1 (b - a) x_suf := by
        unfold fpRho; rw [fpTailRho_succ128 hrq, fpSj_congr_tail128 (fun u hu1 hu2 => hy_u u hu1 hu2),
          fpTailRho_congr128 (fun u hu1 hu2 => hy_u u (by omega) hu2)]
      linarith only [hrem_eq, hy_tree, hrho_y]
    have hiv := fp_interval_sound_fast hP_ge128 hDr_ge hrem_pos hterm_lt
    exact hmin_lp y hy_u hiv.1 hiv.2 hy_nz hy_tree
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    intro hrq x_suf bestX0 rem bestRem0 s hrem_pos hrem_eq hbest0 hpc hregs hst hcur hnz hrem_mem hx_mem hbr_mem hbx_mem
    have hDr_ge : (2 : Int) ^ 64 ≤ D (a + (j + 1)) := harith.hD_ge (j + 1) hrq
    have hDr_pos : 0 < D (a + (j + 1)) := harith.hD_pos hrq
    have hDr_R : (0 : ℝ) < (D (a + (j + 1)) : ℝ) := Int.cast_pos.mpr hDr_pos
    have hrem_lt_D : rem < 2 ^ 14 * D (a + (j + 1)) := by
      have hnn := fpTailRho_nonneg (P := FP_P) (MU := MU) (D := D) (a := a) (r := j + 2) (q := b - a) (fun l _ hl => harith.hD_pos hl) x_suf
      linarith [harith.hrem0_ratio (j + 1) hrq]
    let sj := fpSj MU a (j + 1) (b - a) x_suf
    obtain ⟨sh, hsh_eq⟩ : ∃ x : ℝ, x = (sj : ℝ) / (2 : ℝ) ^ FP_P := ⟨_, rfl⟩
    let lo := fpLoFast FP_P (D (a + (j + 1))) rem sj
    let hi := fpHiFast FP_P (D (a + (j + 1))) rem sj
    obtain ⟨s2, r_fr, hpc2, hregs2, hmem2, hst2, hcur2, hlo2, hhi2, hnz2, hsj2, hrem2, hxu2, hbr2, hbx2⟩ :=
      run_en128_fresh_pair elay hrq hab harith hrem_pos hrem_eq hpc hregs hst hcur hnz hrem_mem hx_mem hbr_mem hbx_mem
    have hlo_le_hi : lo ≤ hi := fpLoFast_le_fpHiFast
    have hcard_eq : (hi + 1 - lo).toNat = (Finset.Icc lo hi).card := by rw [Int.card_Icc]
    let childCost : (Nat → Int) → Int → Nat := fun x_c remc => fp128ChernoffCost D a (b - a) ch j x_c remc
    obtain ⟨sf, bRem1, bX1, r_lp, hregsf, hmem_lp, hlt_f, heq_f, hbrf, hbxf, hbInv1, hble1, hmin_lp⟩ :=
      run_en128_int_loop_gen elay childCost hrq hab hret harith hrem_pos hrem_eq rfl
        (ih_dfs j (Nat.lt_succ_self j) (by omega))
        (Finset.Icc lo hi).card lo s2 bestRem0 bestX0 le_rfl (Int.le_add_one hlo_le_hi) hcard_eq
        hbest0 hpc2 hregs2 hst2 hcur2 hlo2 hhi2 hnz2 hsj2 hrem2 hxu2 hbr2 hbx2
    let S_pass : Finset ℤ := (Finset.Icc lo hi).filter (fun t => 1 ≤ rem - fpTerm FP_P (D (a + (j + 1))) sj t)
    have hcard3 : (Finset.Icc lo hi).card ≤ S_pass.card + 3 :=
      fp_card_Icc_le_pass_add_three_fast hP_ge128 hDr_ge hrem_pos hrem_lt_D
    obtain ⟨u_hi, huhi_eq⟩ : ∃ x : ℝ, x = fpPadRem FP_P D a (j + 2) rem / Rtop := ⟨_, rfl⟩
    have hu_pos : 0 < u_hi := by
      rw [huhi_eq]; exact div_pos (lt_of_lt_of_le (Int.cast_pos.mpr hrem_pos) (fpPadRem_ge_rem (fun l hl => harith.hD_pos (by omega)))) hRtop_pos'
    have hexp_ge1 : 1 ≤ Real.exp (lam * u_hi) := Real.one_le_exp (mul_nonneg hlam_pos.le hu_pos.le)
    have hsum_split : ∑ t ∈ Finset.Icc lo hi, int128IterCostGen D a j childCost x_suf sj rem t ≤
        (Finset.Icc lo hi).card * cyEn128TryFailCost +
          ∑ t ∈ S_pass, (cyEn128TryInt + childCost (fun u => if u = j + 1 then t else x_suf u) (rem - fpTerm FP_P (D (a + (j + 1))) sj t)) := by
      have hle : ∑ t ∈ Finset.Icc lo hi, int128IterCostGen D a j childCost x_suf sj rem t ≤
          ∑ t ∈ Finset.Icc lo hi, (cyEn128TryFailCost +
            if 1 ≤ rem - fpTerm FP_P (D (a + (j + 1))) sj t then
              cyEn128TryInt + childCost (fun u => if u = j + 1 then t else x_suf u) (rem - fpTerm FP_P (D (a + (j + 1))) sj t)
            else 0) :=
        Finset.sum_le_sum fun t _ => by
          unfold int128IterCostGen; dsimp only []
          split_ifs
          · exact Nat.le_add_left _ _
          · exact Nat.le_add_right _ _
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.sum_filter] at hle
      exact hle
    have hsum_le_edge :
        cyEn128Fresh (b - a) + ((∑ t ∈ Finset.Icc lo hi, int128IterCostGen D a j childCost x_suf sj rem t) + cyEn128TailUp) + cyEn128EdgeStep ≤
        cyEn128Node (b - a) + ∑ t ∈ S_pass, (cyEn128EdgeStep + childCost (fun u => if u = j + 1 then t else x_suf u)
          (rem - fpTerm FP_P (D (a + (j + 1))) sj t)) := by
      have hcard_mul : (Finset.Icc lo hi).card * cyEn128TryFailCost ≤ S_pass.card * cyEn128TryFailCost + 3 * cyEn128TryFailCost := by
        have := Nat.mul_le_mul_right cyEn128TryFailCost hcard3; rwa [Nat.add_mul] at this
      have hsum_edge : ∑ t ∈ S_pass, (cyEn128EdgeStep + childCost (fun u => if u = j + 1 then t else x_suf u)
            (rem - fpTerm FP_P (D (a + (j + 1))) sj t)) =
          S_pass.card * cyEn128TryFailCost +
            ∑ t ∈ S_pass, (cyEn128TryInt + childCost (fun u => if u = j + 1 then t else x_suf u)
              (rem - fpTerm FP_P (D (a + (j + 1))) sj t)) := by
        unfold cyEn128EdgeStep
        have hrew : ∀ t ∈ S_pass, cyEn128TryFailCost + cyEn128TryInt + childCost (fun u => if u = j + 1 then t else x_suf u)
            (rem - fpTerm FP_P (D (a + (j + 1))) sj t) =
            cyEn128TryFailCost + (cyEn128TryInt + childCost (fun u => if u = j + 1 then t else x_suf u)
              (rem - fpTerm FP_P (D (a + (j + 1))) sj t)) := fun _ _ => Nat.add_assoc _ _ _
        rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      have hnode_ge : cyEn128Fresh (b - a) + cyEn128TailUp + 3 * cyEn128TryFailCost + cyEn128EdgeStep ≤ cyEn128Node (b - a) := le_max_left _ _
      have hsum_all := Nat.add_le_add_right hcard_mul (∑ t ∈ S_pass, (cyEn128TryInt + childCost (fun u => if u = j + 1 then t else x_suf u)
        (rem - fpTerm FP_P (D (a + (j + 1))) sj t)))
      calc cyEn128Fresh (b - a) + ((∑ t ∈ Finset.Icc lo hi, int128IterCostGen D a j childCost x_suf sj rem t) + cyEn128TailUp) + cyEn128EdgeStep
          ≤ cyEn128Fresh (b - a) + (((Finset.Icc lo hi).card * cyEn128TryFailCost +
              ∑ t ∈ S_pass, (cyEn128TryInt + childCost (fun u => if u = j + 1 then t else x_suf u)
                (rem - fpTerm FP_P (D (a + (j + 1))) sj t))) + cyEn128TailUp) + cyEn128EdgeStep :=
            Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right hsum_split cyEn128TailUp) (cyEn128Fresh (b - a))) cyEn128EdgeStep
        _ ≤ cyEn128Fresh (b - a) + (S_pass.card * cyEn128TryFailCost + 3 * cyEn128TryFailCost +
              ∑ t ∈ S_pass, (cyEn128TryInt + childCost (fun u => if u = j + 1 then t else x_suf u)
                (rem - fpTerm FP_P (D (a + (j + 1))) sj t)) + cyEn128TailUp) + cyEn128EdgeStep := by
            exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right hsum_all cyEn128TailUp) (cyEn128Fresh (b - a))) cyEn128EdgeStep
        _ = (cyEn128Fresh (b - a) + cyEn128TailUp + 3 * cyEn128TryFailCost + cyEn128EdgeStep) +
              (S_pass.card * cyEn128TryFailCost +
                ∑ t ∈ S_pass, (cyEn128TryInt + childCost (fun u => if u = j + 1 then t else x_suf u)
                  (rem - fpTerm FP_P (D (a + (j + 1))) sj t))) := by ring
        _ ≤ cyEn128Node (b - a) + ∑ t ∈ S_pass, (cyEn128EdgeStep + childCost (fun u => if u = j + 1 then t else x_suf u)
              (rem - fpTerm FP_P (D (a + (j + 1))) sj t)) := by rw [← hsum_edge]; exact Nat.add_le_add_right hnode_ge _
    have hchild_u : ∀ t ∈ S_pass,
        let rem' := rem - fpTerm FP_P (D (a + (j + 1))) sj t
        0 < rem' ∧
        lam * (fpPadRem FP_P D a (j + 1) rem' / Rtop) ≤
          lam * u_hi - (ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ))) * ((t : ℝ) + sh) ^ 2 := by
      intro t ht
      have hrem'_pos : 0 < rem - fpTerm FP_P (D (a + (j + 1))) sj t := lt_of_lt_of_le Int.zero_lt_one (Finset.mem_filter.mp ht).2
      have hst := fpPadRem_u_step (P := FP_P) (D := D) (a := a) (r := j + 1) (q := b - a)
        (rem := rem) (sj := sj) (xr := t) hRtop hDr_pos (fun l hl => harith.hD_pos (Nat.lt_trans hl hrq)) hrem'_pos
      refine ⟨hrem'_pos, ?_⟩
      have hst2 := hst.2.2; rw [← hsh_eq, ← hRtop_eq, ← huhi_eq] at hst2
      have hmul := mul_le_mul_of_nonneg_left hst2 hlam_pos.le
      have halg : lam * (u_hi - ((t : ℝ) - -sh) ^ 2 / (Real.sqrt (Rtop / (D (a + (j + 1)) : ℝ))) ^ 2) =
          lam * u_hi - (ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ))) * ((t : ℝ) + sh) ^ 2 := by
        rw [Real.sq_sqrt (div_nonneg hRtop_pos'.le hDr_R.le)]
        have hlam_term : lam * (((t : ℝ) - -sh) ^ 2 / (Rtop / (D (a + (j + 1)) : ℝ))) =
            ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ)) * ((t : ℝ) + sh) ^ 2 := by
          rw [hlam_eq]; field_simp [hRtop_pos'.ne', hDr_R.ne', hDa_R.ne']; ring
        linarith only [show lam * (u_hi - ((t : ℝ) - -sh) ^ 2 / (Rtop / (D (a + (j + 1)) : ℝ))) =
          lam * u_hi - lam * (((t : ℝ) - -sh) ^ 2 / (Rtop / (D (a + (j + 1)) : ℝ))) by ring, hlam_term]
      linarith only [hmul, halg]
    have hweight_tot : ((cyEn128Node (b - a) + ∑ t ∈ S_pass, (cyEn128EdgeStep + childCost (fun u => if u = j + 1 then t else x_suf u)
          (rem - fpTerm FP_P (D (a + (j + 1))) sj t)) : Nat) : ℝ) ≤
        fp128ChernoffWeight D a (b - a) ch (j + 1) x_suf rem := by
      have hsum_real : ((∑ t ∈ S_pass, (cyEn128EdgeStep + childCost (fun u => if u = j + 1 then t else x_suf u)
            (rem - fpTerm FP_P (D (a + (j + 1))) sj t)) : Nat) : ℝ) ≤
          ∑ t ∈ S_pass, fp128ChernoffWeight D a (b - a) ch j (fun u => if u = j + 1 then t else x_suf u)
            (rem - fpTerm FP_P (D (a + (j + 1))) sj t) := by
        rw [Nat.cast_sum]; refine Finset.sum_le_sum fun t ht => ?_; dsimp only [childCost]
        exact fp128ChernoffCost_add_edge_le (ch := ch) (fun l hl => harith.hD_pos hl) hRtop (by omega) (hchild_u t ht).1
      rw [Nat.cast_add]
      by_cases hzero : ∀ u, j + 1 < u → u < b - a → x_suf u = 0
      · have hsj0 : sj = 0 := by
          dsimp only [sj]; unfold fpSj
          exact Finset.sum_eq_zero fun t ht => by rw [Finset.mem_Ico] at ht; rw [hzero t (by omega) ht.2, zero_mul]
        have hsh0 : sh = 0 := by rw [hsh_eq, hsj0]; simp
        have hsum_split0 :
            ∑ t ∈ S_pass, fp128ChernoffWeight D a (b - a) ch j (fun u => if u = j + 1 then t else x_suf u)
              (rem - fpTerm FP_P (D (a + (j + 1))) sj t) ≤
            2 * (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffSR ch.fZ ch.fP j +
            (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffHR ch.fZ (j + 1) * (2 * ch.fP (j + 1)) := by
          have h0_term : ∀ t ∈ S_pass, t = 0 →
              fp128ChernoffWeight D a (b - a) ch j (fun u => if u = j + 1 then t else x_suf u)
                (rem - fpTerm FP_P (D (a + (j + 1))) sj t) ≤
              2 * (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffSR ch.fZ ch.fP j := by
            intro t ht ht0; subst ht0
            have hall0 : ∀ u, j < u → u < b - a → (if u = j + 1 then (0 : Int) else x_suf u) = 0 := fun u hu1 hu2 => by
              by_cases heq : u = j + 1
              · simp [heq]
              · simp [heq, hzero u (by omega) hu2]
            unfold fp128ChernoffWeight; rw [ite_eq_left hall0, ← hRtop_eq, ← hlam_eq]
            have hu_le : lam * (fpPadRem FP_P D a (j + 1) (rem - fpTerm FP_P (D (a + (j + 1))) sj 0) / Rtop) ≤ lam * u_hi := by
              have h1 := (hchild_u 0 ht).2; rw [hsh0, Int.cast_zero, zero_add, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at h1; exact h1
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu_le) (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
              (le_trans zero_le_one (chernoffSR_ge_one ch.fZ ch.fP ch.hfZ_nn ch.hfP_nn j))
          have hnz_term : ∀ t ∈ S_pass.erase 0,
              fp128ChernoffWeight D a (b - a) ch j (fun u => if u = j + 1 then t else x_suf u)
                (rem - fpTerm FP_P (D (a + (j + 1))) sj t) ≤
              (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffHR ch.fZ (j + 1) *
                Real.exp (-(ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ))) * (t : ℝ) ^ 2) := by
            intro t ht
            have ht_ne : t ≠ 0 := (Finset.mem_erase.mp ht).1
            have ht_in : t ∈ S_pass := (Finset.mem_erase.mp ht).2
            have hnot0 : ¬∀ u, j < u → u < b - a → (if u = j + 1 then t else x_suf u) = 0 := fun h => by
              have := h (j + 1) (Nat.lt_succ_self j) hrq; simp [ht_ne] at this
            unfold fp128ChernoffWeight; rw [ite_eq_right hnot0, ← hRtop_eq, ← hlam_eq]
            have h1 := (hchild_u t ht_in).2; rw [hsh0, add_zero] at h1
            have hexp_le := Real.exp_le_exp.mpr h1
            rw [Real.exp_sub, div_eq_mul_inv (Real.exp (lam * u_hi)), ← Real.exp_neg] at hexp_le
            have hmul2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg (cyEn128Node (b - a))))
              (le_trans zero_le_one (chernoffHR_ge_one ch.fZ ch.hfZ_nn (j + 1)))
            have hrew : (cyEn128Node (b - a) : ℝ) * (Real.exp (lam * u_hi) *
                  Real.exp (-(ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ)) * (t : ℝ) ^ 2))) * chernoffHR ch.fZ (j + 1) =
                (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffHR ch.fZ (j + 1) *
                  Real.exp (-(ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ))) * (t : ℝ) ^ 2) := by
              rw [show -(ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ)) * (t : ℝ) ^ 2) =
                    -(ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ))) * (t : ℝ) ^ 2 by ring]; ring
            linarith only [hmul2, hrew]
          have hnz_sum : ∑ t ∈ S_pass.erase 0,
              fp128ChernoffWeight D a (b - a) ch j (fun u => if u = j + 1 then t else x_suf u)
                (rem - fpTerm FP_P (D (a + (j + 1))) sj t) ≤
              (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffHR ch.fZ (j + 1) * (2 * ch.fP (j + 1)) := by
            have h1 := Finset.sum_le_sum hnz_term; rw [← Finset.mul_sum] at h1
            have h2 := finset_sum_ne_zero_exp_neg_sq_le_two_fP128 (mul_pos ch.hc_pos (div_pos hDr_R hDa_R)) S_pass
            have h3 : theta3 (ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ))) - 1 ≤ 2 * ch.fP (j + 1) := by have := ch.hfP (j + 1) hrq; linarith only [this]
            exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3)
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) (le_trans zero_le_one (chernoffHR_ge_one ch.fZ ch.hfZ_nn (j + 1)))))
          by_cases h0m : (0 : ℤ) ∈ S_pass
          · rw [← Finset.add_sum_erase _ _ h0m]; linarith only [h0_term 0 h0m rfl, hnz_sum]
          · rw [← Finset.erase_eq_of_notMem h0m]
            have hS_nn : 0 ≤ 2 * (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffSR ch.fZ ch.fP j :=
              mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Real.exp_pos _).le)
                (le_trans zero_le_one (chernoffSR_ge_one ch.fZ ch.fP ch.hfZ_nn ch.hfP_nn j))
            linarith only [hnz_sum, hS_nn]
        unfold fp128ChernoffWeight; rw [ite_eq_left hzero, ← hRtop_eq, ← hlam_eq, ← huhi_eq]; simp only [chernoffSR]
        have hN_nn : (0 : ℝ) ≤ (cyEn128Node (b - a) : ℝ) := Nat.cast_nonneg _
        have hm1 := mul_le_mul_of_nonneg_left hexp_ge1 hN_nn
        have hrew : 2 * (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) *
              (1 + chernoffSR ch.fZ ch.fP j + ch.fP (j + 1) * chernoffHR ch.fZ (j + 1)) =
            2 * ((cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi)) +
            2 * (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffSR ch.fZ ch.fP j +
            (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffHR ch.fZ (j + 1) * (2 * ch.fP (j + 1)) := by ring
        linarith only [hsum_real, hsum_split0, hm1, hN_nn, hrew]
      · have hnz_all : ∀ t ∈ S_pass,
            fp128ChernoffWeight D a (b - a) ch j (fun u => if u = j + 1 then t else x_suf u)
              (rem - fpTerm FP_P (D (a + (j + 1))) sj t) ≤
            (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffHR ch.fZ (j + 1) *
              Real.exp (-(ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ))) * ((t : ℝ) + sh) ^ 2) := by
          intro t ht
          have hnot0 : ¬∀ u, j < u → u < b - a → (if u = j + 1 then t else x_suf u) = 0 := fun h => by
            apply hzero; intro u hu1 hu2; have := h u (by omega) hu2; simp [show u ≠ j + 1 by omega] at this; exact this
          unfold fp128ChernoffWeight; rw [ite_eq_right hnot0, ← hRtop_eq, ← hlam_eq]
          have hexp_le := Real.exp_le_exp.mpr (hchild_u t ht).2
          rw [Real.exp_sub, div_eq_mul_inv (Real.exp (lam * u_hi)), ← Real.exp_neg] at hexp_le
          have hmul2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg (cyEn128Node (b - a))))
            (le_trans zero_le_one (chernoffHR_ge_one ch.fZ ch.hfZ_nn (j + 1)))
          have hrew : (cyEn128Node (b - a) : ℝ) * (Real.exp (lam * u_hi) *
                Real.exp (-(ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ)) * ((t : ℝ) + sh) ^ 2))) * chernoffHR ch.fZ (j + 1) =
              (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffHR ch.fZ (j + 1) *
                Real.exp (-(ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ))) * ((t : ℝ) + sh) ^ 2) := by
            rw [show -(ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ)) * ((t : ℝ) + sh) ^ 2) =
                  -(ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ))) * ((t : ℝ) + sh) ^ 2 by ring]; ring
          linarith only [hmul2, hrew]
        have hsum_nz : ∑ t ∈ S_pass,
            fp128ChernoffWeight D a (b - a) ch j (fun u => if u = j + 1 then t else x_suf u)
              (rem - fpTerm FP_P (D (a + (j + 1))) sj t) ≤
            (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffHR ch.fZ (j + 1) * ch.fZ (j + 1) := by
          have h1 := Finset.sum_le_sum hnz_all; rw [← Finset.mul_sum] at h1
          have h2 := finset_sum_exp_neg_sq_le_theta3 (mul_pos ch.hc_pos (div_pos hDr_R hDa_R)) sh S_pass
          exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (ch.hfZ (j + 1) hrq))
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) (le_trans zero_le_one (chernoffHR_ge_one ch.fZ ch.hfZ_nn (j + 1)))))
        unfold fp128ChernoffWeight; rw [ite_eq_right hzero, ← hRtop_eq, ← hlam_eq, ← huhi_eq]; simp only [chernoffHR]
        have hm1 := mul_le_mul_of_nonneg_left hexp_ge1 (Nat.cast_nonneg (cyEn128Node (b - a)) : (0 : ℝ) ≤ _)
        have hrew : (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * (1 + ch.fZ (j + 1) * chernoffHR ch.fZ (j + 1)) =
            (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) +
            (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffHR ch.fZ (j + 1) * ch.fZ (j + 1) := by ring
        linarith only [hsum_real, hsum_nz, hm1, hrew]
    have hcy_le : cyEn128Fresh (b - a) + ((∑ t ∈ Finset.Icc lo hi, int128IterCostGen D a j childCost x_suf sj rem t) + cyEn128TailUp) ≤
        fp128ChernoffCost D a (b - a) ch (j + 1) x_suf rem :=
      Nat.le_sub_of_add_le (le_trans hsum_le_edge (Nat.le_floor hweight_tot))
    refine ⟨sf, bRem1, bX1, (r_fr.thenDo r_lp).mono hcy_le hcy_le, hregsf, hmem2.trans hmem_lp, hlt_f, heq_f, hbrf, hbxf, hbInv1, hble1, ?_⟩
    intro y hy_u hy_nz hy_tree
    have hterm_lt : fpTerm FP_P (D (a + (j + 1))) sj (y (j + 1)) < rem := by
      have htail_le := fpTailRho_le_fpRho128 (P := FP_P) (MU := MU) (D := D) (a := a) (s := j + 1) (q := b - a) (x := y) (fun l hl => harith.hD_pos hl)
      have htail_y : fpTailRho FP_P MU D a (j + 1) (b - a) y =
          fpTerm FP_P (D (a + (j + 1))) sj (y (j + 1)) + fpTailRho FP_P MU D a (j + 2) (b - a) x_suf := by
        rw [fpTailRho_succ128 hrq, fpSj_congr_tail128 (fun u hu1 hu2 => hy_u u hu1 hu2),
          fpTailRho_congr128 (fun u hu1 hu2 => hy_u u (by omega) hu2)]
      linarith only [hrem_eq, hy_tree, htail_le, htail_y]
    have hiv := fp_interval_sound_fast hP_ge128 hDr_ge hrem_pos hterm_lt
    exact hmin_lp y hy_u hiv.1 hiv.2 hy_nz hy_tree

/-- **Master Chernoff-Bounded `fp_enum_block128` Theorem (`2085..2531`):**
Runs `fp_enum_block128` in `≤ cyEn128Chernoff (b - a) ch.nodeUB` cycles (35× faster per node than `FP-SlideDual-96`),
returning the exact global `int128` fixed-point minimizer `bestX` and live `bestRemAddr = fpRho bestX`! -/
theorem run_fp_enum_block128_chernoff {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (MU : Nat → Nat → Int) (D : Nat → Int)
    {a b ret : Nat} {s : State}
    (hab : b ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (harith : FPEnum128ArithOk MU D a b)
    (ch : ChernoffProfile (b - a) (fun j => (D (a + j) : ℝ) / (D a : ℝ)))
    (hc55 : ch.c ≤ 55) (hfZ0 : ch.fZ 0 ≤ 1 + 1 / 10000)
    (hRtop_le : fpRTop FP_P D a (b - a) ≤ (1001002 / 1000000 : ℝ) * (D a : ℝ))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_enum_block128))
    (hregs : FPRegs elay.toFPLayout s)
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 b)
    (htone : getS s (elay.slot 20) FP_L_W = 1)
    (hD_mem : ∀ j < b - a, getS s (elay.dAddr (a + j)) FP_L_W = D (a + j))
    (hMU_mem : ∀ i j, i < b - a → j < i → getS s (elay.muAddr (a + i) (a + j)) FP_L_MU = MU (a + i) (a + j)) :
    ∃ (sf : State) (bestX : Nat → Int),
      GuardedRunsLe regions s sf (cyEn128Chernoff (b - a) ch.nodeUB) (cyEn128Chernoff (b - a) ch.nodeUB) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (EnumAllMod elay) ∧
      EnumPtrs elay a b sf ∧
      getS sf elay.bestRemAddr FP_L_W = fpRho FP_P MU D a (b - a) bestX ∧
      (∀ t < b - a, getS sf (elay.bestXAddr t) 2 = bestX t) ∧
      (∃ t < b - a, bestX t ≠ 0) ∧
      (∀ y : Nat → Int, (∃ t < b - a, y t ≠ 0) →
        fpRho FP_P MU D a (b - a) bestX ≤ fpRho FP_P MU D a (b - a) y) := by
  have hq_pos := harith.hq_pos
  have hq_le := harith.hq_le
  have hDa_pos : 0 < D a := by simpa using harith.hD_pos hq_pos
  have hDa_R : (0 : ℝ) < (D a : ℝ) := Int.cast_pos.mpr hDa_pos
  have hrem0_pos : 0 < fpRem0 (D a) := lt_trans hDa_pos (fpRem0_gt hDa_pos)
  have hRtop := fpRTop_pos_of_arith harith
  obtain ⟨s1, r1, hpc1, hregs1, hmem1, hptrs1, hra1, hcur_1, hrem0_1, hbr_1, hremq_1, hbx_1, hnz_1⟩ :=
    run_en128_init elay hq_pos hab hq_le hDa_pos harith.hDa_mul1001_lt hpc hregs hra hx10 hx11 htone (by simpa using hD_mem 0 hq_pos)
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hst1 : Enum128Static elay MU D a b ret s1 := {
    hptrs := hptrs1
    hra := hra1
    htone := by
      have hok : BufOk regions (elay.slot 20) FP_L_W true := by simpa using elay.slot_ok (idx := 20) (w := 1) (by decide)
      rw [hmem1.getS_eq hok.lt_pow64 (fun w hw h => by
        unfold EnumAllMod EnumScratchMod InRange at h; rcases h with (h|h|h|h)|h|h <;>
          (simp [FPLayout.slot, FPLayout.tb] at h hge_eb; first | done | omega)), htone]
    hrem0 := hrem0_1
    hD := fun j hj => by
      have hok := elay.dAddr_ok (j := a + j) (by omega)
      have hge_d : elay.slot 20 + 8 * FP_L_W ≤ elay.dBase := by
        simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
      have hlt_eb : elay.dAddr (a + j) + 8 * FP_L_W ≤ elay.eb := by
        have h1 : (a + j) * (8 * FP_L_W) + 8 * FP_L_W ≤ k * (8 * FP_L_W) := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
        simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dAddr]; omega
      rw [hmem1.getS_eq hok.lt_pow64 (fun w hw h => by
        unfold EnumAllMod EnumScratchMod InRange at h; rcases h with (h|h|h|h)|h|h <;>
          (simp [FPLayout.dAddr, FPLayout.slot, FPLayout.tb] at h hge_d hlt_eb; omega)), hD_mem j hj]
    hMU := fun i j hi hij => by
      have hok := elay.muAddr_ok (a := a + i) (b := a + j) (by omega) (by omega)
      have hge_mu : elay.slot 20 + 8 * FP_L_W ≤ elay.muBase := by
        simp only [FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
      have hlt_eb : ∀ w < FP_L_MU, elay.muAddr (a + i) (a + j) + 8 * w < elay.eb := fun w hw => by
        have hm_lt := elay.muTriIdx_lt (a := a + i) (b := a + j) (by omega) (by omega)
        have h1 : elay.muTriIdx (a + i) (a + j) * FP_L_MU + w < (k * (k - 1) / 2) * FP_L_MU := by have := Nat.mul_le_mul_right FP_L_MU hm_lt; rw [Nat.succ_mul] at this; omega
        have h2 : elay.muTriIdx (a + i) (a + j) * (8 * FP_L_MU) + 8 * w < (k * (k - 1) / 2) * (8 * FP_L_MU) := by have := Nat.mul_le_mul_left 8 h1; linarith
        simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muAddr]; linarith
      rw [hmem1.getS_eq hok.lt_pow64 (fun w hw h => by
        have hlt := hlt_eb w hw; unfold EnumAllMod EnumScratchMod InRange at h
        rcases h with (h|h|h|h)|h|h <;> (simp [FPLayout.muAddr, FPLayout.slot, FPLayout.tb] at h hge_mu hlt; omega)), hMU_mem i j hi hij] }
  have hsub1 : b - a - 1 + 1 = b - a := by omega
  obtain ⟨sf, bestRem1, bestX1, r2, hregsf, hmem2, _, heq_f, hbrf, hbxf, hbInv1, _, hmin1⟩ :=
    run_en128_dfs_chernoff elay MU D hab hret harith ch hfZ0 (b - a - 1) (by omega)
      (fun _ => 0) (fun t => if t = 0 then 1 else 0) (fpRem0 (D a)) (fpRem0 (D a)) s1
      hrem0_pos (by rw [hsub1, fpTailRho_self, sub_zero])
      ⟨hrem0_pos.le, le_rfl, fun hlt => (lt_irrefl _ hlt).elim⟩
      hpc1 hregs1 hst1 hcur_1
      (by simpa only [show ¬∃ t, b - a - 1 < t ∧ t < b - a ∧ (0 : Int) ≠ 0 by intro ⟨t, h1, h2, _⟩; omega, ↓reduceIte] using hnz_1)
      (by simpa only [hsub1] using hremq_1)
      (fun u hu1 hu2 => by omega) hbr_1 hbx_1
  have he0_tree : fpRho FP_P MU D a (b - a) (fun t => if t = 0 then 1 else 0) < fpRem0 (D a) :=
    (fp_e0_in_tree (P := FP_P) (MU := MU) (D := D) (a := a) (q := b - a) hq_pos hDa_pos).2
  have hbest_lt : bestRem1 < fpRem0 (D a) :=
    lt_of_le_of_lt (hmin1 (fun t => if t = 0 then 1 else 0) (fun u hu1 hu2 => by omega) ⟨0, hq_pos, by simp⟩ he0_tree) he0_tree
  obtain ⟨hbest_nz, hbest_eq⟩ := hbInv1.2.2 hbest_lt
  have hmem_all : MemExcept s sf (EnumAllMod elay) := hmem1.trans (hmem2.mono fun _ h => enum128DfsMod_to_all elay (by omega) h)
  have hptrs_f : EnumPtrs elay a b sf := enumPtrs_of_dfsMod128 (by omega) hptrs1 hmem2
  have hroot_le : fp128ChernoffCost D a (b - a) ch (b - a - 1) (fun _ => 0) (fpRem0 (D a)) ≤
      (1057 * cyEn128Node (b - a) * ch.nodeUB + 499) / 500 := by
    unfold fp128ChernoffCost
    have hu_eq : fpPadRem FP_P D a (b - a - 1 + 1) (fpRem0 (D a)) / fpRTop FP_P D a (b - a) = 1 := by
      rw [hsub1]; unfold fpRTop; exact div_self hRtop.ne'
    have hlam_le : ch.c * (fpRTop FP_P D a (b - a) / (D a : ℝ)) ≤ ch.c + 5511 / 100000 := by
      have hrat : fpRTop FP_P D a (b - a) / (D a : ℝ) ≤ 1001002 / 1000000 := (div_le_iff₀ hDa_R).mpr hRtop_le
      have hmul := mul_le_mul_of_nonneg_left hrat ch.hc_pos.le; linarith only [hmul, hc55]
    have hexp_le : Real.exp (ch.c * (fpRTop FP_P D a (b - a) / (D a : ℝ)) * 1) ≤ (1057 / 1000 : ℝ) * Real.exp ch.c := by
      rw [mul_one]
      calc Real.exp (ch.c * (fpRTop FP_P D a (b - a) / (D a : ℝ)))
          ≤ Real.exp (ch.c + 5511 / 100000) := Real.exp_le_exp.mpr hlam_le
        _ = Real.exp ch.c * Real.exp (5511 / 100000) := Real.exp_add _ _
        _ ≤ Real.exp ch.c * (1057 / 1000) := mul_le_mul_of_nonneg_left exp_5511_100000_le1057 (Real.exp_pos _).le
        _ = (1057 / 1000) * Real.exp ch.c := mul_comm _ _
    have hw_le : fp128ChernoffWeight D a (b - a) ch (b - a - 1) (fun _ => 0) (fpRem0 (D a)) ≤
        ((1057 * cyEn128Node (b - a) * ch.nodeUB : Nat) : ℝ) / 500 := by
      unfold fp128ChernoffWeight; rw [ite_eq_left (fun _ _ _ => rfl), hu_eq]
      have hS_nn := le_trans zero_le_one (chernoffSR_ge_one ch.fZ ch.fP ch.hfZ_nn ch.hfP_nn (b - a - 1))
      have h1 : 2 * (cyEn128Node (b - a) : ℝ) * Real.exp (ch.c * (fpRTop FP_P D a (b - a) / (D a : ℝ)) * 1) *
            chernoffSR ch.fZ ch.fP (b - a - 1) ≤
          2 * (cyEn128Node (b - a) : ℝ) * ((1057 / 1000 : ℝ) * Real.exp ch.c) * chernoffSR ch.fZ ch.fP (b - a - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) hS_nn
      have h2 : 2 * (cyEn128Node (b - a) : ℝ) * ((1057 / 1000 : ℝ) * Real.exp ch.c) * chernoffSR ch.fZ ch.fP (b - a - 1) =
          (1057 / 500 : ℝ) * (cyEn128Node (b - a) : ℝ) * (Real.exp ch.c * chernoffSR ch.fZ ch.fP (b - a - 1)) := by ring
      have h3 := mul_le_mul_of_nonneg_left ch.hnodeUB (by positivity : (0 : ℝ) ≤ (1057 / 500 : ℝ) * (cyEn128Node (b - a) : ℝ))
      have h4 : (1057 / 500 : ℝ) * (cyEn128Node (b - a) : ℝ) * (ch.nodeUB : ℝ) = ((1057 * cyEn128Node (b - a) * ch.nodeUB : Nat) : ℝ) / 500 := by push_cast; ring
      linarith only [h1, h2, h3, h4]
    have hfl_le : Nat.floor (fp128ChernoffWeight D a (b - a) ch (b - a - 1) (fun _ => 0) (fpRem0 (D a))) ≤
        (1057 * cyEn128Node (b - a) * ch.nodeUB + 499) / 500 := by
      have hdiv : ((1057 * cyEn128Node (b - a) * ch.nodeUB : Nat) : ℝ) / 500 ≤ (((1057 * cyEn128Node (b - a) * ch.nodeUB + 499) / 500 : Nat) : ℝ) := by
        have hN : 1057 * cyEn128Node (b - a) * ch.nodeUB ≤ 500 * ((1057 * cyEn128Node (b - a) * ch.nodeUB + 499) / 500) := by omega
        have hR : ((1057 * cyEn128Node (b - a) * ch.nodeUB : Nat) : ℝ) ≤ 500 * (((1057 * cyEn128Node (b - a) * ch.nodeUB + 499) / 500 : Nat) : ℝ) := by exact_mod_cast hN
        linarith only [hR]
      exact Nat.floor_le_of_le (hw_le.trans hdiv)
    exact Nat.sub_le_of_le_add (le_trans hfl_le (Nat.le_add_right _ _))
  have hcy_all : cyEn128Init (b - a) + fp128ChernoffCost D a (b - a) ch (b - a - 1) (fun _ => 0) (fpRem0 (D a)) ≤
      cyEn128Chernoff (b - a) ch.nodeUB := Nat.add_le_add_left hroot_le _
  refine ⟨sf, bestX1, (r1.thenDo r2).mono hcy_all hcy_all, heq_f hsub1, hregsf, hmem_all, hptrs_f,
    hbrf.trans hbest_eq.symm, hbxf, hbest_nz, ?_⟩
  intro y hy_nz; rw [hbest_eq]
  by_cases hlt : fpRho FP_P MU D a (b - a) y < fpRem0 (D a)
  · exact hmin1 y (fun u hu1 hu2 => by omega) hy_nz hlt
  · exact le_trans hbInv1.2.1 (not_lt.mp hlt)

end HermiteSVP.Gen

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

namespace HermiteSVP.Gen.Compact

open HermiteSVP.Gen

open scoped BigOperators Classical
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas

/-! ## Section 1: Exact Per-Node Cycle Cost & Total Chernoff Cycle Bound -/

/-- Overhead paid on each passing child edge (`tryFail` + `tryInt`). -/
def cyEn128EdgeStep : Nat := cyEn128TryFailCost + cyEn128TryInt

/-- Unified per-node cycle constant for `fp_enum_block128` (`≈ 3.2M` cycles at `q = 104`). -/
def cyEn128Node (q : Nat) : Nat :=
  max (cyEn128Fresh q + cyEn128TailUp + 3 * cyEn128TryFailCost + cyEn128EdgeStep)
      (cyEn128Fresh q + cyEn128TailUp + 4 * cyEn128TryLeaf q + 100 + cyEn128EdgeStep)

/-- Total Chernoff cycle bound for `fp_enum_block128` (`≤ cyEn128Init q + (1057/500) * cyEn128Node q * nodeUB`). -/
def cyEn128Chernoff (q nodeUB : Nat) : Nat :=
  cyEn128Init q + (1057 * cyEn128Node q * nodeUB + 499) / 500

theorem cyEn128Node_mono {q₁ q₂ : Nat} (h : q₁ ≤ q₂) : cyEn128Node q₁ ≤ cyEn128Node q₂ := by
  unfold cyEn128Node cyEn128Fresh cyEn128FreshSj cyEn128TryLeaf cyEn128Leaf
  have h1 : q₁ * cyEn128SjStep ≤ q₂ * cyEn128SjStep := Nat.mul_le_mul_right _ h
  omega

theorem cyEn128Init_mono {q₁ q₂ : Nat} (h : q₁ ≤ q₂) : cyEn128Init q₁ ≤ cyEn128Init q₂ := by
  unfold cyEn128Init; omega

theorem cyEn128Chernoff_mono {q₁ q₂ n₁ n₂ : Nat} (hq : q₁ ≤ q₂) (hn : n₁ ≤ n₂) :
    cyEn128Chernoff q₁ n₁ ≤ cyEn128Chernoff q₂ n₂ := by
  unfold cyEn128Chernoff
  have hi := cyEn128Init_mono hq
  have hnode := cyEn128Node_mono hq
  have hmul : 1057 * cyEn128Node q₁ * n₁ ≤ 1057 * cyEn128Node q₂ * n₂ :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 1057 hnode) hn
  have hdiv : (1057 * cyEn128Node q₁ * n₁ + 499) / 500 ≤ (1057 * cyEn128Node q₂ * n₂ + 499) / 500 :=
    Nat.div_le_div_right (by omega)
  omega

/-! ## Section 2: `exp(11/100) ≤ 9/8` & Symmetry-Breaking Gaussian Sum -/

private theorem exp_5511_100000_le1057 : Real.exp ((5511 : ℝ) / 100000) ≤ (1057 : ℝ) / 1000 := by
  have h1 := exp_le_expUpperRat (by norm_num : (0 : Rat) ≤ (5511 : Rat) / 100000) 10 0 (by decide) (by norm_num)
  have h2 : expUpperRat 10 0 ((5511 : Rat) / 100000) ≤ (1057 : Rat) / 1000 := by
    norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]
  have h2R : (expUpperRat 10 0 ((5511 : Rat) / 100000) : ℝ) ≤ ((1057 : Rat) / 1000 : Rat) := by exact_mod_cast h2
  have h1' : Real.exp ((5511 : ℝ) / 100000) ≤ (expUpperRat 10 0 ((5511 : Rat) / 100000) : ℝ) := by
    simpa [Rat.cast_div, Rat.cast_ofNat] using h1
  have hE : (((1057 : Rat) / 1000 : Rat) : ℝ) = (1057 : ℝ) / 1000 := by norm_num
  linarith

private theorem finset_sum_ne_zero_exp_neg_sq_le_two_fP128 {a : ℝ} (ha : 0 < a) (S : Finset ℤ) :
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
      have hcast : ((t.toNat : ℕ) : ℝ) = (t : ℝ) := by have hI : (t.toNat : Int) = t := Int.toNat_of_nonneg (by omega); exact_mod_cast hI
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
      have hcast : (((-t).toNat : ℕ) : ℝ) = -(t : ℝ) := by have hI : ((-t).toNat : Int) = -t := Int.toNat_of_nonneg (by omega); exact_mod_cast hI
      rw [hcast, neg_sq]
    rw [heq]; exact finset_sum_pos_exp_neg_sq_le_theta3 ha Nneg fun k hk => by
      rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩; simp only [Sneg, Finset.mem_filter] at ht; omega
  linarith

/-! ## Section 3: Master Chernoff-Weighted DFS & Block Enumeration Theorems -/

private noncomputable def fp128ChernoffWeight (D : Nat → Int) (a q : Nat)
    (ch : ChernoffProfile q (fun j => (D (a + j) : ℝ) / (D a : ℝ)))
    (r : Nat) (x_suf : Nat → Int) (rem : Int) : ℝ :=
  let lam := ch.c * (fpRTop FP_P D a q / (D a : ℝ))
  let u := fpPadRem FP_P D a (r + 1) rem / fpRTop FP_P D a q
  if ∀ t, r < t → t < q → x_suf t = 0 then
    2 * (cyEn128Node q : ℝ) * Real.exp (lam * u) * chernoffSR ch.fZ ch.fP r
  else
    (cyEn128Node q : ℝ) * Real.exp (lam * u) * chernoffHR ch.fZ (r + 1)

private noncomputable def fp128ChernoffCost (D : Nat → Int) (a q : Nat)
    (ch : ChernoffProfile q (fun j => (D (a + j) : ℝ) / (D a : ℝ)))
    (r : Nat) (x_suf : Nat → Int) (rem : Int) : Nat :=
  Nat.floor (fp128ChernoffWeight D a q ch r x_suf rem) - cyEn128EdgeStep

private theorem fpRTop_pos_of_arith {MU : Nat → Nat → Int} {D : Nat → Int} {a b : Nat}
    (harith : FPEnum128ArithOk MU D a b) : 0 < fpRTop FP_P D a (b - a) := by
  have hDa_pos : 0 < D a := by simpa using harith.hD_pos harith.hq_pos
  have hrem0_pos : 0 < fpRem0 (D a) := lt_trans hDa_pos (fpRem0_gt hDa_pos)
  unfold fpRTop
  exact lt_of_lt_of_le (Int.cast_pos.mpr hrem0_pos) (fpPadRem_ge_rem (fun j hj => harith.hD_pos hj))

private theorem fp128ChernoffWeight_ge_node {D : Nat → Int} {a q r : Nat}
    {ch : ChernoffProfile q (fun j => (D (a + j) : ℝ) / (D a : ℝ))}
    {x_suf : Nat → Int} {rem : Int}
    (hD : ∀ j < q, 0 < D (a + j)) (hRtop : 0 < fpRTop FP_P D a q) (hrq : r < q) (hrem : 0 < rem) :
    (cyEn128Node q : ℝ) ≤ fp128ChernoffWeight D a q ch r x_suf rem := by
  have hDa : (0 : ℝ) < (D a : ℝ) := by exact_mod_cast (by simpa using hD 0 (by omega))
  have hpad : (0 : ℝ) < fpPadRem FP_P D a (r + 1) rem :=
    lt_of_lt_of_le (Int.cast_pos.mpr hrem) (fpPadRem_ge_rem (fun j hj => hD j (by omega)))
  have hexp : 1 ≤ Real.exp (ch.c * (fpRTop FP_P D a q / (D a : ℝ)) *
      (fpPadRem FP_P D a (r + 1) rem / fpRTop FP_P D a q)) :=
    Real.one_le_exp (mul_nonneg (mul_nonneg ch.hc_pos.le (div_nonneg hRtop.le hDa.le)) (div_nonneg hpad.le hRtop.le))
  have hN : (0 : ℝ) ≤ (cyEn128Node q : ℝ) := Nat.cast_nonneg _
  unfold fp128ChernoffWeight
  split_ifs
  · have hS := chernoffSR_ge_one ch.fZ ch.fP ch.hfZ_nn ch.hfP_nn r
    nlinarith [mul_nonneg hN (le_trans zero_le_one hexp)]
  · have hH := chernoffHR_ge_one ch.fZ ch.hfZ_nn (r + 1)
    nlinarith [mul_nonneg hN (le_trans zero_le_one hexp)]

private theorem fp128ChernoffCost_add_edge_le {D : Nat → Int} {a q r : Nat}
    {ch : ChernoffProfile q (fun j => (D (a + j) : ℝ) / (D a : ℝ))}
    {x_suf : Nat → Int} {rem : Int}
    (hD : ∀ j < q, 0 < D (a + j)) (hRtop : 0 < fpRTop FP_P D a q) (hrq : r < q) (hrem : 0 < rem) :
    ((cyEn128EdgeStep + fp128ChernoffCost D a q ch r x_suf rem : Nat) : ℝ) ≤
      fp128ChernoffWeight D a q ch r x_suf rem := by
  have hge := fp128ChernoffWeight_ge_node (ch := ch) (x_suf := x_suf) hD hRtop hrq hrem
  have hEdge_le : cyEn128EdgeStep ≤ cyEn128Node q := by unfold cyEn128Node; omega
  have hEdge_le_fl : cyEn128EdgeStep ≤ Nat.floor (fp128ChernoffWeight D a q ch r x_suf rem) :=
    le_trans hEdge_le (Nat.le_floor hge)
  unfold fp128ChernoffCost
  rw [Nat.add_sub_of_le hEdge_le_fl]
  exact Nat.floor_le (le_trans (Nat.cast_nonneg _) hge)

private theorem run_en128_dfs_chernoff {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (MU : Nat → Nat → Int) (D : Nat → Int)
    {a b ret : Nat}
    (hab : b ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (harith : FPEnum128ArithOk MU D a b)
    (ch : ChernoffProfile (b - a) (fun j => (D (a + j) : ℝ) / (D a : ℝ)))
    (hfZ0 : ch.fZ 0 ≤ 1 + 1 / 10000) :
    ∀ (r : Nat), r < b - a →
      ∀ (x_suf bestX0 : Nat → Int) (rem bestRem0 : Int) (s : State),
        0 < rem →
        rem = fpRem0 (D a) - fpTailRho FP_P MU D a (r + 1) (b - a) x_suf →
        BestInv128 MU D a (b - a) bestRem0 bestX0 →
        s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_fresh) →
        FPRegs elay.toFPLayout s →
        Enum128Static elay MU D a b ret s →
        rdW s (elay.eb + 24) = BitVec.ofNat 64 r →
        rdW s (elay.nzAddr r) = BitVec.ofNat 64 (if ∃ t, r < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0) →
        getS s (elay.remAddr (r + 1)) FP_L_W = rem →
        (∀ u, r < u → u < b - a → getS s (elay.xAddr u) 2 = x_suf u) →
        getS s elay.bestRemAddr FP_L_W = bestRem0 →
        (∀ t < b - a, getS s (elay.bestXAddr t) 2 = bestX0 t) →
        ∃ (sf : State) (bestRem1 : Int) (bestX1 : Nat → Int),
          GuardedRunsLe regions s sf
            (fp128ChernoffCost D a (b - a) ch r x_suf rem)
            (fp128ChernoffCost D a (b - a) ch r x_suf rem) ∧
          FPRegs elay.toFPLayout sf ∧
          MemExcept s sf (Enum128DfsMod elay r) ∧
          (r + 1 < b - a →
            sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_next) ∧
            rdW sf (elay.eb + 24) = BitVec.ofNat 64 (r + 1)) ∧
          (r + 1 = b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * ret)) ∧
          getS sf elay.bestRemAddr FP_L_W = bestRem1 ∧
          (∀ t < b - a, getS sf (elay.bestXAddr t) 2 = bestX1 t) ∧
          BestInv128 MU D a (b - a) bestRem1 bestX1 ∧
          bestRem1 ≤ bestRem0 ∧
          (∀ y : Nat → Int,
            (∀ u, r < u → u < b - a → y u = x_suf u) →
            (∃ t < b - a, y t ≠ 0) →
            fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
            bestRem1 ≤ fpRho FP_P MU D a (b - a) y) := by
  classical
  have hP_ge128 : 128 ≤ FP_P := by decide
  obtain ⟨P2R, hP2R_eq⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ FP_P := ⟨_, rfl⟩
  have hRtop := fpRTop_pos_of_arith harith
  have hDa_pos : 0 < D a := by simpa using harith.hD_pos harith.hq_pos
  have hDa_R : (0 : ℝ) < (D a : ℝ) := Int.cast_pos.mpr hDa_pos
  obtain ⟨Rtop, hRtop_eq⟩ : ∃ x : ℝ, x = fpRTop FP_P D a (b - a) := ⟨_, rfl⟩
  have hRtop_pos' : 0 < Rtop := hRtop_eq.symm ▸ hRtop
  obtain ⟨lam, hlam_eq⟩ : ∃ x : ℝ, x = ch.c * (Rtop / (D a : ℝ)) := ⟨_, rfl⟩
  have hlam_pos : 0 < lam := by rw [hlam_eq]; exact mul_pos ch.hc_pos (div_pos hRtop_pos' hDa_R)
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
      have hnn := fpTailRho_nonneg (P := FP_P) (MU := MU) (D := D) (a := a) (r := 1) (q := b - a) (fun j _ hj => harith.hD_pos hj) x_suf
      linarith [harith.hrem0_ratio 0 hrq]
    let sj := fpSj MU a 0 (b - a) x_suf
    obtain ⟨sh, hsh_eq⟩ : ∃ x : ℝ, x = (sj : ℝ) / (2 : ℝ) ^ FP_P := ⟨_, rfl⟩
    let lo := fpLoFast FP_P (D (a + 0)) rem sj
    let hi := fpHiFast FP_P (D (a + 0)) rem sj
    obtain ⟨s2, r_fr, hpc2, hregs2, hmem2, hst2, hcur2, hlo2, hhi2, hnz2, hsj2, hrem2, hxu2, hbr2, hbx2⟩ :=
      run_en128_fresh_pair elay hrq hab harith hrem_pos hrem_eq hpc hregs hst hcur hnz hrem_mem hx_mem hbr_mem hbx_mem
    have hlo_le_hi : lo ≤ hi := fpLoFast_le_fpHiFast
    have hcard_eq : (hi + 1 - lo).toNat = (Finset.Icc lo hi).card := by rw [Int.card_Icc]
    obtain ⟨sf, bRem1, bX1, r_lp, hregsf, hmem_lp, hlt_f, heq_f, hbrf, hbxf, hbInv1, hble1, hmin_lp⟩ :=
      run_en128_leaf_loop elay hrq hab hret harith hrem_pos hrem_eq rfl
        (Finset.Icc lo hi).card lo s2 bestRem0 bestX0 le_rfl (Int.le_add_one hlo_le_hi) hcard_eq
        hbest0 hpc2 hregs2 hst2 hcur2 hlo2 hhi2 hnz2 hsj2 hrem2 hxu2 hbr2 hbx2
    let S_pass : Finset ℤ := (Finset.Icc lo hi).filter (fun t => 1 ≤ rem - fpTerm FP_P (D (a + 0)) sj t)
    have hcard3 : (Finset.Icc lo hi).card ≤ S_pass.card + 3 :=
      fp_card_Icc_le_pass_add_three_fast hP_ge128 hDr_ge hrem_pos hrem_lt_D
    obtain ⟨u0, hu0_eq⟩ : ∃ x : ℝ, x = fpPadRem FP_P D a 1 rem / Rtop := ⟨_, rfl⟩
    have hu0_pos : 0 < u0 := by
      rw [hu0_eq]; exact div_pos (lt_of_lt_of_le (Int.cast_pos.mpr hrem_pos) (fpPadRem_ge_rem (fun j hj => harith.hD_pos (by omega)))) hRtop_pos'
    have hexp_ge1 : 1 ≤ Real.exp (lam * u0) := Real.one_le_exp (mul_nonneg hlam_pos.le hu0_pos.le)
    have hSpass_le : (S_pass.card : ℝ) ≤ Real.exp (lam * u0) * (1 + 1 / 10000) := by
      have hstep : ∀ t ∈ S_pass, ((t : ℝ) + sh) ^ 2 * ((D (a + 0) : ℝ) / Rtop) ≤ u0 := by
        intro t ht
        have h1 : 0 < rem - fpTerm FP_P (D (a + 0)) sj t := lt_of_lt_of_le Int.zero_lt_one (Finset.mem_filter.mp ht).2
        have htm := fp_term_lower_real (P := FP_P) (D_r := D (a + 0)) (sj := sj) (xr := t) hDr_pos
        rw [← hsh_eq, ← hP2R_eq] at htm
        have hpad : fpPadRem FP_P D a 1 rem = (rem : ℝ) + ((D (a + 0) : ℝ) / P2R + 1) := by
          unfold fpPadRem fpDelta; rw [Finset.sum_range_one, ← hP2R_eq]
        have hlt_pad : ((t : ℝ) + sh) ^ 2 * (D (a + 0) : ℝ) < fpPadRem FP_P D a 1 rem := by
          have hrem_gt : (fpTerm FP_P (D (a + 0)) sj t : ℝ) < (rem : ℝ) := Int.cast_lt.mpr (sub_pos.mp h1)
          linarith only [htm, hpad, hrem_gt]
        rw [hu0_eq, mul_div_assoc', div_le_div_iff_of_pos_right hRtop_pos']; exact hlt_pad.le
      have hsum1 : (S_pass.card : ℝ) ≤ ∑ t ∈ S_pass, Real.exp (lam * (u0 - ((t : ℝ) + sh) ^ 2 * ((D (a + 0) : ℝ) / Rtop))) := by
        have hcard_sum : (S_pass.card : ℝ) = ∑ _t ∈ S_pass, (1 : ℝ) := by simp
        rw [hcard_sum]; exact Finset.sum_le_sum fun t ht => Real.one_le_exp (mul_nonneg hlam_pos.le (sub_nonneg.mpr (hstep t ht)))
      have hsum2 : ∑ t ∈ S_pass, Real.exp (lam * (u0 - ((t : ℝ) + sh) ^ 2 * ((D (a + 0) : ℝ) / Rtop))) =
          Real.exp (lam * u0) * ∑ t ∈ S_pass, Real.exp (-(ch.c * ((D (a + 0) : ℝ) / (D a : ℝ))) * ((t : ℝ) + sh) ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_; rw [← Real.exp_add]; apply congrArg Real.exp
        have hlam_mul : lam * (((t : ℝ) + sh) ^ 2 * ((D (a + 0) : ℝ) / Rtop)) =
            ch.c * ((D (a + 0) : ℝ) / (D a : ℝ)) * ((t : ℝ) + sh) ^ 2 := by rw [hlam_eq]; field_simp [hRtop_pos'.ne', hDa_R.ne']
        linarith only [show lam * (u0 - ((t : ℝ) + sh) ^ 2 * ((D (a + 0) : ℝ) / Rtop)) =
          lam * u0 - lam * (((t : ℝ) + sh) ^ 2 * ((D (a + 0) : ℝ) / Rtop)) by ring, hlam_mul]
      have hth := finset_sum_exp_neg_sq_le_theta3 (a := ch.c * ((D (a + 0) : ℝ) / (D a : ℝ)))
        (mul_pos ch.hc_pos (div_pos hDr_R hDa_R)) sh S_pass
      have hth3 : theta3 (ch.c * ((D (a + 0) : ℝ) / (D a : ℝ))) ≤ 1 + 1 / 10000 := (ch.hfZ 0 hrq).trans hfZ0
      have hmul := mul_le_mul_of_nonneg_left (hth.trans hth3) (Real.exp_pos (lam * u0)).le
      linarith only [hsum1, hsum2, hmul]
    have htot_le : ((cyEn128Fresh (b - a) + ((Finset.Icc lo hi).card * cyEn128TryLeaf (b - a) + cyEn128TailUp) + cyEn128EdgeStep : Nat) : ℝ) ≤
        fp128ChernoffWeight D a (b - a) ch 0 x_suf rem := by
      have hnode_ge : (cyEn128Fresh (b - a) + cyEn128TailUp + 4 * cyEn128TryLeaf (b - a) + 100 + cyEn128EdgeStep : Nat) ≤ cyEn128Node (b - a) := le_max_right _ _
      have hnode_geR : ((cyEn128Fresh (b - a) + cyEn128TailUp + 4 * cyEn128TryLeaf (b - a) + 100 + cyEn128EdgeStep : Nat) : ℝ) ≤ (cyEn128Node (b - a) : ℝ) := by exact_mod_cast hnode_ge
      have hcard_R : ((Finset.Icc lo hi).card : ℝ) ≤ (S_pass.card : ℝ) + 3 := by exact_mod_cast hcard3
      have hleaf_nn : (0 : ℝ) ≤ (cyEn128TryLeaf (b - a) : ℝ) := Nat.cast_nonneg _
      have hleaf_le_nat : cyEn128TryLeaf (b - a) ≤ 1000000 := by
        have hq_le := harith.hq_le
        unfold cyEn128TryLeaf cyEn128TryPass cyEn128TryFail cyEn128Leaf cyEn128Next
        unfold FP_MAX_Q at hq_le
        unfold FP_L_W FP_P_WORDS
        omega
      have hleaf_le : (cyEn128TryLeaf (b - a) : ℝ) ≤ 1000000 := by exact_mod_cast hleaf_le_nat
      have hEps : (1 / 10000 : ℝ) * (cyEn128TryLeaf (b - a) : ℝ) ≤ 100 := by
        have h := mul_le_mul_of_nonneg_left hleaf_le (by norm_num : (0 : ℝ) ≤ 1 / 10000)
        norm_num at h ⊢
        linarith only [h]
      have hEpsE := mul_le_mul_of_nonneg_left hEps (Real.exp_pos (lam * u0)).le
      have h1 : ((cyEn128Fresh (b - a) + ((Finset.Icc lo hi).card * cyEn128TryLeaf (b - a) + cyEn128TailUp) + cyEn128EdgeStep : Nat) : ℝ) ≤
          ((cyEn128Fresh (b - a) + cyEn128TailUp + 4 * cyEn128TryLeaf (b - a) + 100 + cyEn128EdgeStep : Nat) : ℝ) * Real.exp (lam * u0) := by
        push_cast
        have hm1 := mul_le_mul_of_nonneg_right hcard_R hleaf_nn
        have hm2 := mul_le_mul_of_nonneg_right hSpass_le hleaf_nn
        have hbase_nn : (0 : ℝ) ≤ (cyEn128Fresh (b - a) : ℝ) + (cyEn128TailUp : ℝ) + 3 * (cyEn128TryLeaf (b - a) : ℝ) + (cyEn128EdgeStep : ℝ) := by positivity
        have hm3 := mul_le_mul_of_nonneg_left hexp_ge1 hbase_nn
        linarith only [hm1, hm2, hm3, hEpsE]
      have h2 : (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u0) ≤ fp128ChernoffWeight D a (b - a) ch 0 x_suf rem := by
        unfold fp128ChernoffWeight; rw [← hRtop_eq, ← hlam_eq, ← hu0_eq]; split_ifs
        · simp only [chernoffSR, mul_one]; have hpos : 0 ≤ (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u0) := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le; linarith only [hpos]
        · simp only [chernoffHR, mul_one]; exact le_rfl
      exact h1.trans ((mul_le_mul_of_nonneg_right hnode_geR (Real.exp_pos _).le).trans h2)
    have hcy_le : cyEn128Fresh (b - a) + ((Finset.Icc lo hi).card * cyEn128TryLeaf (b - a) + cyEn128TailUp) ≤
        fp128ChernoffCost D a (b - a) ch 0 x_suf rem := Nat.le_sub_of_add_le (Nat.le_floor htot_le)
    refine ⟨sf, bRem1, bX1, (r_fr.thenDo r_lp).mono hcy_le hcy_le, hregsf, hmem2.trans hmem_lp, hlt_f, heq_f, hbrf, hbxf, hbInv1, hble1, ?_⟩
    intro y hy_u hy_nz hy_tree
    have hterm_lt : fpTerm FP_P (D (a + 0)) sj (y 0) < rem := by
      have hrho_y : fpRho FP_P MU D a (b - a) y = fpTerm FP_P (D (a + 0)) sj (y 0) + fpTailRho FP_P MU D a 1 (b - a) x_suf := by
        unfold fpRho; rw [fpTailRho_succ128 hrq, fpSj_congr_tail128 (fun u hu1 hu2 => hy_u u hu1 hu2),
          fpTailRho_congr128 (fun u hu1 hu2 => hy_u u (by omega) hu2)]
      linarith only [hrem_eq, hy_tree, hrho_y]
    have hiv := fp_interval_sound_fast hP_ge128 hDr_ge hrem_pos hterm_lt
    exact hmin_lp y hy_u hiv.1 hiv.2 hy_nz hy_tree
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    intro hrq x_suf bestX0 rem bestRem0 s hrem_pos hrem_eq hbest0 hpc hregs hst hcur hnz hrem_mem hx_mem hbr_mem hbx_mem
    have hDr_ge : (2 : Int) ^ 64 ≤ D (a + (j + 1)) := harith.hD_ge (j + 1) hrq
    have hDr_pos : 0 < D (a + (j + 1)) := harith.hD_pos hrq
    have hDr_R : (0 : ℝ) < (D (a + (j + 1)) : ℝ) := Int.cast_pos.mpr hDr_pos
    have hrem_lt_D : rem < 2 ^ 14 * D (a + (j + 1)) := by
      have hnn := fpTailRho_nonneg (P := FP_P) (MU := MU) (D := D) (a := a) (r := j + 2) (q := b - a) (fun l _ hl => harith.hD_pos hl) x_suf
      linarith [harith.hrem0_ratio (j + 1) hrq]
    let sj := fpSj MU a (j + 1) (b - a) x_suf
    obtain ⟨sh, hsh_eq⟩ : ∃ x : ℝ, x = (sj : ℝ) / (2 : ℝ) ^ FP_P := ⟨_, rfl⟩
    let lo := fpLoFast FP_P (D (a + (j + 1))) rem sj
    let hi := fpHiFast FP_P (D (a + (j + 1))) rem sj
    obtain ⟨s2, r_fr, hpc2, hregs2, hmem2, hst2, hcur2, hlo2, hhi2, hnz2, hsj2, hrem2, hxu2, hbr2, hbx2⟩ :=
      run_en128_fresh_pair elay hrq hab harith hrem_pos hrem_eq hpc hregs hst hcur hnz hrem_mem hx_mem hbr_mem hbx_mem
    have hlo_le_hi : lo ≤ hi := fpLoFast_le_fpHiFast
    have hcard_eq : (hi + 1 - lo).toNat = (Finset.Icc lo hi).card := by rw [Int.card_Icc]
    let childCost : (Nat → Int) → Int → Nat := fun x_c remc => fp128ChernoffCost D a (b - a) ch j x_c remc
    obtain ⟨sf, bRem1, bX1, r_lp, hregsf, hmem_lp, hlt_f, heq_f, hbrf, hbxf, hbInv1, hble1, hmin_lp⟩ :=
      run_en128_int_loop_gen elay childCost hrq hab hret harith hrem_pos hrem_eq rfl
        (ih_dfs j (Nat.lt_succ_self j) (by omega))
        (Finset.Icc lo hi).card lo s2 bestRem0 bestX0 le_rfl (Int.le_add_one hlo_le_hi) hcard_eq
        hbest0 hpc2 hregs2 hst2 hcur2 hlo2 hhi2 hnz2 hsj2 hrem2 hxu2 hbr2 hbx2
    let S_pass : Finset ℤ := (Finset.Icc lo hi).filter (fun t => 1 ≤ rem - fpTerm FP_P (D (a + (j + 1))) sj t)
    have hcard3 : (Finset.Icc lo hi).card ≤ S_pass.card + 3 :=
      fp_card_Icc_le_pass_add_three_fast hP_ge128 hDr_ge hrem_pos hrem_lt_D
    obtain ⟨u_hi, huhi_eq⟩ : ∃ x : ℝ, x = fpPadRem FP_P D a (j + 2) rem / Rtop := ⟨_, rfl⟩
    have hu_pos : 0 < u_hi := by
      rw [huhi_eq]; exact div_pos (lt_of_lt_of_le (Int.cast_pos.mpr hrem_pos) (fpPadRem_ge_rem (fun l hl => harith.hD_pos (by omega)))) hRtop_pos'
    have hexp_ge1 : 1 ≤ Real.exp (lam * u_hi) := Real.one_le_exp (mul_nonneg hlam_pos.le hu_pos.le)
    have hsum_split : ∑ t ∈ Finset.Icc lo hi, int128IterCostGen D a j childCost x_suf sj rem t ≤
        (Finset.Icc lo hi).card * cyEn128TryFailCost +
          ∑ t ∈ S_pass, (cyEn128TryInt + childCost (fun u => if u = j + 1 then t else x_suf u) (rem - fpTerm FP_P (D (a + (j + 1))) sj t)) := by
      have hle : ∑ t ∈ Finset.Icc lo hi, int128IterCostGen D a j childCost x_suf sj rem t ≤
          ∑ t ∈ Finset.Icc lo hi, (cyEn128TryFailCost +
            if 1 ≤ rem - fpTerm FP_P (D (a + (j + 1))) sj t then
              cyEn128TryInt + childCost (fun u => if u = j + 1 then t else x_suf u) (rem - fpTerm FP_P (D (a + (j + 1))) sj t)
            else 0) :=
        Finset.sum_le_sum fun t _ => by
          unfold int128IterCostGen; dsimp only []
          split_ifs
          · exact Nat.le_add_left _ _
          · exact Nat.le_add_right _ _
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.sum_filter] at hle
      exact hle
    have hsum_le_edge :
        cyEn128Fresh (b - a) + ((∑ t ∈ Finset.Icc lo hi, int128IterCostGen D a j childCost x_suf sj rem t) + cyEn128TailUp) + cyEn128EdgeStep ≤
        cyEn128Node (b - a) + ∑ t ∈ S_pass, (cyEn128EdgeStep + childCost (fun u => if u = j + 1 then t else x_suf u)
          (rem - fpTerm FP_P (D (a + (j + 1))) sj t)) := by
      have hcard_mul : (Finset.Icc lo hi).card * cyEn128TryFailCost ≤ S_pass.card * cyEn128TryFailCost + 3 * cyEn128TryFailCost := by
        have := Nat.mul_le_mul_right cyEn128TryFailCost hcard3; rwa [Nat.add_mul] at this
      have hsum_edge : ∑ t ∈ S_pass, (cyEn128EdgeStep + childCost (fun u => if u = j + 1 then t else x_suf u)
            (rem - fpTerm FP_P (D (a + (j + 1))) sj t)) =
          S_pass.card * cyEn128TryFailCost +
            ∑ t ∈ S_pass, (cyEn128TryInt + childCost (fun u => if u = j + 1 then t else x_suf u)
              (rem - fpTerm FP_P (D (a + (j + 1))) sj t)) := by
        unfold cyEn128EdgeStep
        have hrew : ∀ t ∈ S_pass, cyEn128TryFailCost + cyEn128TryInt + childCost (fun u => if u = j + 1 then t else x_suf u)
            (rem - fpTerm FP_P (D (a + (j + 1))) sj t) =
            cyEn128TryFailCost + (cyEn128TryInt + childCost (fun u => if u = j + 1 then t else x_suf u)
              (rem - fpTerm FP_P (D (a + (j + 1))) sj t)) := fun _ _ => Nat.add_assoc _ _ _
        rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      have hnode_ge : cyEn128Fresh (b - a) + cyEn128TailUp + 3 * cyEn128TryFailCost + cyEn128EdgeStep ≤ cyEn128Node (b - a) := le_max_left _ _
      have hsum_all := Nat.add_le_add_right hcard_mul (∑ t ∈ S_pass, (cyEn128TryInt + childCost (fun u => if u = j + 1 then t else x_suf u)
        (rem - fpTerm FP_P (D (a + (j + 1))) sj t)))
      calc cyEn128Fresh (b - a) + ((∑ t ∈ Finset.Icc lo hi, int128IterCostGen D a j childCost x_suf sj rem t) + cyEn128TailUp) + cyEn128EdgeStep
          ≤ cyEn128Fresh (b - a) + (((Finset.Icc lo hi).card * cyEn128TryFailCost +
              ∑ t ∈ S_pass, (cyEn128TryInt + childCost (fun u => if u = j + 1 then t else x_suf u)
                (rem - fpTerm FP_P (D (a + (j + 1))) sj t))) + cyEn128TailUp) + cyEn128EdgeStep :=
            Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right hsum_split cyEn128TailUp) (cyEn128Fresh (b - a))) cyEn128EdgeStep
        _ ≤ cyEn128Fresh (b - a) + (S_pass.card * cyEn128TryFailCost + 3 * cyEn128TryFailCost +
              ∑ t ∈ S_pass, (cyEn128TryInt + childCost (fun u => if u = j + 1 then t else x_suf u)
                (rem - fpTerm FP_P (D (a + (j + 1))) sj t)) + cyEn128TailUp) + cyEn128EdgeStep := by
            exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right hsum_all cyEn128TailUp) (cyEn128Fresh (b - a))) cyEn128EdgeStep
        _ = (cyEn128Fresh (b - a) + cyEn128TailUp + 3 * cyEn128TryFailCost + cyEn128EdgeStep) +
              (S_pass.card * cyEn128TryFailCost +
                ∑ t ∈ S_pass, (cyEn128TryInt + childCost (fun u => if u = j + 1 then t else x_suf u)
                  (rem - fpTerm FP_P (D (a + (j + 1))) sj t))) := by ring
        _ ≤ cyEn128Node (b - a) + ∑ t ∈ S_pass, (cyEn128EdgeStep + childCost (fun u => if u = j + 1 then t else x_suf u)
              (rem - fpTerm FP_P (D (a + (j + 1))) sj t)) := by rw [← hsum_edge]; exact Nat.add_le_add_right hnode_ge _
    have hchild_u : ∀ t ∈ S_pass,
        let rem' := rem - fpTerm FP_P (D (a + (j + 1))) sj t
        0 < rem' ∧
        lam * (fpPadRem FP_P D a (j + 1) rem' / Rtop) ≤
          lam * u_hi - (ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ))) * ((t : ℝ) + sh) ^ 2 := by
      intro t ht
      have hrem'_pos : 0 < rem - fpTerm FP_P (D (a + (j + 1))) sj t := lt_of_lt_of_le Int.zero_lt_one (Finset.mem_filter.mp ht).2
      have hst := fpPadRem_u_step (P := FP_P) (D := D) (a := a) (r := j + 1) (q := b - a)
        (rem := rem) (sj := sj) (xr := t) hRtop hDr_pos (fun l hl => harith.hD_pos (Nat.lt_trans hl hrq)) hrem'_pos
      refine ⟨hrem'_pos, ?_⟩
      have hst2 := hst.2.2; rw [← hsh_eq, ← hRtop_eq, ← huhi_eq] at hst2
      have hmul := mul_le_mul_of_nonneg_left hst2 hlam_pos.le
      have halg : lam * (u_hi - ((t : ℝ) - -sh) ^ 2 / (Real.sqrt (Rtop / (D (a + (j + 1)) : ℝ))) ^ 2) =
          lam * u_hi - (ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ))) * ((t : ℝ) + sh) ^ 2 := by
        rw [Real.sq_sqrt (div_nonneg hRtop_pos'.le hDr_R.le)]
        have hlam_term : lam * (((t : ℝ) - -sh) ^ 2 / (Rtop / (D (a + (j + 1)) : ℝ))) =
            ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ)) * ((t : ℝ) + sh) ^ 2 := by
          rw [hlam_eq]; field_simp [hRtop_pos'.ne', hDr_R.ne', hDa_R.ne']; ring
        linarith only [show lam * (u_hi - ((t : ℝ) - -sh) ^ 2 / (Rtop / (D (a + (j + 1)) : ℝ))) =
          lam * u_hi - lam * (((t : ℝ) - -sh) ^ 2 / (Rtop / (D (a + (j + 1)) : ℝ))) by ring, hlam_term]
      linarith only [hmul, halg]
    have hweight_tot : ((cyEn128Node (b - a) + ∑ t ∈ S_pass, (cyEn128EdgeStep + childCost (fun u => if u = j + 1 then t else x_suf u)
          (rem - fpTerm FP_P (D (a + (j + 1))) sj t)) : Nat) : ℝ) ≤
        fp128ChernoffWeight D a (b - a) ch (j + 1) x_suf rem := by
      have hsum_real : ((∑ t ∈ S_pass, (cyEn128EdgeStep + childCost (fun u => if u = j + 1 then t else x_suf u)
            (rem - fpTerm FP_P (D (a + (j + 1))) sj t)) : Nat) : ℝ) ≤
          ∑ t ∈ S_pass, fp128ChernoffWeight D a (b - a) ch j (fun u => if u = j + 1 then t else x_suf u)
            (rem - fpTerm FP_P (D (a + (j + 1))) sj t) := by
        rw [Nat.cast_sum]; refine Finset.sum_le_sum fun t ht => ?_; dsimp only [childCost]
        exact fp128ChernoffCost_add_edge_le (ch := ch) (fun l hl => harith.hD_pos hl) hRtop (by omega) (hchild_u t ht).1
      rw [Nat.cast_add]
      by_cases hzero : ∀ u, j + 1 < u → u < b - a → x_suf u = 0
      · have hsj0 : sj = 0 := by
          dsimp only [sj]; unfold fpSj
          exact Finset.sum_eq_zero fun t ht => by rw [Finset.mem_Ico] at ht; rw [hzero t (by omega) ht.2, zero_mul]
        have hsh0 : sh = 0 := by rw [hsh_eq, hsj0]; simp
        have hsum_split0 :
            ∑ t ∈ S_pass, fp128ChernoffWeight D a (b - a) ch j (fun u => if u = j + 1 then t else x_suf u)
              (rem - fpTerm FP_P (D (a + (j + 1))) sj t) ≤
            2 * (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffSR ch.fZ ch.fP j +
            (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffHR ch.fZ (j + 1) * (2 * ch.fP (j + 1)) := by
          have h0_term : ∀ t ∈ S_pass, t = 0 →
              fp128ChernoffWeight D a (b - a) ch j (fun u => if u = j + 1 then t else x_suf u)
                (rem - fpTerm FP_P (D (a + (j + 1))) sj t) ≤
              2 * (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffSR ch.fZ ch.fP j := by
            intro t ht ht0; subst ht0
            have hall0 : ∀ u, j < u → u < b - a → (if u = j + 1 then (0 : Int) else x_suf u) = 0 := fun u hu1 hu2 => by
              by_cases heq : u = j + 1
              · simp [heq]
              · simp [heq, hzero u (by omega) hu2]
            unfold fp128ChernoffWeight; rw [ite_eq_left hall0, ← hRtop_eq, ← hlam_eq]
            have hu_le : lam * (fpPadRem FP_P D a (j + 1) (rem - fpTerm FP_P (D (a + (j + 1))) sj 0) / Rtop) ≤ lam * u_hi := by
              have h1 := (hchild_u 0 ht).2; rw [hsh0, Int.cast_zero, zero_add, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at h1; exact h1
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu_le) (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
              (le_trans zero_le_one (chernoffSR_ge_one ch.fZ ch.fP ch.hfZ_nn ch.hfP_nn j))
          have hnz_term : ∀ t ∈ S_pass.erase 0,
              fp128ChernoffWeight D a (b - a) ch j (fun u => if u = j + 1 then t else x_suf u)
                (rem - fpTerm FP_P (D (a + (j + 1))) sj t) ≤
              (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffHR ch.fZ (j + 1) *
                Real.exp (-(ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ))) * (t : ℝ) ^ 2) := by
            intro t ht
            have ht_ne : t ≠ 0 := (Finset.mem_erase.mp ht).1
            have ht_in : t ∈ S_pass := (Finset.mem_erase.mp ht).2
            have hnot0 : ¬∀ u, j < u → u < b - a → (if u = j + 1 then t else x_suf u) = 0 := fun h => by
              have := h (j + 1) (Nat.lt_succ_self j) hrq; simp [ht_ne] at this
            unfold fp128ChernoffWeight; rw [ite_eq_right hnot0, ← hRtop_eq, ← hlam_eq]
            have h1 := (hchild_u t ht_in).2; rw [hsh0, add_zero] at h1
            have hexp_le := Real.exp_le_exp.mpr h1
            rw [Real.exp_sub, div_eq_mul_inv (Real.exp (lam * u_hi)), ← Real.exp_neg] at hexp_le
            have hmul2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg (cyEn128Node (b - a))))
              (le_trans zero_le_one (chernoffHR_ge_one ch.fZ ch.hfZ_nn (j + 1)))
            have hrew : (cyEn128Node (b - a) : ℝ) * (Real.exp (lam * u_hi) *
                  Real.exp (-(ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ)) * (t : ℝ) ^ 2))) * chernoffHR ch.fZ (j + 1) =
                (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffHR ch.fZ (j + 1) *
                  Real.exp (-(ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ))) * (t : ℝ) ^ 2) := by
              rw [show -(ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ)) * (t : ℝ) ^ 2) =
                    -(ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ))) * (t : ℝ) ^ 2 by ring]; ring
            linarith only [hmul2, hrew]
          have hnz_sum : ∑ t ∈ S_pass.erase 0,
              fp128ChernoffWeight D a (b - a) ch j (fun u => if u = j + 1 then t else x_suf u)
                (rem - fpTerm FP_P (D (a + (j + 1))) sj t) ≤
              (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffHR ch.fZ (j + 1) * (2 * ch.fP (j + 1)) := by
            have h1 := Finset.sum_le_sum hnz_term; rw [← Finset.mul_sum] at h1
            have h2 := finset_sum_ne_zero_exp_neg_sq_le_two_fP128 (mul_pos ch.hc_pos (div_pos hDr_R hDa_R)) S_pass
            have h3 : theta3 (ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ))) - 1 ≤ 2 * ch.fP (j + 1) := by have := ch.hfP (j + 1) hrq; linarith only [this]
            exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3)
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) (le_trans zero_le_one (chernoffHR_ge_one ch.fZ ch.hfZ_nn (j + 1)))))
          by_cases h0m : (0 : ℤ) ∈ S_pass
          · rw [← Finset.add_sum_erase _ _ h0m]; linarith only [h0_term 0 h0m rfl, hnz_sum]
          · rw [← Finset.erase_eq_of_notMem h0m]
            have hS_nn : 0 ≤ 2 * (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffSR ch.fZ ch.fP j :=
              mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Real.exp_pos _).le)
                (le_trans zero_le_one (chernoffSR_ge_one ch.fZ ch.fP ch.hfZ_nn ch.hfP_nn j))
            linarith only [hnz_sum, hS_nn]
        unfold fp128ChernoffWeight; rw [ite_eq_left hzero, ← hRtop_eq, ← hlam_eq, ← huhi_eq]; simp only [chernoffSR]
        have hN_nn : (0 : ℝ) ≤ (cyEn128Node (b - a) : ℝ) := Nat.cast_nonneg _
        have hm1 := mul_le_mul_of_nonneg_left hexp_ge1 hN_nn
        have hrew : 2 * (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) *
              (1 + chernoffSR ch.fZ ch.fP j + ch.fP (j + 1) * chernoffHR ch.fZ (j + 1)) =
            2 * ((cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi)) +
            2 * (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffSR ch.fZ ch.fP j +
            (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffHR ch.fZ (j + 1) * (2 * ch.fP (j + 1)) := by ring
        linarith only [hsum_real, hsum_split0, hm1, hN_nn, hrew]
      · have hnz_all : ∀ t ∈ S_pass,
            fp128ChernoffWeight D a (b - a) ch j (fun u => if u = j + 1 then t else x_suf u)
              (rem - fpTerm FP_P (D (a + (j + 1))) sj t) ≤
            (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffHR ch.fZ (j + 1) *
              Real.exp (-(ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ))) * ((t : ℝ) + sh) ^ 2) := by
          intro t ht
          have hnot0 : ¬∀ u, j < u → u < b - a → (if u = j + 1 then t else x_suf u) = 0 := fun h => by
            apply hzero; intro u hu1 hu2; have := h u (by omega) hu2; simp [show u ≠ j + 1 by omega] at this; exact this
          unfold fp128ChernoffWeight; rw [ite_eq_right hnot0, ← hRtop_eq, ← hlam_eq]
          have hexp_le := Real.exp_le_exp.mpr (hchild_u t ht).2
          rw [Real.exp_sub, div_eq_mul_inv (Real.exp (lam * u_hi)), ← Real.exp_neg] at hexp_le
          have hmul2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg (cyEn128Node (b - a))))
            (le_trans zero_le_one (chernoffHR_ge_one ch.fZ ch.hfZ_nn (j + 1)))
          have hrew : (cyEn128Node (b - a) : ℝ) * (Real.exp (lam * u_hi) *
                Real.exp (-(ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ)) * ((t : ℝ) + sh) ^ 2))) * chernoffHR ch.fZ (j + 1) =
              (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffHR ch.fZ (j + 1) *
                Real.exp (-(ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ))) * ((t : ℝ) + sh) ^ 2) := by
            rw [show -(ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ)) * ((t : ℝ) + sh) ^ 2) =
                  -(ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ))) * ((t : ℝ) + sh) ^ 2 by ring]; ring
          linarith only [hmul2, hrew]
        have hsum_nz : ∑ t ∈ S_pass,
            fp128ChernoffWeight D a (b - a) ch j (fun u => if u = j + 1 then t else x_suf u)
              (rem - fpTerm FP_P (D (a + (j + 1))) sj t) ≤
            (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffHR ch.fZ (j + 1) * ch.fZ (j + 1) := by
          have h1 := Finset.sum_le_sum hnz_all; rw [← Finset.mul_sum] at h1
          have h2 := finset_sum_exp_neg_sq_le_theta3 (mul_pos ch.hc_pos (div_pos hDr_R hDa_R)) sh S_pass
          exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (ch.hfZ (j + 1) hrq))
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) (le_trans zero_le_one (chernoffHR_ge_one ch.fZ ch.hfZ_nn (j + 1)))))
        unfold fp128ChernoffWeight; rw [ite_eq_right hzero, ← hRtop_eq, ← hlam_eq, ← huhi_eq]; simp only [chernoffHR]
        have hm1 := mul_le_mul_of_nonneg_left hexp_ge1 (Nat.cast_nonneg (cyEn128Node (b - a)) : (0 : ℝ) ≤ _)
        have hrew : (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * (1 + ch.fZ (j + 1) * chernoffHR ch.fZ (j + 1)) =
            (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) +
            (cyEn128Node (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffHR ch.fZ (j + 1) * ch.fZ (j + 1) := by ring
        linarith only [hsum_real, hsum_nz, hm1, hrew]
    have hcy_le : cyEn128Fresh (b - a) + ((∑ t ∈ Finset.Icc lo hi, int128IterCostGen D a j childCost x_suf sj rem t) + cyEn128TailUp) ≤
        fp128ChernoffCost D a (b - a) ch (j + 1) x_suf rem :=
      Nat.le_sub_of_add_le (le_trans hsum_le_edge (Nat.le_floor hweight_tot))
    refine ⟨sf, bRem1, bX1, (r_fr.thenDo r_lp).mono hcy_le hcy_le, hregsf, hmem2.trans hmem_lp, hlt_f, heq_f, hbrf, hbxf, hbInv1, hble1, ?_⟩
    intro y hy_u hy_nz hy_tree
    have hterm_lt : fpTerm FP_P (D (a + (j + 1))) sj (y (j + 1)) < rem := by
      have htail_le := fpTailRho_le_fpRho128 (P := FP_P) (MU := MU) (D := D) (a := a) (s := j + 1) (q := b - a) (x := y) (fun l hl => harith.hD_pos hl)
      have htail_y : fpTailRho FP_P MU D a (j + 1) (b - a) y =
          fpTerm FP_P (D (a + (j + 1))) sj (y (j + 1)) + fpTailRho FP_P MU D a (j + 2) (b - a) x_suf := by
        rw [fpTailRho_succ128 hrq, fpSj_congr_tail128 (fun u hu1 hu2 => hy_u u hu1 hu2),
          fpTailRho_congr128 (fun u hu1 hu2 => hy_u u (by omega) hu2)]
      linarith only [hrem_eq, hy_tree, htail_le, htail_y]
    have hiv := fp_interval_sound_fast hP_ge128 hDr_ge hrem_pos hterm_lt
    exact hmin_lp y hy_u hiv.1 hiv.2 hy_nz hy_tree

/-- **Master Chernoff-Bounded `fp_enum_block128` Theorem (`2085..2531`):**
Runs `fp_enum_block128` in `≤ cyEn128Chernoff (b - a) ch.nodeUB` cycles (35× faster per node than `FP-SlideDual-96`),
returning the exact global `int128` fixed-point minimizer `bestX` and live `bestRemAddr = fpRho bestX`! -/
theorem run_fp_enum_block128_chernoff {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (MU : Nat → Nat → Int) (D : Nat → Int)
    {a b ret : Nat} {s : State}
    (hab : b ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (harith : FPEnum128ArithOk MU D a b)
    (ch : ChernoffProfile (b - a) (fun j => (D (a + j) : ℝ) / (D a : ℝ)))
    (hc55 : ch.c ≤ 55) (hfZ0 : ch.fZ 0 ≤ 1 + 1 / 10000)
    (hRtop_le : fpRTop FP_P D a (b - a) ≤ (1001002 / 1000000 : ℝ) * (D a : ℝ))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_enum_block128))
    (hregs : FPRegs elay.toFPLayout s)
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 b)
    (htone : getS s (elay.slot 20) FP_L_W = 1)
    (hD_mem : ∀ j < b - a, getS s (elay.dAddr (a + j)) FP_L_W = D (a + j))
    (hMU_mem : ∀ i j, i < b - a → j < i → getS s (elay.muAddr (a + i) (a + j)) FP_L_MU = MU (a + i) (a + j)) :
    ∃ (sf : State) (bestX : Nat → Int),
      GuardedRunsLe regions s sf (cyEn128Chernoff (b - a) ch.nodeUB) (cyEn128Chernoff (b - a) ch.nodeUB) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (EnumAllMod elay) ∧
      EnumPtrs elay a b sf ∧
      getS sf elay.bestRemAddr FP_L_W = fpRho FP_P MU D a (b - a) bestX ∧
      (∀ t < b - a, getS sf (elay.bestXAddr t) 2 = bestX t) ∧
      (∃ t < b - a, bestX t ≠ 0) ∧
      (∀ y : Nat → Int, (∃ t < b - a, y t ≠ 0) →
        fpRho FP_P MU D a (b - a) bestX ≤ fpRho FP_P MU D a (b - a) y) := by
  have hq_pos := harith.hq_pos
  have hq_le := harith.hq_le
  have hDa_pos : 0 < D a := by simpa using harith.hD_pos hq_pos
  have hDa_R : (0 : ℝ) < (D a : ℝ) := Int.cast_pos.mpr hDa_pos
  have hrem0_pos : 0 < fpRem0 (D a) := lt_trans hDa_pos (fpRem0_gt hDa_pos)
  have hRtop := fpRTop_pos_of_arith harith
  obtain ⟨s1, r1, hpc1, hregs1, hmem1, hptrs1, hra1, hcur_1, hrem0_1, hbr_1, hremq_1, hbx_1, hnz_1⟩ :=
    run_en128_init elay hq_pos hab hq_le hDa_pos harith.hDa_mul1001_lt hpc hregs hra hx10 hx11 htone (by simpa using hD_mem 0 hq_pos)
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hst1 : Enum128Static elay MU D a b ret s1 := {
    hptrs := hptrs1
    hra := hra1
    htone := by
      have hok : BufOk regions (elay.slot 20) FP_L_W true := by simpa using elay.slot_ok (idx := 20) (w := 1) (by decide)
      rw [hmem1.getS_eq hok.lt_pow64 (fun w hw h => by
        unfold EnumAllMod EnumScratchMod InRange at h; rcases h with (h|h|h|h)|h|h <;>
          (simp [FPLayout.slot, FPLayout.tb] at h hge_eb; first | done | omega)), htone]
    hrem0 := hrem0_1
    hD := fun j hj => by
      have hok := elay.dAddr_ok (j := a + j) (by omega)
      have hge_d : elay.slot 20 + 8 * FP_L_W ≤ elay.dBase := by
        simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
      have hlt_eb : elay.dAddr (a + j) + 8 * FP_L_W ≤ elay.eb := by
        have h1 : (a + j) * (8 * FP_L_W) + 8 * FP_L_W ≤ k * (8 * FP_L_W) := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
        simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dAddr]; omega
      rw [hmem1.getS_eq hok.lt_pow64 (fun w hw h => by
        unfold EnumAllMod EnumScratchMod InRange at h; rcases h with (h|h|h|h)|h|h <;>
          (simp [FPLayout.dAddr, FPLayout.slot, FPLayout.tb] at h hge_d hlt_eb; omega)), hD_mem j hj]
    hMU := fun i j hi hij => by
      have hok := elay.muAddr_ok (a := a + i) (b := a + j) (by omega) (by omega)
      have hge_mu : elay.slot 20 + 8 * FP_L_W ≤ elay.muBase := by
        simp only [FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
      have hlt_eb : ∀ w < FP_L_MU, elay.muAddr (a + i) (a + j) + 8 * w < elay.eb := fun w hw => by
        have hm_lt := elay.muTriIdx_lt (a := a + i) (b := a + j) (by omega) (by omega)
        have h1 : elay.muTriIdx (a + i) (a + j) * FP_L_MU + w < (k * (k - 1) / 2) * FP_L_MU := by have := Nat.mul_le_mul_right FP_L_MU hm_lt; rw [Nat.succ_mul] at this; omega
        have h2 : elay.muTriIdx (a + i) (a + j) * (8 * FP_L_MU) + 8 * w < (k * (k - 1) / 2) * (8 * FP_L_MU) := by have := Nat.mul_le_mul_left 8 h1; linarith
        simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muAddr]; linarith
      rw [hmem1.getS_eq hok.lt_pow64 (fun w hw h => by
        have hlt := hlt_eb w hw; unfold EnumAllMod EnumScratchMod InRange at h
        rcases h with (h|h|h|h)|h|h <;> (simp [FPLayout.muAddr, FPLayout.slot, FPLayout.tb] at h hge_mu hlt; omega)), hMU_mem i j hi hij] }
  have hsub1 : b - a - 1 + 1 = b - a := by omega
  obtain ⟨sf, bestRem1, bestX1, r2, hregsf, hmem2, _, heq_f, hbrf, hbxf, hbInv1, _, hmin1⟩ :=
    run_en128_dfs_chernoff elay MU D hab hret harith ch hfZ0 (b - a - 1) (by omega)
      (fun _ => 0) (fun t => if t = 0 then 1 else 0) (fpRem0 (D a)) (fpRem0 (D a)) s1
      hrem0_pos (by rw [hsub1, fpTailRho_self, sub_zero])
      ⟨hrem0_pos.le, le_rfl, fun hlt => (lt_irrefl _ hlt).elim⟩
      hpc1 hregs1 hst1 hcur_1
      (by simpa only [show ¬∃ t, b - a - 1 < t ∧ t < b - a ∧ (0 : Int) ≠ 0 by intro ⟨t, h1, h2, _⟩; omega, ↓reduceIte] using hnz_1)
      (by simpa only [hsub1] using hremq_1)
      (fun u hu1 hu2 => by omega) hbr_1 hbx_1
  have he0_tree : fpRho FP_P MU D a (b - a) (fun t => if t = 0 then 1 else 0) < fpRem0 (D a) :=
    (fp_e0_in_tree (P := FP_P) (MU := MU) (D := D) (a := a) (q := b - a) hq_pos hDa_pos).2
  have hbest_lt : bestRem1 < fpRem0 (D a) :=
    lt_of_le_of_lt (hmin1 (fun t => if t = 0 then 1 else 0) (fun u hu1 hu2 => by omega) ⟨0, hq_pos, by simp⟩ he0_tree) he0_tree
  obtain ⟨hbest_nz, hbest_eq⟩ := hbInv1.2.2 hbest_lt
  have hmem_all : MemExcept s sf (EnumAllMod elay) := hmem1.trans (hmem2.mono fun _ h => enum128DfsMod_to_all elay (by omega) h)
  have hptrs_f : EnumPtrs elay a b sf := enumPtrs_of_dfsMod128 (by omega) hptrs1 hmem2
  have hroot_le : fp128ChernoffCost D a (b - a) ch (b - a - 1) (fun _ => 0) (fpRem0 (D a)) ≤
      (1057 * cyEn128Node (b - a) * ch.nodeUB + 499) / 500 := by
    unfold fp128ChernoffCost
    have hu_eq : fpPadRem FP_P D a (b - a - 1 + 1) (fpRem0 (D a)) / fpRTop FP_P D a (b - a) = 1 := by
      rw [hsub1]; unfold fpRTop; exact div_self hRtop.ne'
    have hlam_le : ch.c * (fpRTop FP_P D a (b - a) / (D a : ℝ)) ≤ ch.c + 5511 / 100000 := by
      have hrat : fpRTop FP_P D a (b - a) / (D a : ℝ) ≤ 1001002 / 1000000 := (div_le_iff₀ hDa_R).mpr hRtop_le
      have hmul := mul_le_mul_of_nonneg_left hrat ch.hc_pos.le; linarith only [hmul, hc55]
    have hexp_le : Real.exp (ch.c * (fpRTop FP_P D a (b - a) / (D a : ℝ)) * 1) ≤ (1057 / 1000 : ℝ) * Real.exp ch.c := by
      rw [mul_one]
      calc Real.exp (ch.c * (fpRTop FP_P D a (b - a) / (D a : ℝ)))
          ≤ Real.exp (ch.c + 5511 / 100000) := Real.exp_le_exp.mpr hlam_le
        _ = Real.exp ch.c * Real.exp (5511 / 100000) := Real.exp_add _ _
        _ ≤ Real.exp ch.c * (1057 / 1000) := mul_le_mul_of_nonneg_left exp_5511_100000_le1057 (Real.exp_pos _).le
        _ = (1057 / 1000) * Real.exp ch.c := mul_comm _ _
    have hw_le : fp128ChernoffWeight D a (b - a) ch (b - a - 1) (fun _ => 0) (fpRem0 (D a)) ≤
        ((1057 * cyEn128Node (b - a) * ch.nodeUB : Nat) : ℝ) / 500 := by
      unfold fp128ChernoffWeight; rw [ite_eq_left (fun _ _ _ => rfl), hu_eq]
      have hS_nn := le_trans zero_le_one (chernoffSR_ge_one ch.fZ ch.fP ch.hfZ_nn ch.hfP_nn (b - a - 1))
      have h1 : 2 * (cyEn128Node (b - a) : ℝ) * Real.exp (ch.c * (fpRTop FP_P D a (b - a) / (D a : ℝ)) * 1) *
            chernoffSR ch.fZ ch.fP (b - a - 1) ≤
          2 * (cyEn128Node (b - a) : ℝ) * ((1057 / 1000 : ℝ) * Real.exp ch.c) * chernoffSR ch.fZ ch.fP (b - a - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) hS_nn
      have h2 : 2 * (cyEn128Node (b - a) : ℝ) * ((1057 / 1000 : ℝ) * Real.exp ch.c) * chernoffSR ch.fZ ch.fP (b - a - 1) =
          (1057 / 500 : ℝ) * (cyEn128Node (b - a) : ℝ) * (Real.exp ch.c * chernoffSR ch.fZ ch.fP (b - a - 1)) := by ring
      have h3 := mul_le_mul_of_nonneg_left ch.hnodeUB (by positivity : (0 : ℝ) ≤ (1057 / 500 : ℝ) * (cyEn128Node (b - a) : ℝ))
      have h4 : (1057 / 500 : ℝ) * (cyEn128Node (b - a) : ℝ) * (ch.nodeUB : ℝ) = ((1057 * cyEn128Node (b - a) * ch.nodeUB : Nat) : ℝ) / 500 := by push_cast; ring
      linarith only [h1, h2, h3, h4]
    have hfl_le : Nat.floor (fp128ChernoffWeight D a (b - a) ch (b - a - 1) (fun _ => 0) (fpRem0 (D a))) ≤
        (1057 * cyEn128Node (b - a) * ch.nodeUB + 499) / 500 := by
      have hdiv : ((1057 * cyEn128Node (b - a) * ch.nodeUB : Nat) : ℝ) / 500 ≤ (((1057 * cyEn128Node (b - a) * ch.nodeUB + 499) / 500 : Nat) : ℝ) := by
        have hN : 1057 * cyEn128Node (b - a) * ch.nodeUB ≤ 500 * ((1057 * cyEn128Node (b - a) * ch.nodeUB + 499) / 500) := by omega
        have hR : ((1057 * cyEn128Node (b - a) * ch.nodeUB : Nat) : ℝ) ≤ 500 * (((1057 * cyEn128Node (b - a) * ch.nodeUB + 499) / 500 : Nat) : ℝ) := by exact_mod_cast hN
        linarith only [hR]
      exact Nat.floor_le_of_le (hw_le.trans hdiv)
    exact Nat.sub_le_of_le_add (le_trans hfl_le (Nat.le_add_right _ _))
  have hcy_all : cyEn128Init (b - a) + fp128ChernoffCost D a (b - a) ch (b - a - 1) (fun _ => 0) (fpRem0 (D a)) ≤
      cyEn128Chernoff (b - a) ch.nodeUB := Nat.add_le_add_left hroot_le _
  refine ⟨sf, bestX1, (r1.thenDo r2).mono hcy_all hcy_all, heq_f hsub1, hregsf, hmem_all, hptrs_f,
    hbrf.trans hbest_eq.symm, hbxf, hbest_nz, ?_⟩
  intro y hy_nz; rw [hbest_eq]
  by_cases hlt : fpRho FP_P MU D a (b - a) y < fpRem0 (D a)
  · exact hmin1 y (fun u hu1 hu2 => by omega) hy_nz hlt
  · exact le_trans hbInv1.2.1 (not_lt.mp hlt)

end HermiteSVP.Gen.Compact
