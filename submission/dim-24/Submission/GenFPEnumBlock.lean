import Submission.GenFPEnumHelpers
import Submission.GenFPEnumInit

/-!
# Verified Fixed-Point `<< 128` Fincke-Pohst Block (`run_en_dfs` & `run_fp_enum_block`)

100% parameter-invariant across all Layer 2 tracks (`dim-32..dim-1024`):
1. `run_en_dfs`: strong induction on level `r ∈ [0, q)` certifying exact optimality
   over all nonzero integer combinations in the `fpRem0` tree and the tight real
   Schur-complement polynomial cycle bound `fpDfsBound aBound q r u`.
2. `run_fp_enum_block` (`1321..1821`): initializes `eb`, 8 pointer slots, `rem0`,
   `bestRem`, `remArr[q]`, runs `run_en_dfs (q - 1)`, and returns the exact global
   fixed-point SVP minimizer `bestX` in `≤ cyEnBlock aBound q` cycles.
-/

namespace HermiteSVP.Gen

open scoped BigOperators Classical
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

def cyEnBlock (aBound : Nat → Nat) (q : Nat) : Nat :=
  cyEnInit q + fpEllipTotal aBound (cyEnFresh q) (cyEnTryLeaf q) cyEnTryInt cyEnTryFailCost cyEnTailUp (q - 1)

private theorem div_pos_real {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < x / y :=
  div_pos hx hy

private theorem fpPadRem_div_pos {P a r q : Nat} {D : Nat → Int} {rem : Int}
    (hrem : 0 < rem) (hD : ∀ j < r, 0 < D (a + j)) (hRtop : 0 < fpRTop P D a q) :
    0 < fpPadRem P D a r rem / fpRTop P D a q :=
  div_pos (lt_of_lt_of_le (Int.cast_pos.mpr hrem) (fpPadRem_ge_rem hD)) hRtop

/-- **Main Recursive DFS Theorem (`run_en_dfs`):**
Proves by induction on level `r ∈ [0, q)` that running from `en_fresh (1425)` at level `r`:
1. Exits at `en_next (1803)` with `cur_r = r + 1` (if `r + 1 < q`) or `ret` (if `r + 1 = q`),
2. Modifies only `EnumDfsMod elay r`,
3. Runs in at most `fpDfsBound aBound q r (fpPadRem FP_P D a (r + 1) rem / fpRTop FP_P D a q)` cycles,
4. Preserves `BestInv`, monotonically decreases `bestRem`, and minimizes `fpRho` over ALL
   nonzero vectors `y` matching `x_suf` above `r` with `fpRho y < fpRem0 (D a)`! -/
theorem run_en_dfs {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (MU : Nat → Nat → Int) (D : Nat → Int)
    {a b ret : Nat} {aBound : Nat → Nat}
    (hab : b ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (harith : FPEnumArithOk MU D a b aBound) :
    ∀ (r : Nat), r < b - a →
      ∀ (x_suf bestX0 : Nat → Int) (rem bestRem0 : Int) (s : State),
        0 < rem →
        rem = fpRem0 (D a) - fpTailRho FP_P MU D a (r + 1) (b - a) x_suf →
        BestInv MU D a (b - a) bestRem0 bestX0 →
        s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_fresh) →
        FPRegs elay.toFPLayout s →
        EnumStatic elay MU D a b ret s →
        rdW s (elay.eb + 24) = BitVec.ofNat 64 r →
        rdW s (elay.nzAddr r) = BitVec.ofNat 64 (if ∃ t, r < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0) →
        getS s (elay.remAddr (r + 1)) FP_L_W = rem →
        (∀ u, r < u → u < b - a → rdW s (elay.xAddr u) = BitVec.ofInt 64 (x_suf u)) →
        getS s elay.bestRemAddr FP_L_W = bestRem0 →
        (∀ t < b - a, rdW s (elay.bestXAddr t) = BitVec.ofInt 64 (bestX0 t)) →
        ∃ (sf : State) (bestRem1 : Int) (bestX1 : Nat → Int),
          GuardedRunsLe regions s sf
            (fpDfsBound aBound (b - a) r (fpPadRem FP_P D a (r + 1) rem / fpRTop FP_P D a (b - a)))
            (fpDfsBound aBound (b - a) r (fpPadRem FP_P D a (r + 1) rem / fpRTop FP_P D a (b - a))) ∧
          FPRegs elay.toFPLayout sf ∧
          MemExcept s sf (EnumDfsMod elay r) ∧
          (r + 1 < b - a →
            sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_next) ∧
            rdW sf (elay.eb + 24) = BitVec.ofNat 64 (r + 1)) ∧
          (r + 1 = b - a →
            sf.pc = BitVec.ofNat 64 (4096 + 4 * ret)) ∧
          getS sf elay.bestRemAddr FP_L_W = bestRem1 ∧
          (∀ t < b - a, rdW sf (elay.bestXAddr t) = BitVec.ofInt 64 (bestX1 t)) ∧
          BestInv MU D a (b - a) bestRem1 bestX1 ∧
          bestRem1 ≤ bestRem0 ∧
          (∀ y : Nat → Int,
            (∀ u, r < u → u < b - a → y u = x_suf u) →
            (∃ t < b - a, y t ≠ 0) →
            fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
            bestRem1 ≤ fpRho FP_P MU D a (b - a) y) := by
  classical
  have hP_ge128 : 128 ≤ FP_P := by decide
  have hRtop := harith.hRtop_pos
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih_dfs =>
  by_cases hr0 : r = 0
  · intro hrq x_suf bestX0 rem bestRem0 s hrem_pos hrem_eq hbest0 hpc hregs hst hcur hnz hrem_mem hx_mem hbr_mem hbx_mem
    have hrq0 : 0 < b - a := by omega
    have hDr_pos : 0 < D (a + 0) := harith.hD_pos 0 hrq0
    set sj := fpSj MU a 0 (b - a) x_suf
    set lo := fpLo FP_P (D (a + 0)) rem sj
    set hi := fpHi FP_P (D (a + 0)) rem sj
    have hrem_eq0 : rem = fpRem0 (D a) - fpTailRho FP_P MU D a 1 (b - a) x_suf := by
      simpa only [hr0, zero_add] using hrem_eq
    have hcur0 : rdW s (elay.eb + 24) = BitVec.ofNat 64 0 := by rwa [hr0] at hcur
    have hnz0 : rdW s (elay.nzAddr 0) = BitVec.ofNat 64 (if ∃ t, 0 < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0) := by
      simpa only [hr0] using hnz
    have hrem_mem0 : getS s (elay.remAddr 1) FP_L_W = rem := by simpa only [hr0, zero_add] using hrem_mem
    have hx_mem0 : ∀ u, 0 < u → u < b - a → rdW s (elay.xAddr u) = BitVec.ofInt 64 (x_suf u) := by
      simpa only [hr0] using hx_mem
    obtain ⟨s2, r_fr, hpc2, hregs2, hmem2, hst2, hcur2, hlo2, hhi2, hnz2, hsj2, hrem2, hxu2, hbr2, hbx2⟩ :=
      run_en_fresh_pair elay hrq0 hab harith hrem_pos hrem_eq0 hpc hregs hst hcur0 hnz0 hrem_mem0 hx_mem0 hbr_mem hbx_mem
    have hlo_le_hi : lo ≤ hi := fpLo_le_fpHi (P := FP_P) (D_r := D (a + 0)) (rem := rem) (sj := sj)
    have hcard_eq : (hi + 1 - lo).toNat = (Finset.Icc lo hi).card := by rw [Int.card_Icc]
    obtain ⟨sf, bRem1, bX1, r_lp, hregsf, hmem_lp, hlt_f, heq_f, hbrf, hbxf, hbInv1, hble1, hmin_lp⟩ :=
      run_en_leaf_loop elay hrq0 hab hret harith hrem_pos hrem_eq0 rfl
        (Finset.Icc lo hi).card lo s2 bestRem0 bestX0 le_rfl (Int.le_add_one hlo_le_hi) hcard_eq
        hbest0 hpc2 hregs2 hst2 hcur2 hlo2 hhi2 hnz2 hsj2 hrem2 hxu2 hbr2 hbx2
    have hDr_R : (0 : ℝ) < (D (a + 0) : ℝ) := Int.cast_pos.mpr hDr_pos
    have hrem_le_pad : (rem : ℝ) ≤ fpPadRem FP_P D a (r + 1) rem :=
      fpPadRem_ge_rem fun j hj => harith.hD_pos j (by omega)
    set u0 : ℝ := fpPadRem FP_P D a (r + 1) rem / fpRTop FP_P D a (b - a)
    have hu_pos : 0 < u0 := fpPadRem_div_pos hrem_pos (fun j hj => harith.hD_pos j (by omega)) hRtop
    have hcard_le := fp_card_Icc_le (P := FP_P) (D_r := D (a + 0)) (rem := rem) (sj := sj)
      (R_top := fpRTop FP_P D a (b - a)) (R_rem := fpPadRem FP_P D a (r + 1) rem) hDr_pos hrem_pos hRtop hrem_le_pad
    have hpoly_le := fpEllipPoly_base_le (aBound := aBound) (fresh := cyEnFresh (b - a))
      (tryLeaf := cyEnTryLeaf (b - a)) (tryInt := cyEnTryInt) (tryFail := cyEnTryFailCost) (tailUp := cyEnTailUp)
      (a := Real.sqrt (fpRTop FP_P D a (b - a) / (D (a + 0) : ℝ)))
      (u := u0)
      (Real.sqrt_pos.mpr (div_pos_real hRtop hDr_R)) (harith.haBound_ok 0 hrq0) hu_pos
      (Finset.Icc lo hi).card hcard_le
    have hcy_le : cyEnFresh (b - a) + ((Finset.Icc lo hi).card * cyEnTryLeaf (b - a) + cyEnTailUp) ≤
        fpDfsBound aBound (b - a) r u0 := by
      unfold fpDfsBound; rw [hr0]; apply Nat.le_floor
      have hcast : ((cyEnFresh (b - a) + ((Finset.Icc lo hi).card * cyEnTryLeaf (b - a) + cyEnTailUp) : Nat) : ℝ) =
          (cyEnFresh (b - a) : ℝ) + (cyEnTailUp : ℝ) + ((Finset.Icc lo hi).card : ℝ) * (cyEnTryLeaf (b - a) : ℝ) := by
        push_cast; ring
      rw [hcast]; exact hpoly_le
    refine ⟨sf, bRem1, bX1, (r_fr.thenDo r_lp).mono hcy_le hcy_le,
      hregsf, (hmem2.trans hmem_lp).mono (fun _ h => by simpa only [hr0] using h),
      by simpa only [hr0, zero_add] using hlt_f,
      by simpa only [hr0, zero_add] using heq_f,
      hbrf, hbxf, hbInv1, hble1, ?_⟩
    intro y hy_u hy_nz hy_tree
    have hy_u0 : ∀ u, 0 < u → u < b - a → y u = x_suf u := by simpa only [hr0] using hy_u
    have hterm_lt : fpTerm FP_P (D (a + 0)) sj (y 0) < rem := by
      have hrho_y : fpRho FP_P MU D a (b - a) y =
          fpTerm FP_P (D (a + 0)) sj (y 0) + fpTailRho FP_P MU D a 1 (b - a) x_suf := by
        unfold fpRho
        rw [fpTailRho_succ hrq0, fpSj_congr_tail (fun u hu1 hu2 => hy_u0 u hu1 hu2),
            fpTailRho_congr (fun u hu1 hu2 => hy_u0 u (by omega) hu2)]
      linarith
    have hiv := fp_interval_sound hP_ge128 hDr_pos hrem_pos hterm_lt
    exact hmin_lp y hy_u0 hiv.1 hiv.2 hy_nz hy_tree
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    intro hrq x_suf bestX0 rem bestRem0 s hrem_pos hrem_eq hbest0 hpc hregs hst hcur hnz hrem_mem hx_mem hbr_mem hbx_mem
    have hDr_pos : 0 < D (a + (j + 1)) := harith.hD_pos (j + 1) hrq
    set sj := fpSj MU a (j + 1) (b - a) x_suf
    set lo := fpLo FP_P (D (a + (j + 1))) rem sj
    set hi := fpHi FP_P (D (a + (j + 1))) rem sj
    obtain ⟨s2, r_fr, hpc2, hregs2, hmem2, hst2, hcur2, hlo2, hhi2, hnz2, hsj2, hrem2, hxu2, hbr2, hbx2⟩ :=
      run_en_fresh_pair elay hrq hab harith hrem_pos hrem_eq hpc hregs hst hcur hnz hrem_mem hx_mem hbr_mem hbx_mem
    have hlo_le_hi : lo ≤ hi := fpLo_le_fpHi (P := FP_P) (D_r := D (a + (j + 1))) (rem := rem) (sj := sj)
    have hcard_eq : (hi + 1 - lo).toNat = (Finset.Icc lo hi).card := by rw [Int.card_Icc]
    obtain ⟨sf, bRem1, bX1, r_lp, hregsf, hmem_lp, hlt_f, heq_f, hbrf, hbxf, hbInv1, hble1, hmin_lp⟩ :=
      run_en_int_loop elay hrq hab hret harith hrem_pos hrem_eq rfl (ih_dfs j (Nat.lt_succ_self j) (by omega))
        (Finset.Icc lo hi).card lo s2 bestRem0 bestX0 le_rfl (Int.le_add_one hlo_le_hi) hcard_eq
        hbest0 hpc2 hregs2 hst2 hcur2 hlo2 hhi2 hnz2 hsj2 hrem2 hxu2 hbr2 hbx2
    -- Cycle bound via fpPadRem_u_step + fpEllipPoly_step_le!
    have hDr_R : (0 : ℝ) < (D (a + (j + 1)) : ℝ) := Int.cast_pos.mpr hDr_pos
    have hrem_le_pad : (rem : ℝ) ≤ fpPadRem FP_P D a (j + 2) rem :=
      fpPadRem_ge_rem fun t ht => harith.hD_pos t (by omega)
    set u_hi : ℝ := fpPadRem FP_P D a (j + 2) rem / fpRTop FP_P D a (b - a)
    set aR : ℝ := Real.sqrt (fpRTop FP_P D a (b - a) / (D (a + (j + 1)) : ℝ))
    set cR : ℝ := -((sj : ℝ) / (2 : ℝ) ^ FP_P)
    have hu_pos : 0 < u_hi := fpPadRem_div_pos hrem_pos (fun t ht => harith.hD_pos t (by omega)) hRtop
    have haR_pos : 0 < aR := Real.sqrt_pos.mpr (div_pos_real hRtop hDr_R)
    have hcard_le := fp_card_Icc_le (P := FP_P) (D_r := D (a + (j + 1))) (rem := rem) (sj := sj)
      (R_top := fpRTop FP_P D a (b - a)) (R_rem := fpPadRem FP_P D a (j + 2) rem) hDr_pos hrem_pos hRtop hrem_le_pad
    set S_pass : Finset ℤ := (Finset.Icc lo hi).filter (fun t => 1 ≤ rem - fpTerm FP_P (D (a + (j + 1))) sj t)
    have hS_step : ∀ t ∈ S_pass,
        ((t : ℝ) - cR) ^ 2 / aR ^ 2 ≤ u_hi ∧
        fpPadRem FP_P D a (j + 1) (rem - fpTerm FP_P (D (a + (j + 1))) sj t) / fpRTop FP_P D a (b - a) ≤
          u_hi - ((t : ℝ) - cR) ^ 2 / aR ^ 2 := fun t ht => by
      have h1 : 0 < rem - fpTerm FP_P (D (a + (j + 1))) sj t := by
        have := (Finset.mem_filter.mp ht).2; linarith
      have hs := fpPadRem_u_step (P := FP_P) (D := D) (a := a) (r := j + 1) (q := b - a)
        (rem := rem) (sj := sj) (xr := t) hRtop hDr_pos (fun l hl => harith.hD_pos l (by omega)) h1
      exact ⟨hs.2.1, hs.2.2⟩
    have hpoly_le := fpEllipPoly_step_le (aBound := aBound) (fresh := cyEnFresh (b - a))
      (tryLeaf := cyEnTryLeaf (b - a)) (tryInt := cyEnTryInt) (tryFail := cyEnTryFailCost) (tailUp := cyEnTailUp)
      (j := j) (c := cR) (a := aR) (u := u_hi) haR_pos (harith.haBound_ok (j + 1) hrq) hu_pos
      (Finset.Icc lo hi).card hcard_le S_pass (fun t ht => (hS_step t ht).1)
    have hsum_split : ∑ t ∈ Finset.Icc lo hi, intIterCost D a (b - a) j aBound sj rem t =
        (Finset.Icc lo hi).card * cyEnTryFailCost +
          ∑ t ∈ S_pass, (cyEnTryInt + fpDfsBound aBound (b - a) j
            (fpPadRem FP_P D a (j + 1) (rem - fpTerm FP_P (D (a + (j + 1))) sj t) / fpRTop FP_P D a (b - a))) := by
      unfold intIterCost
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_filter]
    have hsum_real : ((∑ t ∈ S_pass, (cyEnTryInt + fpDfsBound aBound (b - a) j
          (fpPadRem FP_P D a (j + 1) (rem - fpTerm FP_P (D (a + (j + 1))) sj t) / fpRTop FP_P D a (b - a))) : Nat) : ℝ) ≤
        ∑ t ∈ S_pass, ((cyEnTryInt : ℝ) + fpEllipPoly aBound (cyEnFresh (b - a)) (cyEnTryLeaf (b - a))
          cyEnTryInt cyEnTryFailCost cyEnTailUp j (u_hi - ((t : ℝ) - cR) ^ 2 / aR ^ 2)) := by
      push_cast
      refine Finset.sum_le_sum fun t ht => ?_
      have hfl : (fpDfsBound aBound (b - a) j
          (fpPadRem FP_P D a (j + 1) (rem - fpTerm FP_P (D (a + (j + 1))) sj t) / fpRTop FP_P D a (b - a)) : ℝ) ≤
          fpEllipPoly aBound (cyEnFresh (b - a)) (cyEnTryLeaf (b - a)) cyEnTryInt cyEnTryFailCost cyEnTailUp j
            (fpPadRem FP_P D a (j + 1) (rem - fpTerm FP_P (D (a + (j + 1))) sj t) / fpRTop FP_P D a (b - a)) :=
        Nat.floor_le (fpEllipPoly_nonneg aBound (cyEnFresh (b - a)) (cyEnTryLeaf (b - a)) cyEnTryInt cyEnTryFailCost cyEnTailUp j _)
      have hmon := fpEllipPoly_mono aBound (cyEnFresh (b - a)) (cyEnTryLeaf (b - a)) cyEnTryInt cyEnTryFailCost cyEnTailUp j
        (hS_step t ht).2
      linarith
    have hcy_le : cyEnFresh (b - a) + ((∑ t ∈ Finset.Icc lo hi, intIterCost D a (b - a) j aBound sj rem t) + cyEnTailUp) ≤
        fpDfsBound aBound (b - a) (j + 1) u_hi := by
      unfold fpDfsBound; apply Nat.le_floor
      rw [hsum_split]; push_cast at hsum_real ⊢; linarith
    refine ⟨sf, bRem1, bX1, (r_fr.thenDo r_lp).mono hcy_le hcy_le,
      hregsf, hmem2.trans hmem_lp, hlt_f, heq_f, hbrf, hbxf, hbInv1, hble1, ?_⟩
    intro y hy_u hy_nz hy_tree
    have hterm_lt : fpTerm FP_P (D (a + (j + 1))) sj (y (j + 1)) < rem := by
      have htail_le := fpTailRho_le_fpRho (P := FP_P) (MU := MU) (D := D) (a := a) (s := j + 1) (q := b - a) (x := y) harith.hD_pos
      have htail_y : fpTailRho FP_P MU D a (j + 1) (b - a) y =
          fpTerm FP_P (D (a + (j + 1))) sj (y (j + 1)) + fpTailRho FP_P MU D a (j + 2) (b - a) x_suf := by
        rw [fpTailRho_succ hrq, fpSj_congr_tail (fun u hu1 hu2 => hy_u u hu1 hu2),
            fpTailRho_congr (fun u hu1 hu2 => hy_u u (by omega) hu2)]
      linarith
    have hiv := fp_interval_sound hP_ge128 hDr_pos hrem_pos hterm_lt
    exact hmin_lp y hy_u hiv.1 hiv.2 hy_nz hy_tree

/-- **Complete Verified `fp_enum_block` Theorem (`1321..1821`):**
Finds the exact global minimizer `bestX` of `fpRho FP_P MU D a (b - a)` over all nonzero integer
combinations on `[a, b)`, in at most `cyEnBlock aBound (b - a)` cycles, touching only `EnumAllMod elay`! -/
theorem run_fp_enum_block {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (MU : Nat → Nat → Int) (D : Nat → Int)
    {a b ret : Nat} {aBound : Nat → Nat} {s : State}
    (hab : b ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (harith : FPEnumArithOk MU D a b aBound)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_enum_block))
    (hregs : FPRegs elay.toFPLayout s)
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 b)
    (htone : getS s (elay.slot 20) FP_L_W = 1)
    (hD_mem : ∀ j < b - a, getS s (elay.dAddr (a + j)) FP_L_W = D (a + j))
    (hMU_mem : ∀ i j, i < b - a → j < i → getS s (elay.muAddr (a + i) (a + j)) FP_L_MU = MU (a + i) (a + j)) :
    ∃ (sf : State) (bestX : Nat → Int),
      GuardedRunsLe regions s sf (cyEnBlock aBound (b - a)) (cyEnBlock aBound (b - a)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (EnumAllMod elay) ∧
      EnumPtrs elay a b sf ∧
      (∀ t < b - a, rdW sf (elay.bestXAddr t) = BitVec.ofInt 64 (bestX t)) ∧
      (∃ t < b - a, bestX t ≠ 0) ∧
      getS sf elay.bestRemAddr FP_L_W = fpRho FP_P MU D a (b - a) bestX ∧
      getS sf elay.bestRemAddr FP_L_W ≤ D a ∧
      (∀ y : Nat → Int, (∃ t < b - a, y t ≠ 0) →
        fpRho FP_P MU D a (b - a) bestX ≤ fpRho FP_P MU D a (b - a) y) := by
  have hq_pos := harith.hq_pos
  have hq_le := harith.hq_le
  have hDa_pos : 0 < D a := by simpa using harith.hD_pos 0 hq_pos
  have hrem0_pos : 0 < fpRem0 (D a) := lt_trans hDa_pos (fpRem0_gt hDa_pos)
  obtain ⟨s1, r1, hpc1, hregs1, hmem1, hptrs1, hra1, hrem0_1, hbr_1, hremq_1, hcur_1, hnz_1, hbx_1⟩ :=
    run_en_init elay hq_pos hab hq_le harith.hmax_lt harith.hLW4 harith.hLW_lt hret
      hDa_pos harith.hDa_mul1001_lt harith.hrem0_lt hpc hregs hra hx10 hx11 htone (by simpa using hD_mem 0 hq_pos)
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hst1 : EnumStatic elay MU D a b ret s1 := {
    hptrs := hptrs1
    hra := hra1
    htone := by
      have hok : BufOk regions (elay.slot 20) FP_L_W true := by simpa using elay.slot_ok (idx := 20) (w := 1) (by decide)
      rw [hmem1.getS_eq hok.lt_pow64 (fun w hw h => by
        unfold EnumAllMod EnumScratchMod InRange at h
        simp only [FPLayout.slot, FPLayout.tb] at h hge_eb
        rcases h with (h|h|h|h)|h|h <;> omega), htone]
    hrem0 := hrem0_1
    hD := fun j hj => by
      have hok := elay.dAddr_ok (j := a + j) (by omega)
      have hge_d : elay.slot 20 + 8 * FP_L_W ≤ elay.dBase := by
        simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
      have hlt_eb : elay.dAddr (a + j) + 8 * FP_L_W ≤ elay.eb := by
        have h1 : (a + j) * (8 * FP_L_W) + 8 * FP_L_W ≤ k * (8 * FP_L_W) := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
        simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
          FPLayout.dAddr]; omega
      rw [hmem1.getS_eq hok.lt_pow64 (fun w hw h => by
        unfold EnumAllMod EnumScratchMod InRange at h
        simp only [FPLayout.dAddr, FPLayout.slot, FPLayout.tb] at h hge_d hlt_eb
        rcases h with (h|h|h|h)|h|h <;> omega), hD_mem j hj]
    hMU := fun i j hi hij => by
      have hok := elay.muAddr_ok (a := a + i) (b := a + j) (by omega) (by omega)
      have hge_mu : elay.slot 20 + 8 * FP_L_W ≤ elay.muBase := by
        simp only [FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
          FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
      have hlt_eb : ∀ w < FP_L_MU, elay.muAddr (a + i) (a + j) + 8 * w < elay.eb := fun w hw => by
        have hm_lt := elay.muTriIdx_lt (a := a + i) (b := a + j) (by omega) (by omega)
        have h1 : elay.muTriIdx (a + i) (a + j) * FP_L_MU + w < (k * (k - 1) / 2) * FP_L_MU := by
          have := Nat.mul_le_mul_right FP_L_MU hm_lt; rw [Nat.succ_mul] at this; omega
        have h2 : elay.muTriIdx (a + i) (a + j) * (8 * FP_L_MU) + 8 * w < (k * (k - 1) / 2) * (8 * FP_L_MU) := by
          have := Nat.mul_le_mul_left 8 h1; linarith
        simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muAddr]; linarith
      rw [hmem1.getS_eq hok.lt_pow64 (fun w hw h => by
        have hlt := hlt_eb w hw
        unfold EnumAllMod EnumScratchMod InRange at h
        simp only [FPLayout.muAddr, FPLayout.slot, FPLayout.tb] at h hge_mu hlt
        rcases h with (h|h|h|h)|h|h <;> omega), hMU_mem i j hi hij]
  }
  have hsub1 : b - a - 1 + 1 = b - a := by omega
  obtain ⟨sf, bestRem1, bestX1, r2, hregsf, hmem2, _, heq_f, hbrf, hbxf, hbInv1, _, hmin1⟩ :=
    run_en_dfs elay MU D hab hret harith (b - a - 1) (by omega)
      (fun _ => 0) (fun t => if t = 0 then 1 else 0) (fpRem0 (D a)) (fpRem0 (D a)) s1
      hrem0_pos (by rw [hsub1, fpTailRho_self]; omega)
      ⟨hrem0_pos.le, le_rfl, fun h => (lt_irrefl _ h).elim⟩
      hpc1 hregs1 hst1 hcur_1
      (by simp only [show ¬(∃ t, b - a - 1 < t ∧ t < b - a ∧ (0 : Int) ≠ 0) by rintro ⟨t, h1, h2, _⟩; omega, ite_false]; exact hnz_1)
      (by rw [hsub1]; exact hremq_1)
      (fun u hu1 hu2 => by omega)
      hbr_1 hbx_1
  -- Exact top-level cycle bound: fpPadRem (q) (fpRem0) / fpRTop (q) = 1
  have hu1 : fpPadRem FP_P D a (b - a - 1 + 1) (fpRem0 (D a)) / fpRTop FP_P D a (b - a) = 1 := by
    rw [hsub1]; exact div_self harith.hRtop_pos.ne'
  have hcy2 : fpDfsBound aBound (b - a) (b - a - 1)
      (fpPadRem FP_P D a (b - a - 1 + 1) (fpRem0 (D a)) / fpRTop FP_P D a (b - a)) =
      fpEllipTotal aBound (cyEnFresh (b - a)) (cyEnTryLeaf (b - a)) cyEnTryInt cyEnTryFailCost cyEnTailUp (b - a - 1) := by
    unfold fpDfsBound; rw [hu1, fpEllipPoly_one, Nat.floor_natCast]
  -- Trigger BestInv via fp_e0_in_tree!
  have he0 := fp_e0_in_tree (P := FP_P) (MU := MU) (D := D) (a := a) (q := b - a) hq_pos hDa_pos
  have hbr_le_Da : bestRem1 ≤ D a := by
    have h1 := hmin1 (fun t => if t = 0 then 1 else 0) (fun u hu1 hu2 => by omega) ⟨0, hq_pos, by simp⟩ he0.2
    rw [he0.1] at h1; exact h1
  have hbr_lt : bestRem1 < fpRem0 (D a) := lt_of_le_of_lt hbr_le_Da (fpRem0_gt hDa_pos)
  obtain ⟨hnz_bx, hrho_bx⟩ := hbInv1.2.2 hbr_lt
  refine ⟨sf, bestX1, (r1.thenDo r2).mono (le_of_eq (by unfold cyEnBlock; rw [hcy2])) (le_of_eq (by unfold cyEnBlock; rw [hcy2])),
    heq_f hsub1, hregsf, hmem1.trans (hmem2.mono fun _ h => enumDfsMod_to_all elay (by omega) h),
    enumPtrs_of_dfsMod (r := b - a - 1) (by omega) hptrs1 hmem2, hbxf, hnz_bx, hbrf.trans hrho_bx.symm, hbrf ▸ hbr_le_Da, ?_⟩
  intro y hy_nz
  rw [hrho_bx]
  by_cases hlt : fpRho FP_P MU D a (b - a) y < fpRem0 (D a)
  · exact hmin1 y (fun u hu1 hu2 => by omega) hy_nz hlt
  · exact le_trans hbr_lt.le (not_lt.mp hlt)

end HermiteSVP.Gen
