import Submission.LLLMathGen2
import Submission.Blichfeldt1914

section _mod_Submission_GenFPEnumBlock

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
      have hlt_sb : ∀ w < FP_L_MU, elay.muAddr (a + i) (a + j) + 8 * w < elay.sb := fun w hw =>
        elay.muAddr_add_lt_sb (a := a + i) (b := a + j) (by omega) (by omega) hw
      have hsb_eb : elay.sb ≤ elay.eb := by
        simp only [EnumLayout.eb]; exact elay.sb_le_sbEnd
      have hlt_eb : ∀ w < FP_L_MU, elay.muAddr (a + i) (a + j) + 8 * w < elay.eb := fun w hw =>
        lt_of_lt_of_le (hlt_sb w hw) hsb_eb
      rw [hmem1.getS_eq hok.lt_pow64 (fun w hw h => by
        have hlt := hlt_sb w hw
        have hlt_eb' := hlt_eb w hw
        unfold EnumAllMod EnumScratchMod InRange at h
        simp only [FPLayout.slot, FPLayout.tb] at h hlt hlt_eb'
        rcases h with (h|h|h|h)|h|h <;> omega), hMU_mem i j hi hij]
  }
  have hsub1 : b - a - 1 + 1 = b - a := by omega
  obtain ⟨sf, bestRem1, bestX1, r2, hregsf, hmem2, _, heq_f, _, hbxf, hbInv1, _, hmin1⟩ :=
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
    enumPtrs_of_dfsMod (r := b - a - 1) (by omega) hptrs1 hmem2, hbxf, hnz_bx, ?_⟩
  intro y hy_nz
  rw [hrho_bx]
  by_cases hlt : fpRho FP_P MU D a (b - a) y < fpRem0 (D a)
  · exact hmin1 y (fun u hu1 hu2 => by omega) hy_nz hlt
  · exact le_trans hbr_lt.le (not_lt.mp hlt)

end HermiteSVP.Gen

end _mod_Submission_GenFPEnumBlock

section _mod_Submission_FPDBKZLayout

/-!
# Layout, Frame Predicates & Stepping Helpers for Fixed-Point Dual-BKZ (`FPDBKZLayout`)

100% parameterized in `(FP_N, FP_MAX_Q, DBKZ_K, DBKZ_L_EXP, FP_P_WORDS, FP_P, FP_L_B, FP_L_BTMP, FP_L_MU, FP_L_W)`.
Places a complete `EnumLayout regions DBKZ_K inL outL` at `dualSb = db + 192 + 8 * DBKZ_K`, allowing
`run_fp_enum_block` to run directly on BOTH primal blocks `[a, a + K)` and dual blocks `(0, K)`
with ZERO edits to any of the 33 verified base modules (`PC 91..1821`).
-/

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

-- =====================================================================
-- 1. DBKZLayout & Dual EnumLayout Embedding
-- =====================================================================

/-- Words occupied by the embedded dual non-MU scratch region. -/
def dbkzDualNonMuWords : Nat :=
  32 + 21 * FP_L_W + DBKZ_K * DBKZ_K * FP_L_B + DBKZ_K * FP_L_BTMP +
    3 * DBKZ_K * FP_L_W

/-- Words occupied by the embedded dual MU triangle. -/
def dbkzDualMuWords : Nat :=
  (DBKZ_K * (DBKZ_K - 1) / 2) * FP_L_MU

/-- Words occupied by the embedded `FPLayout regions DBKZ_K` scratch region for dual enumeration. -/
def dbkzDualFPWords : Nat := dbkzDualNonMuWords + dbkzDualMuWords

/-- Extra scratch words above `elay.enumEnd` used by Dual-BKZ (`dbkzHdr` + `uArr` + gap + dualMu + dualEnumLayout). -/
def dbkzExtraWords : Nat :=
  24 + DBKZ_K + 5 + dbkzDualFPWords + fpEnumWords

/-- Complete non-overlapping memory layout for Fixed-Point Dual-BKZ. -/
structure DBKZLayout (regions : MemoryRegions) (k inL outL : Nat) extends EnumLayout regions k inL outL where
  hK2 : 2 ≤ DBKZ_K
  hKN : DBKZ_K ≤ FP_N
  hK_eq : FP_MAX_Q = DBKZ_K
  hdbkz_ok : BufOk regions toEnumLayout.enumEnd dbkzExtraWords true
  hdbkz_lt : toEnumLayout.enumEnd + 8 * dbkzExtraWords < 2 ^ 63
  hmu_in : toFPLayout.muStore = inBase + 48

namespace DBKZLayout

variable {regions : MemoryRegions} {k inL outL : Nat} (dlay : DBKZLayout regions k inL outL)

def db : Nat := dlay.toEnumLayout.enumEnd
def uBase : Nat := dlay.db + 192
def uAddr (r : Nat) : Nat := dlay.uBase + 8 * r
def dualMuBase : Nat := dlay.uBase + 8 * DBKZ_K + 40
def dualMuEnd : Nat := dlay.dualMuBase + 8 * dbkzDualMuWords
def dualSb : Nat := dlay.dualMuEnd
def dualTb : Nat := dlay.dualSb + 256
def dualBBase : Nat := dlay.dualTb + 21 * (8 * FP_L_W)
def dualBStride (_ : DBKZLayout regions k inL outL) : Nat := 8 * FP_L_B * DBKZ_K
def dualBtmpBase : Nat := dlay.dualBBase + DBKZ_K * dlay.dualBStride
def dualDBase : Nat := dlay.dualBtmpBase + DBKZ_K * (8 * FP_L_BTMP)
def dualRBase : Nat := dlay.dualDBase + DBKZ_K * (8 * FP_L_W)
def dualMuRowBase : Nat := dlay.dualRBase + DBKZ_K * (8 * FP_L_W)
def dualEb : Nat := dlay.dualMuRowBase + DBKZ_K * (8 * FP_L_W)
def dbkzEnd : Nat := dlay.db + 8 * dbkzExtraWords

def dualDAddr (r : Nat) : Nat := dlay.dualDBase + r * (8 * FP_L_W)
def dualMuAddr (i j : Nat) : Nat := dlay.dualMuBase + (i * (i - 1) / 2 + j) * (8 * FP_L_MU)
def dualSlot (idx : Nat) : Nat := dlay.dualTb + idx * (8 * FP_L_W)

theorem dualEb_eq : dlay.dualEb = dlay.dualSb + 8 * dbkzDualNonMuWords := by
  simp only [dualEb, dualSb, dualMuEnd, dualMuBase, dualMuRowBase, dualRBase, dualDBase, dualBtmpBase, dualBBase,
    dualBStride, dualTb, dbkzDualNonMuWords, dbkzDualMuWords]
  ring

theorem dbkzEnd_eq : dlay.dbkzEnd = dlay.dualEb + 8 * fpEnumWords := by
  simp only [dbkzEnd, dbkzExtraWords, dbkzDualFPWords, dbkzDualNonMuWords, dbkzDualMuWords,
    dualEb_eq, dualSb, dualMuEnd, dualMuBase, uBase]
  ring

theorem db_ge_eb : dlay.eb + 8 * fpEnumWords = dlay.db :=
  dlay.enumEnd_eq.symm

theorem db_lt_pow64 : dlay.db + 192 < 2 ^ 64 := by
  have h := dlay.hdbkz_lt; unfold db; unfold dbkzExtraWords at h; omega

theorem dbkzEnd_lt_pow63 : dlay.dbkzEnd < 2 ^ 63 := dlay.hdbkz_lt

theorem dbkzEnd_lt_pow64 : dlay.dbkzEnd < 2 ^ 64 :=
  lt_trans dlay.hdbkz_lt (by decide)

theorem bBase_end_lt63 : dlay.bBase + k * dlay.bStride < 2 ^ 63 := by
  have h1 := dlay.hdbkz_lt
  have h2 := dlay.enumEnd_eq
  have h3 := dlay.sbEnd_eq
  simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase,
    FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at h2 h3
  omega

theorem dbHdr_ok : BufOk regions dlay.db 24 true :=
  dlay.hdbkz_ok.sub (off := 0) (n := 24) (by unfold dbkzExtraWords; omega)

theorem uArr_ok : BufOk regions dlay.uBase DBKZ_K true := by
  have h := dlay.hdbkz_ok.sub (off := 24) (n := DBKZ_K) (by unfold dbkzExtraWords; omega)
  rwa [show dlay.toEnumLayout.enumEnd + 8 * 24 = dlay.uBase by simp [uBase, db]] at h

theorem dualMuStore_ok : BufOk regions dlay.dualMuBase dbkzDualMuWords true := by
  have h := dlay.hdbkz_ok.sub (off := 24 + DBKZ_K + 5) (n := dbkzDualMuWords)
    (by unfold dbkzExtraWords dbkzDualFPWords; omega)
  rwa [show dlay.toEnumLayout.enumEnd + 8 * (24 + DBKZ_K + 5) = dlay.dualMuBase by
    simp [dualMuBase, uBase, db]; ring] at h

theorem dualFP_ok : BufOk regions dlay.dualSb dbkzDualNonMuWords true := by
  have h := dlay.hdbkz_ok.sub (off := 24 + DBKZ_K + 5 + dbkzDualMuWords) (n := dbkzDualNonMuWords)
    (by unfold dbkzExtraWords dbkzDualFPWords; omega)
  rwa [show dlay.toEnumLayout.enumEnd + 8 * (24 + DBKZ_K + 5 + dbkzDualMuWords) = dlay.dualSb by
    simp [dualSb, dualMuEnd, dualMuBase, uBase, db]; ring] at h

theorem dualEnum_ok : BufOk regions dlay.dualEb fpEnumWords true := by
  have h := dlay.hdbkz_ok.sub (off := 24 + DBKZ_K + 5 + dbkzDualFPWords) (n := fpEnumWords)
    (by unfold dbkzExtraWords; omega)
  rwa [show dlay.toEnumLayout.enumEnd + 8 * (24 + DBKZ_K + 5 + dbkzDualFPWords) = dlay.dualEb by
    rw [show dlay.dualEb = dlay.toEnumLayout.enumEnd + 8 * (24 + DBKZ_K + 5 + dbkzDualFPWords) by
      rw [dlay.dualEb_eq]; simp [dbkzDualFPWords, dualSb, dualMuEnd, dualMuBase, uBase, db]; ring]] at h

/-- Embedded `EnumLayout regions DBKZ_K inL outL` at `dualSb` (valid whenever `DBKZ_K ≤ k`),
enabling 100% direct reuse of `run_fp_enum_block` for dual block enumeration! -/
def dualEnumLayout (hkK : DBKZ_K ≤ k) : EnumLayout regions DBKZ_K inL outL where
  inBase := dlay.inBase
  outBase := dlay.outBase
  sb := dlay.dualSb
  muStore := dlay.dualMuBase
  hk1 := by have := dlay.hK2; omega
  hkN := dlay.hKN
  hinL1 := dlay.hinL1
  hinLB := dlay.hinLB
  houtL1 := dlay.houtL1
  houtL_lt := dlay.houtL_lt
  hin_ok := by
    have hmul : DBKZ_K * DBKZ_K * inL ≤ k * k * inL :=
      Nat.mul_le_mul_right inL (Nat.mul_le_mul hkK hkK)
    simpa using dlay.hin_ok.sub (off := 0) (n := DBKZ_K * DBKZ_K * inL) (by omega)
  hout_ok := by
    have hmul : DBKZ_K * outL ≤ k * outL := Nat.mul_le_mul_right outL hkK
    simpa using dlay.hout_ok.sub (off := 0) (n := DBKZ_K * outL) (by omega)
  hsb_ok := dlay.dualFP_ok
  hsb_lt := by
    have h1 := dlay.hdbkz_lt
    unfold dbkzExtraWords dbkzDualFPWords dbkzDualNonMuWords dbkzDualMuWords at h1
    simp only [dualSb, dualMuEnd, dualMuBase, dualEb, dualMuRowBase, dualRBase, dualDBase, dualBtmpBase,
      dualBBase, dualBStride, dualTb, uBase, db, dbkzDualNonMuWords, dbkzDualMuWords] at h1 ⊢
    omega
  hmuStore_ok := dlay.dualMuStore_ok
  hsb_formula := by
    simp only [dualSb, dualMuEnd, dbkzDualMuWords]
    ring
  hin_sb := by
    have h1 := dlay.hin_sb
    have hmul : DBKZ_K * DBKZ_K * inL ≤ k * k * inL :=
      Nat.mul_le_mul_right inL (Nat.mul_le_mul hkK hkK)
    have hge : dlay.sb ≤ dlay.dualSb := by
      have he := dlay.enumEnd_eq
      have hs := dlay.sbEnd_eq
      simp only [dualSb, dualMuEnd, dualMuBase, uBase, db, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase] at he hs ⊢
      omega
    omega
  hout_sb := by
    have h1 := dlay.hout_sb
    have hmul : DBKZ_K * outL ≤ k * outL := Nat.mul_le_mul_right outL hkK
    have hge : dlay.sb ≤ dlay.dualSb := by
      have he := dlay.enumEnd_eq
      have hs := dlay.sbEnd_eq
      simp only [dualSb, dualMuEnd, dualMuBase, uBase, db, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase] at he hs ⊢
      omega
    omega
  hin_out := by
    have h1 := dlay.hin_out
    have hmul : DBKZ_K * DBKZ_K * inL ≤ k * k * inL :=
      Nat.mul_le_mul_right inL (Nat.mul_le_mul hkK hkK)
    omega
  henum_ok := by
    have hEq : (FPLayout.sbEnd (regions := regions) (k := DBKZ_K) (inL := inL) (outL := outL)
      { inBase := dlay.inBase, outBase := dlay.outBase, sb := dlay.dualSb,
        muStore := dlay.dualMuBase,
        hk1 := by have := dlay.hK2; omega, hkN := dlay.hKN,
        hinL1 := dlay.hinL1, hinLB := dlay.hinLB, houtL1 := dlay.houtL1, houtL_lt := dlay.houtL_lt,
        hin_ok := by
          have hmul : DBKZ_K * DBKZ_K * inL ≤ k * k * inL :=
            Nat.mul_le_mul_right inL (Nat.mul_le_mul hkK hkK)
          simpa using dlay.hin_ok.sub (off := 0) (n := DBKZ_K * DBKZ_K * inL) (by omega),
        hout_ok := by
          have hmul : DBKZ_K * outL ≤ k * outL := Nat.mul_le_mul_right outL hkK
          simpa using dlay.hout_ok.sub (off := 0) (n := DBKZ_K * outL) (by omega),
        hsb_ok := dlay.dualFP_ok,
        hsb_lt := by
          have h1 := dlay.hdbkz_lt; unfold dbkzExtraWords dbkzDualFPWords dbkzDualNonMuWords dbkzDualMuWords at h1
          simp only [dualSb, dualMuEnd, dualMuBase, dualEb, dualMuRowBase, dualRBase, dualDBase, dualBtmpBase,
            dualBBase, dualBStride, dualTb, uBase, db, dbkzDualNonMuWords, dbkzDualMuWords] at h1 ⊢
          omega,
        hmuStore_ok := dlay.dualMuStore_ok,
        hsb_formula := by
          simp only [dualSb, dualMuEnd, dbkzDualMuWords]
          ring,
        hin_sb := by
          have h1 := dlay.hin_sb
          have hmul : DBKZ_K * DBKZ_K * inL ≤ k * k * inL :=
            Nat.mul_le_mul_right inL (Nat.mul_le_mul hkK hkK)
          have hge : dlay.sb ≤ dlay.dualSb := by
            have he := dlay.enumEnd_eq; have hs := dlay.sbEnd_eq
            simp only [dualSb, dualMuEnd, dualMuBase, uBase, db, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase] at he hs ⊢; omega
          omega,
        hout_sb := by
          have h1 := dlay.hout_sb
          have hmul : DBKZ_K * outL ≤ k * outL := Nat.mul_le_mul_right outL hkK
          have hge : dlay.sb ≤ dlay.dualSb := by
            have he := dlay.enumEnd_eq; have hs := dlay.sbEnd_eq
            simp only [dualSb, dualMuEnd, dualMuBase, uBase, db, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase] at he hs ⊢; omega
          omega,
        hin_out := by
          have h1 := dlay.hin_out
          have hmul : DBKZ_K * DBKZ_K * inL ≤ k * k * inL :=
            Nat.mul_le_mul_right inL (Nat.mul_le_mul hkK hkK)
          omega }) = dlay.dualEb := by
      rw [FPLayout.sbEnd_eq, dlay.dualEb_eq]; rfl
    rw [hEq]; exact dlay.dualEnum_ok
  henum_lt := by
    have hEq : (FPLayout.sbEnd (regions := regions) (k := DBKZ_K) (inL := inL) (outL := outL)
      { inBase := dlay.inBase, outBase := dlay.outBase, sb := dlay.dualSb,
        muStore := dlay.dualMuBase,
        hk1 := by have := dlay.hK2; omega, hkN := dlay.hKN,
        hinL1 := dlay.hinL1, hinLB := dlay.hinLB, houtL1 := dlay.houtL1, houtL_lt := dlay.houtL_lt,
        hin_ok := by
          have hmul : DBKZ_K * DBKZ_K * inL ≤ k * k * inL :=
            Nat.mul_le_mul_right inL (Nat.mul_le_mul hkK hkK)
          simpa using dlay.hin_ok.sub (off := 0) (n := DBKZ_K * DBKZ_K * inL) (by omega),
        hout_ok := by
          have hmul : DBKZ_K * outL ≤ k * outL := Nat.mul_le_mul_right outL hkK
          simpa using dlay.hout_ok.sub (off := 0) (n := DBKZ_K * outL) (by omega),
        hsb_ok := dlay.dualFP_ok,
        hsb_lt := by
          have h1 := dlay.hdbkz_lt; unfold dbkzExtraWords dbkzDualFPWords dbkzDualNonMuWords dbkzDualMuWords at h1
          simp only [dualSb, dualMuEnd, dualMuBase, dualEb, dualMuRowBase, dualRBase, dualDBase, dualBtmpBase,
            dualBBase, dualBStride, dualTb, uBase, db, dbkzDualNonMuWords, dbkzDualMuWords] at h1 ⊢
          omega,
        hmuStore_ok := dlay.dualMuStore_ok,
        hsb_formula := by
          simp only [dualSb, dualMuEnd, dbkzDualMuWords]
          ring,
        hin_sb := by
          have h1 := dlay.hin_sb
          have hmul : DBKZ_K * DBKZ_K * inL ≤ k * k * inL :=
            Nat.mul_le_mul_right inL (Nat.mul_le_mul hkK hkK)
          have hge : dlay.sb ≤ dlay.dualSb := by
            have he := dlay.enumEnd_eq; have hs := dlay.sbEnd_eq
            simp only [dualSb, dualMuEnd, dualMuBase, uBase, db, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase] at he hs ⊢; omega
          omega,
        hout_sb := by
          have h1 := dlay.hout_sb
          have hmul : DBKZ_K * outL ≤ k * outL := Nat.mul_le_mul_right outL hkK
          have hge : dlay.sb ≤ dlay.dualSb := by
            have he := dlay.enumEnd_eq; have hs := dlay.sbEnd_eq
            simp only [dualSb, dualMuEnd, dualMuBase, uBase, db, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase] at he hs ⊢; omega
          omega,
        hin_out := by
          have h1 := dlay.hin_out
          have hmul : DBKZ_K * DBKZ_K * inL ≤ k * k * inL :=
            Nat.mul_le_mul_right inL (Nat.mul_le_mul hkK hkK)
          omega }) = dlay.dualEb := by
      rw [FPLayout.sbEnd_eq, dlay.dualEb_eq]; rfl
    rw [hEq, ← dlay.dbkzEnd_eq]; exact dlay.dbkzEnd_lt_pow64

@[simp] theorem dualEnumLayout_sb (hkK : DBKZ_K ≤ k) :
    (dlay.dualEnumLayout hkK).sb = dlay.dualSb := rfl
@[simp] theorem dualEnumLayout_tb (hkK : DBKZ_K ≤ k) :
    (dlay.dualEnumLayout hkK).tb = dlay.dualTb := rfl
@[simp] theorem dualEnumLayout_bBase (hkK : DBKZ_K ≤ k) :
    (dlay.dualEnumLayout hkK).bBase = dlay.dualBBase := rfl
@[simp] theorem dualEnumLayout_bStride (hkK : DBKZ_K ≤ k) :
    (dlay.dualEnumLayout hkK).bStride = dlay.dualBStride := rfl
@[simp] theorem dualEnumLayout_btmpBase (hkK : DBKZ_K ≤ k) :
    (dlay.dualEnumLayout hkK).btmpBase = dlay.dualBtmpBase := rfl
@[simp] theorem dualEnumLayout_dBase (hkK : DBKZ_K ≤ k) :
    (dlay.dualEnumLayout hkK).dBase = dlay.dualDBase := rfl
@[simp] theorem dualEnumLayout_rBase (hkK : DBKZ_K ≤ k) :
    (dlay.dualEnumLayout hkK).rBase = dlay.dualRBase := rfl
@[simp] theorem dualEnumLayout_muRowBase (hkK : DBKZ_K ≤ k) :
    (dlay.dualEnumLayout hkK).muRowBase = dlay.dualMuRowBase := rfl
@[simp] theorem dualEnumLayout_muBase (hkK : DBKZ_K ≤ k) :
    (dlay.dualEnumLayout hkK).muBase = dlay.dualEb := rfl
@[simp] theorem dualEnumLayout_eb (hkK : DBKZ_K ≤ k) :
    (dlay.dualEnumLayout hkK).eb = dlay.dualEb := by
  change (dlay.dualEnumLayout hkK).toFPLayout.sbEnd = dlay.dualEb
  rw [FPLayout.sbEnd_eq, dlay.dualEb_eq]; rfl
@[simp] theorem dualEnumLayout_dAddr (hkK : DBKZ_K ≤ k) (r : Nat) :
    (dlay.dualEnumLayout hkK).dAddr r = dlay.dualDAddr r := rfl
@[simp] theorem dualEnumLayout_muAddr (hkK : DBKZ_K ≤ k) (i j : Nat) :
    (dlay.dualEnumLayout hkK).muAddr i j = dlay.dualMuAddr i j := rfl
@[simp] theorem dualEnumLayout_slot (hkK : DBKZ_K ≤ k) (idx : Nat) :
    (dlay.dualEnumLayout hkK).slot idx = dlay.dualSlot idx := rfl

theorem dualDAddr_ok (hkK : DBKZ_K ≤ k) {r : Nat} (hr : r < DBKZ_K) :
    BufOk regions (dlay.dualDAddr r) FP_L_W true :=
  (dlay.dualEnumLayout hkK).dAddr_ok hr

theorem dualMuAddr_ok (hkK : DBKZ_K ≤ k) {i j : Nat} (hi : i < DBKZ_K) (hj : j < i) :
    BufOk regions (dlay.dualMuAddr i j) FP_L_MU true :=
  (dlay.dualEnumLayout hkK).muAddr_ok hi hj

theorem dualSlot_ok (hkK : DBKZ_K ≤ k) {idx w : Nat} (hw : idx + w ≤ 21) :
    BufOk regions (dlay.dualSlot idx) (w * FP_L_W) true :=
  (dlay.dualEnumLayout hkK).slot_ok hw

theorem dual_enumEnd_eq (hkK : DBKZ_K ≤ k) :
    (dlay.dualEnumLayout hkK).enumEnd = dlay.dbkzEnd := by
  rw [(dlay.dualEnumLayout hkK).enumEnd_eq, dlay.dualEnumLayout_eb hkK, dlay.dbkzEnd_eq]

end DBKZLayout

-- =====================================================================
-- 2. Write-Once Header Pointers (`DBKZPtrs`) & Frame Predicates
-- =====================================================================

/-- Write-once `dbkzHdr` pointers & saved original callee-saved `s`-registers (slots `db + 64..184`). -/
structure DBKZPtrs {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) (s : State) : Prop where
  hpu   : rdW s (dlay.db + 64)  = BitVec.ofNat 64 dlay.uBase
  hpdsb : rdW s (dlay.db + 72)  = BitVec.ofNat 64 dlay.dualSb
  hpdd  : rdW s (dlay.db + 80)  = BitVec.ofNat 64 dlay.dualDBase
  hpdmu : rdW s (dlay.db + 88)  = BitVec.ofNat 64 dlay.dualMuBase
  hpdeb : rdW s (dlay.db + 96)  = BitVec.ofNat 64 dlay.dualEb
  hpeb0 : rdW s (dlay.db + 104) = BitVec.ofNat 64 dlay.eb
  hs0   : rdW s (dlay.db + 112) = BitVec.ofNat 64 k
  hs3   : rdW s (dlay.db + 120) = BitVec.ofNat 64 dlay.bBase
  hs4   : rdW s (dlay.db + 128) = BitVec.ofNat 64 dlay.btmpBase
  hs5   : rdW s (dlay.db + 136) = BitVec.ofNat 64 dlay.sb
  hs6   : rdW s (dlay.db + 144) = BitVec.ofNat 64 dlay.tb
  hs7   : rdW s (dlay.db + 152) = BitVec.ofNat 64 dlay.dBase
  hs8   : rdW s (dlay.db + 160) = BitVec.ofNat 64 dlay.rBase
  hs9   : rdW s (dlay.db + 168) = BitVec.ofNat 64 dlay.muRowBase
  hs10  : rdW s (dlay.db + 176) = BitVec.ofNat 64 dlay.muStore
  hs11  : rdW s (dlay.db + 184) = BitVec.ofNat 64 dlay.bStride

/-- Write-once IO header slots `sb + 96..128` (`in_limbs, out_limbs, in_base, out_base`) + `T_ONE` + `dual_T_ONE`. -/
structure DBKZStatic {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) (s : State) : Prop where
  hptrs : DBKZPtrs dlay s
  hinL  : rdW s (dlay.sb + 96)  = BitVec.ofNat 64 inL
  houtL : rdW s (dlay.sb + 104) = BitVec.ofNat 64 outL
  hinB  : rdW s (dlay.sb + 112) = BitVec.ofNat 64 dlay.inBase
  houtB : rdW s (dlay.sb + 120) = BitVec.ofNat 64 dlay.outBase
  htone : getS s (dlay.slot 20) FP_L_W = 1
  hdtone : getS s (dlay.dualSlot 20) FP_L_W = 1

/-- Working memory touched during the Dual-BKZ main loop (after init, before writing output).
Strictly disjoint from:
  - `sb + 96..128` (IO header),
  - `slot 20` (`T_ONE`),
  - `db + 64..192` (`DBKZPtrs`),
  - `dualSlot 20` (`dual_T_ONE`),
  - `[inBase, sb)` (input & output buffers). -/
def DBKZLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) (a : Nat) : Prop :=
  InRange a dlay.sb (dlay.sb + 96) ∨
  InRange a (dlay.sb + 128) (dlay.slot 20) ∨
  InRange a dlay.bBase (dlay.db + 64) ∨
  InRange a dlay.uBase (dlay.dualSlot 20) ∨
  InRange a dlay.dualBBase dlay.dbkzEnd ∨
  InRange a dlay.muStore dlay.muEnd

theorem dbkzStatic_of_loopMod {regions : MemoryRegions} {k inL outL : Nat}
    {dlay : DBKZLayout regions k inL outL} {s s' : State}
    (hst : DBKZStatic dlay s) (hmem : MemExcept s s' (DBKZLoopMod dlay)) :
    DBKZStatic dlay s' := by
  have hord : dlay.sb + 128 ≤ dlay.slot 20 ∧ dlay.slot 20 + 8 * FP_L_W = dlay.bBase ∧
      dlay.bBase ≤ dlay.db ∧ dlay.db + 192 = dlay.uBase ∧
      dlay.uBase ≤ dlay.dualSb ∧ dlay.dualSb + 256 ≤ dlay.dualSlot 20 ∧
      dlay.dualSlot 20 + 8 * FP_L_W = dlay.dualBBase ∧ dlay.dualBBase ≤ dlay.dbkzEnd := by
    have h1 := dlay.enumEnd_eq; have h2 := dlay.sbEnd_eq; have h3 := dlay.dualEb_eq; have h4 := dlay.dbkzEnd_eq
    have hb_eb : dlay.bBase ≤ dlay.eb := by
      simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
        FPLayout.dBase, FPLayout.btmpBase]; omega
    have hdb_end : dlay.dualBBase ≤ dlay.dualEb := by
      simp only [DBKZLayout.dualEb, DBKZLayout.dualMuBase, DBKZLayout.dualMuRowBase, DBKZLayout.dualRBase,
        DBKZLayout.dualDBase, DBKZLayout.dualBtmpBase]; omega
    refine ⟨by simp only [FPLayout.slot, FPLayout.tb]; omega,
            by simp only [FPLayout.slot, FPLayout.bBase]; ring,
            by change dlay.bBase ≤ dlay.toEnumLayout.enumEnd; omega,
            rfl,
            by simp only [DBKZLayout.dualSb, DBKZLayout.dualMuEnd, dbkzDualMuWords, DBKZLayout.dualMuBase, DBKZ_K, FP_L_MU]; omega,
            by simp only [DBKZLayout.dualSlot, DBKZLayout.dualTb]; omega,
            by simp only [DBKZLayout.dualSlot, DBKZLayout.dualBBase]; ring,
            by omega⟩
  have hlt := dlay.dbkzEnd_lt_pow64
  have hme : dlay.muEnd = dlay.sb := dlay.toFPLayout.muEnd_eq_sb
  have hms : dlay.muStore ≤ dlay.muEnd := by
    rw [show dlay.muEnd = dlay.muStore + (k * (k - 1) / 2) * (8 * FP_L_MU) from rfl]
    exact Nat.le_add_right _ _
  have hdisj_io : ∀ a, dlay.sb + 96 ≤ a → a < dlay.sb + 128 → ¬ DBKZLoopMod dlay a := fun a h1 h2 hm => by
    unfold DBKZLoopMod InRange at hm; rcases hm with h|h|h|h|h|h <;> omega
  have hdisj_hdr : ∀ a, dlay.db + 64 ≤ a → a < dlay.db + 192 → ¬ DBKZLoopMod dlay a := fun a h1 h2 hm => by
    unfold DBKZLoopMod InRange at hm; rcases hm with h|h|h|h|h|h <;> omega
  have hdisj_t1 : ∀ i < FP_L_W, ¬ DBKZLoopMod dlay (dlay.slot 20 + 8 * i) := fun i hi hm => by
    unfold DBKZLoopMod InRange at hm; rcases hm with h|h|h|h|h|h <;> omega
  have hdisj_dt1 : ∀ i < FP_L_W, ¬ DBKZLoopMod dlay (dlay.dualSlot 20 + 8 * i) := fun i hi hm => by
    unfold DBKZLoopMod InRange at hm; rcases hm with h|h|h|h|h|h <;> omega
  exact {
    hptrs := {
      hpu   := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hpu
      hpdsb := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hpdsb
      hpdd  := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hpdd
      hpdmu := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hpdmu
      hpdeb := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hpdeb
      hpeb0 := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hpeb0
      hs0   := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hs0
      hs3   := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hs3
      hs4   := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hs4
      hs5   := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hs5
      hs6   := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hs6
      hs7   := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hs7
      hs8   := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hs8
      hs9   := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hs9
      hs10  := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hs10
      hs11  := (hmem _ (by omega) (hdisj_hdr _ (by omega) (by omega))).trans hst.hptrs.hs11
    }
    hinL  := (hmem _ (by omega) (hdisj_io _ (by omega) (by omega))).trans hst.hinL
    houtL := (hmem _ (by omega) (hdisj_io _ (by omega) (by omega))).trans hst.houtL
    hinB  := (hmem _ (by omega) (hdisj_io _ (by omega) (by omega))).trans hst.hinB
    houtB := (hmem _ (by omega) (hdisj_io _ (by omega) (by omega))).trans hst.houtB
    htone := (getS_congr fun i hi => hmem _ (by omega) (hdisj_t1 i hi)).trans hst.htone
    hdtone := (getS_congr fun i hi => hmem _ (by omega) (hdisj_dt1 i hi)).trans hst.hdtone
  }

/-- `EnumAllMod dlay.toEnumLayout` embeds cleanly into `DBKZLoopMod dlay`. -/
theorem enumAllMod_to_dbkzLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) {a : Nat}
    (h : EnumAllMod dlay.toEnumLayout a) : DBKZLoopMod dlay a := by
  have h1 := dlay.enumEnd_eq; have h2 := dlay.sbEnd_eq
  have hord : dlay.sb + 240 < dlay.slot 20 ∧ dlay.sb + 248 < dlay.slot 20 ∧
      dlay.bBase ≤ dlay.eb ∧ dlay.toEnumLayout.enumEnd = dlay.db := by
    refine ⟨by simp only [FPLayout.slot, FPLayout.tb]; omega,
            by simp only [FPLayout.slot, FPLayout.tb]; omega,
            by simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase,
                FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega,
            rfl⟩
  unfold EnumAllMod EnumScratchMod InRange at h
  unfold DBKZLoopMod InRange
  rcases h with (h|h|h|h)|h|h
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by simp only [FPLayout.tb] at h; omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))

/-- `EnumAllMod (dlay.dualEnumLayout hkK)` embeds cleanly into `DBKZLoopMod dlay`. -/
theorem dualEnumAllMod_to_dbkzLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) (hkK : DBKZ_K ≤ k) {a : Nat}
    (h : EnumAllMod (dlay.dualEnumLayout hkK) a) : DBKZLoopMod dlay a := by
  have heq_end := dlay.dual_enumEnd_eq hkK
  have hord : dlay.uBase ≤ dlay.dualSb ∧ dlay.dualSb + 256 ≤ dlay.dualSlot 20 ∧
      dlay.dualBBase ≤ dlay.dualEb := by
    simp only [DBKZLayout.dualSb, DBKZLayout.dualMuEnd, dbkzDualMuWords, DBKZLayout.dualSlot,
      DBKZLayout.dualTb, DBKZLayout.dualBBase, DBKZLayout.dualEb, DBKZLayout.dualMuBase,
      DBKZLayout.dualMuRowBase, DBKZLayout.dualRBase, DBKZLayout.dualDBase, DBKZLayout.dualBtmpBase]
    omega
  unfold EnumAllMod EnumScratchMod InRange at h
  rw [dlay.dualEnumLayout_sb hkK, dlay.dualEnumLayout_tb hkK, dlay.dualEnumLayout_slot hkK 20,
      dlay.dualEnumLayout_eb hkK, heq_end] at h
  unfold DBKZLoopMod InRange
  rcases h with (h|h|h|h)|h|h
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp only [DBKZLayout.dualTb] at h; omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))

/-- `FPLLLMod dlay.toFPLayout` (from `fplll_run`) embeds cleanly into `DBKZLoopMod dlay`. -/
theorem fplllMod_to_dbkzLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) {a : Nat}
    (h : FPLLLMod dlay.toFPLayout a) : DBKZLoopMod dlay a := by
  have h1 := dlay.enumEnd_eq
  have hord : dlay.sb + 256 ≤ dlay.slot 20 ∧ dlay.slot 11 ≤ dlay.slot 20 ∧
      dlay.slot 15 ≥ dlay.sb + 128 ∧ dlay.slot 18 ≤ dlay.slot 20 ∧
      dlay.bBase ≤ dlay.rBase ∧ dlay.muBase ≤ dlay.sbEnd ∧ dlay.sbEnd ≤ dlay.db := by
    refine ⟨by simp only [FPLayout.slot, FPLayout.tb]; omega,
            by simp only [FPLayout.slot]; omega,
            by simp only [FPLayout.slot, FPLayout.tb]; omega,
            by simp only [FPLayout.slot]; omega,
            by simp only [FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega,
            by simp only [FPLayout.sbEnd]; omega,
            by change dlay.eb ≤ dlay.toEnumLayout.enumEnd; omega⟩
  unfold FPLLLMod FPCholMod FPCholLoopMod FPGramMod FPGramLoopMod MulsHdr SdivHdr InRange at h
  unfold DBKZLoopMod InRange
  rcases h with h|h|h|(h|(((h|h|h|h|(h|h|h|h)|h|h)|h|h|h|h|(h|h|h)|h|h)))|h|h
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by simp only [FPLayout.tb] at h; omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by simp only [FPLayout.tb] at h; omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

-- =====================================================================
-- 3. Additional RV64IM Instruction Step Helpers (`DIVU`, `XOR`, Signed ALU, Branches)
-- =====================================================================

/-- Existential step for `DIVU rd, rs1, rs2` (4 cycles) on positive divisor `0 < b < 2^64`. -/
theorem step_divu_nat_ex {regions : MemoryRegions} {s : State} {idx a b : Nat} {rd rs1 rs2 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.DIVU rd rs1 rs2)))
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 a) (hrs2 : s.getReg rs2 = BitVec.ofNat 64 b)
    (ha : a < 2 ^ 64) (hb0 : 0 < b) (hb : b < 2 ^ 64) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 4 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (a / b) ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have hdiv : rv64_divu (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a / b) := by
    unfold rv64_divu
    have hne : (BitVec.ofNat 64 b == 0#64) = false := by
      simp only [beq_eq_false_iff_ne]
      intro hc
      have htn := congrArg BitVec.toNat hc
      rw [bv64_toNat_eq hb] at htn
      simp at htn; omega
    rw [hne, if_neg Bool.false_ne_true]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, bv64_toNat_eq ha, bv64_toNat_eq hb,
        bv64_toNat_eq (lt_of_le_of_lt (Nat.div_le_self a b) ha)]
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := BitVec.ofNat 64 (a / b))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, hrs2, hdiv]) hrd
  simpa only [instructionCycles] using h

/-- Existential step for `XOR rd, rs1, rs2` (1 cycle). -/
theorem step_xor_ex {regions : MemoryRegions} {s : State} {idx : Nat} {v1 v2 : BitVec 64}
    {rd rs1 rs2 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.XOR rd rs1 rs2)))
    (hrs1 : s.getReg rs1 = v1) (hrs2 : s.getReg rs2 = v2) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = v1 ^^^ v2 ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd) (val := v1 ^^^ v2)
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, hrs2]) hrd
  simpa only [instructionCycles] using h

/-- Existential step for signed `ADDI rd, rs1, 0` (`mv` on arbitrary `BitVec 64`). -/
theorem step_mv_bv_ex {regions : MemoryRegions} {s : State} {idx : Nat} {v : BitVec 64}
    {rd rs1 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd rs1 (0 : BitVec 12))))
    (hrs1 : s.getReg rs1 = v) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = v ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd) (val := v)
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, sext12_zero, BitVec.add_zero]) hrd
  simpa only [instructionCycles] using h

/-- Existential step for `SUB rd, x0, rs2` (64-bit two's-complement negation). -/
theorem step_neg_int_ex {regions : MemoryRegions} {s : State} {idx : Nat} {x : Int}
    {rd rs2 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SUB rd .x0 rs2)))
    (hrs2 : s.getReg rs2 = BitVec.ofInt 64 x) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofInt 64 (-x) ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have hneg : (0#64 : BitVec 64) - BitVec.ofInt 64 x = BitVec.ofInt 64 (-x) := by
    rw [BitVec.zero_sub, BitVec.ofInt_neg]
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := BitVec.ofInt 64 (-x))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, hrs2, hneg]) hrd
  simpa only [instructionCycles] using h

/-- Existential step for signed `SUB rd, rs1, rs2`. -/
theorem step_sub_int_ex {regions : MemoryRegions} {s : State} {idx : Nat} {x y : Int}
    {rd rs1 rs2 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SUB rd rs1 rs2)))
    (hrs1 : s.getReg rs1 = BitVec.ofInt 64 x) (hrs2 : s.getReg rs2 = BitVec.ofInt 64 y)
    (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofInt 64 (x - y) ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have hsub : BitVec.ofInt 64 x - BitVec.ofInt 64 y = BitVec.ofInt 64 (x - y) := by
    rw [sub_eq_add_neg (a := x), BitVec.ofInt_add, BitVec.ofInt_neg]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_neg]
    have hx := (BitVec.ofInt 64 x).isLt; have hy := (BitVec.ofInt 64 y).isLt
    omega
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := BitVec.ofInt 64 (x - y))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, hrs2, hsub]) hrd
  simpa only [instructionCycles] using h

/-- Existential step for signed `MUL rd, rs1, rs2` (2 cycles). -/
theorem step_mul_int_ex {regions : MemoryRegions} {s : State} {idx : Nat} {x y : Int}
    {rd rs1 rs2 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.MUL rd rs1 rs2)))
    (hrs1 : s.getReg rs1 = BitVec.ofInt 64 x) (hrs2 : s.getReg rs2 = BitVec.ofInt 64 y)
    (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 2 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofInt 64 (x * y) ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := BitVec.ofInt 64 (x * y))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, hrs2, ← BitVec.ofInt_mul]) hrd
  simpa only [instructionCycles] using h

/-- `BitVec.ofNat 64 a + signExtend12 (BitVec.ofNat 12 (4096 - off)) = BitVec.ofNat 64 (a - off)`
when `0 < off ≤ 2048` and `off ≤ a < 2^64`. -/
theorem bv64_add_sext12_neg_nat {a off : Nat} (hoff0 : 0 < off) (hoff : off ≤ 2048)
    (hle : off ≤ a) (halt : a < 2 ^ 64) :
    BitVec.ofNat 64 a + signExtend12 (BitVec.ofNat 12 (4096 - off)) = BitVec.ofNat 64 (a - off) := by
  have hse : (signExtend12 (BitVec.ofNat 12 (4096 - off))).toNat = 2 ^ 64 - off := by
    have hmsb : (BitVec.ofNat 12 (4096 - off)).msb = true := by
      rw [BitVec.msb_eq_toNat, BitVec.toNat_ofNat]
      exact decide_eq_true (by omega)
    simp only [signExtend12, BitVec.toNat_signExtend, hmsb, ↓reduceIte,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv64_toNat_eq halt, bv64_toNat_eq (by omega), hse]
  omega

/-- Existential step for `ADDI rd, rs1, -off` (`0 < off ≤ 2048`, `off ≤ a < 2^64`). -/
theorem step_addi_neg_nat_ex {regions : MemoryRegions} {s : State} {idx a off : Nat}
    {rd rs1 : Reg} {imm : BitVec 12}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd rs1 imm)))
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 a) (hrd : rd ≠ .x0)
    (himm : imm = BitVec.ofNat 12 (4096 - off))
    (hoff0 : 0 < off) (hoff : off ≤ 2048) (hle : off ≤ a) (halt : a < 2 ^ 64) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (a - off) ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := BitVec.ofNat 64 (a - off))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, himm, bv64_add_sext12_neg_nat hoff0 hoff hle halt]) hrd
  simpa only [instructionCycles] using h

/-- Signed `XOR` sign-bit characterization for `int64` operands. -/
theorem bv64_xor_slt_zero_iff {x y : Int}
    (hxlo : -(2 ^ 63 : Int) ≤ x) (hxhi : x < 2 ^ 63)
    (hylo : -(2 ^ 63 : Int) ≤ y) (hyhi : y < 2 ^ 63) :
    BitVec.slt (BitVec.ofInt 64 x ^^^ BitVec.ofInt 64 y) 0#64 = true ↔
      (x < 0 ∧ 0 ≤ y) ∨ (0 ≤ x ∧ y < 0) := by
  have hslt : ∀ v : BitVec 64, BitVec.slt v 0#64 = v.msb := fun v => by
    apply Bool.eq_iff_iff.mpr
    rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_zero, BitVec.msb_eq_toInt]
    simp
  rw [hslt, BitVec.msb_xor, BitVec.msb_eq_toInt, BitVec.msb_eq_toInt,
      bv64_toInt_ofInt hxlo hxhi, bv64_toInt_ofInt hylo hyhi]
  by_cases hx : x < 0 <;> by_cases hy : y < 0 <;> simp [hx, hy] <;> omega

/-- `BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n`. -/
theorem bv64_ofInt_natCast (n : Nat) : BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofInt]

/-- Compact `BGE` step helper (handles both taken and not-taken via `BitVec.slt`). -/
theorem step_bge_ex {regions : MemoryRegions} {s : State} {idx target : Nat}
    {rs1 rs2 : Reg} {off : BitVec 13}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BGE rs1 rs2 off)))
    (hcond : (¬ BitVec.slt (s.getReg rs1) (s.getReg rs2) ∧
        BitVec.ofNat 64 (4096 + 4 * idx) + signExtend13 off = BitVec.ofNat 64 (4096 + 4 * target)) ∨
      (BitVec.slt (s.getReg rs1) (s.getReg rs2) ∧ target = idx + 1)) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * target) ∧
      s'.mem = s.mem ∧ (∀ r, s'.getReg r = s.getReg r) := by
  refine step_br_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl ?_
  dsimp only [execInstrBr]
  rcases hcond with ⟨hnt, hpc'⟩ | ⟨ht, rfl⟩
  · rw [if_pos hnt, hpc, hpc']
  · rw [if_neg (not_not.mpr ht), hpc, pc_add4]

/-- Compact `BLT` step helper (handles both taken and not-taken via `BitVec.slt`). -/
theorem step_blt_ex {regions : MemoryRegions} {s : State} {idx target : Nat}
    {rs1 rs2 : Reg} {off : BitVec 13}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BLT rs1 rs2 off)))
    (hcond : (BitVec.slt (s.getReg rs1) (s.getReg rs2) ∧
        BitVec.ofNat 64 (4096 + 4 * idx) + signExtend13 off = BitVec.ofNat 64 (4096 + 4 * target)) ∨
      (¬ BitVec.slt (s.getReg rs1) (s.getReg rs2) ∧ target = idx + 1)) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * target) ∧
      s'.mem = s.mem ∧ (∀ r, s'.getReg r = s.getReg r) := by
  refine step_br_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl ?_
  dsimp only [execInstrBr]
  rcases hcond with ⟨ht, hpc'⟩ | ⟨hnt, rfl⟩
  · rw [if_pos ht, hpc, hpc']
  · rw [if_neg hnt, hpc, pc_add4]

/-- Compact `BEQ` step helper (handles both taken and not-taken). -/
theorem step_beq_ex {regions : MemoryRegions} {s : State} {idx target : Nat}
    {rs1 rs2 : Reg} {off : BitVec 13}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BEQ rs1 rs2 off)))
    (hcond : (s.getReg rs1 = s.getReg rs2 ∧
        BitVec.ofNat 64 (4096 + 4 * idx) + signExtend13 off = BitVec.ofNat 64 (4096 + 4 * target)) ∨
      (s.getReg rs1 ≠ s.getReg rs2 ∧ target = idx + 1)) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * target) ∧
      s'.mem = s.mem ∧ (∀ r, s'.getReg r = s.getReg r) := by
  refine step_br_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl ?_
  dsimp only [execInstrBr]
  rcases hcond with ⟨heq, hpc'⟩ | ⟨hne, rfl⟩
  · rw [heq, if_pos (beq_self_eq_true _), hpc, hpc']
  · rw [if_neg (by simp [hne]), hpc, pc_add4]

-- =====================================================================
-- 4. Multi-Instruction Macro Steppers (`step_calc_db_ex`, `step_mu_tri_addr_ex`)
-- =====================================================================

/-- Step the 10-instruction `calc_db(t0=.x5, t1=.x6)` macro (12 cycles) computing `t0 := dlay.db`. -/
theorem step_calc_db_ex {regions : MemoryRegions} {k inL outL : Nat}
    {dlay : DBKZLayout regions k inL outL} {s : State} {idx : Nat}
    {imm0 imm65 imm1120 : BitVec 12}
    (hidx : idx + 10 < 2 ^ 40)
    (hN_lt : FP_N < 2 ^ 20)
    (hLmu_lt : 8 * FP_L_MU < 2048)
    (hMult_lt : 2 * DBKZ_K + 3 < 2048)
    (hConst_lt : 8 * (16 + 4 * DBKZ_K) < 2048)
    (himm0 : imm0 = BitVec.ofNat 12 0)
    (himm65 : imm65 = BitVec.ofNat 12 (2 * DBKZ_K + 3))
    (himm1120 : imm1120 = BitVec.ofNat 12 (32 * DBKZ_K + 128))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hregs : FPRegs dlay.toFPLayout s)
    (hd0 : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 imm0)))
    (hd1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)))
    (hd2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.ADD .x5 .x25 .x6)))
    (hd3 : (image.code[idx + 3]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 imm65)))
    (hd4 : (image.code[idx + 4]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)))
    (hd5 : (image.code[idx + 5]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)))
    (hd6 : (image.code[idx + 6]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 imm1120)))
    (hd7 : (image.code[idx + 7]?).bind decodeInstruction = some (.base (.ADDI .x6 .x5 (0 : BitVec 12))))
    (hd8 : (image.code[idx + 8]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (0 : BitVec 12))))
    (hd9 : (image.code[idx + 9]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (0 : BitVec 12)))) :
    ∃ s' : State, GuardedRunsLe regions s s' 12 12 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 10)) ∧
      s'.mem = s.mem ∧
      s'.getReg .x5 = BitVec.ofNat 64 dlay.db ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → s'.getReg r = s.getReg r) := by
  have hk1 := dlay.hk1; have hkN := dlay.hkN
  obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_addi_nat_ex (idx := idx) (rd := .x6) (rs1 := .x8) (off := 0)
    (by omega) hpc hd0 hregs.hx8 (by decide) himm0 (by decide)
  have hx18_1 : s1.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) :=
    (hr1 .x18 (by decide)).trans hregs.hx18
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_mul_nat_ex (idx := idx + 1) (by omega) hpc1 hd1
    hx6_1 hx18_1 (by decide)
  have hx25_2 : s2.getReg .x25 = BitVec.ofNat 64 dlay.toFPLayout.muRowBase :=
    (hr2 .x25 (by decide)).trans ((hr1 .x25 (by decide)).trans hregs.hx25)
  obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_add_nat_ex (idx := idx + 2) (by omega) hpc2 hd2
    hx25_2 hx6_2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_addi_nat_ex (idx := idx + 3) (rd := .x6) (rs1 := .x0) (off := 2 * DBKZ_K + 3)
    (by omega) hpc3 hd3 (getReg_x0 _) (by decide) himm65 (by omega)
  have hx18_4 : s4.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) :=
    (hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans hx18_1))
  obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_mul_nat_ex (idx := idx + 4) (by omega) hpc4 hd4
    hx6_4 hx18_4 (by decide)
  have hx5_5 : s5.getReg .x5 = s3.getReg .x5 :=
    (hr5 .x5 (by decide)).trans (hr4 .x5 (by decide))
  obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ := step_add_nat_ex (idx := idx + 5) (by omega) hpc5 hd5
    (hx5_5.trans hx5_3) hx6_5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx5_7, hr7⟩ := step_addi_nat_ex (idx := idx + 6) (rd := .x5) (rs1 := .x5) (off := 32 * DBKZ_K + 128)
    (by omega) hpc6 hd6 hx5_6 (by decide) himm1120 (by have h := hConst_lt; linarith)
  obtain ⟨s8, r8, hpc8, hm8, hx6_8, hr8⟩ := step_addi_nat_ex (idx := idx + 7) (rd := .x6) (rs1 := .x5) (off := 0)
    (by omega) hpc7 hd7 hx5_7 (by decide) (by decide) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx6_9, hr9⟩ := step_addi_nat_ex (idx := idx + 8) (rd := .x6) (rs1 := .x6) (off := 0)
    (by omega) hpc8 hd8 hx6_8 (by decide) (by decide) (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx6_10, hr10⟩ := step_addi_nat_ex (idx := idx + 9) (rd := .x6) (rs1 := .x6) (off := 0)
    (by omega) hpc9 hd9 hx6_9 (by decide) (by decide) (by decide)
  have hx5_10 : s10.getReg .x5 = s7.getReg .x5 :=
    (hr10 .x5 (by decide)).trans ((hr9 .x5 (by decide)).trans (hr8 .x5 (by decide)))
  have hx5_7' : s7.getReg .x5 = BitVec.ofNat 64
      (dlay.toFPLayout.muRowBase + (k + 0) * (8 * FP_L_W) + (0 + (2 * DBKZ_K + 3)) * (8 * FP_L_W) + (32 * DBKZ_K + 128)) := hx5_7
  have hdb_eq : dlay.toFPLayout.muRowBase + (k + 0) * (8 * FP_L_W) + (0 + (2 * DBKZ_K + 3)) * (8 * FP_L_W) + (32 * DBKZ_K + 128) = dlay.db := by
    rw [← dlay.db_ge_eb]
    have hsbEnd : dlay.toFPLayout.sbEnd = dlay.toFPLayout.muRowBase + k * (8 * FP_L_W) := by
      simp only [FPLayout.sbEnd, FPLayout.muBase]
    have hK : FP_MAX_Q = DBKZ_K := dlay.hK_eq
    simp only [EnumLayout.eb, hsbEnd, fpEnumWords, hK]
    unfold DBKZ_K
    ring
  rw [hdb_eq] at hx5_7'
  refine ⟨s10, ?_, hpc10,
    hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))),
    hx5_10.trans hx5_7', fun r h5 h6 => ?_⟩
  · exact ((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
      (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
      (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo
      (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).mono (by omega) (by omega)
  · exact (hr10 r h6).trans ((hr9 r h6).trans ((hr8 r h6).trans ((hr7 r h5).trans
      ((hr6 r h5).trans ((hr5 r h6).trans ((hr4 r h6).trans ((hr3 r h5).trans
        ((hr2 r h6).trans (hr1 r h6)))))))))

/-- Step the 7-instruction `mu_tri_addr(rd, ri, rj, tmp, base_reg)` macro (9 cycles). -/
theorem step_mu_tri_addr_ex {regions : MemoryRegions} {s : State} {idx i j base : Nat}
    {rd ri rj tmp base_reg : Reg} {immLmu : BitVec 12}
    (hidx : idx + 7 < 2 ^ 40)
    (hi1 : 0 < i) (hi_lt : i < 2 ^ 20)
    (hLmu_lt : 8 * FP_L_MU < 2048) (himm : immLmu = BitVec.ofNat 12 (8 * FP_L_MU))
    (hrd : rd ≠ .x0) (htmp : tmp ≠ .x0)
    (hneq1 : tmp ≠ ri) (hneq2 : tmp ≠ rj) (hneq3 : tmp ≠ rd)
    (hneq4 : rd ≠ base_reg) (hneq5 : tmp ≠ base_reg)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hri : s.getReg ri = BitVec.ofNat 64 i)
    (hrj : s.getReg rj = BitVec.ofNat 64 j)
    (hbase : s.getReg base_reg = BitVec.ofNat 64 base)
    (hd0 : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI tmp ri (4095 : BitVec 12))))
    (hd1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.MUL tmp ri tmp)))
    (hd2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.SRLI tmp tmp (1 : BitVec 6))))
    (hd3 : (image.code[idx + 3]?).bind decodeInstruction = some (.base (.ADD tmp tmp rj)))
    (hd4 : (image.code[idx + 4]?).bind decodeInstruction = some (.base (.ADDI rd .x0 immLmu)))
    (hd5 : (image.code[idx + 5]?).bind decodeInstruction = some (.base (.MUL tmp tmp rd)))
    (hd6 : (image.code[idx + 6]?).bind decodeInstruction = some (.base (.ADD rd base_reg tmp))) :
    ∃ s' : State, GuardedRunsLe regions s s' 9 9 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 7)) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (base + (i * (i - 1) / 2 + j) * (8 * FP_L_MU)) ∧
      (∀ r, r ≠ rd → r ≠ tmp → s'.getReg r = s.getReg r) := by
  obtain ⟨s1, r1, hpc1, hm1, htmp1, hr1⟩ := step_addi_neg1_ex (idx := idx) (by omega) hpc hd0
    hri hi1 (by omega) htmp
  obtain ⟨s2, r2, hpc2, hm2, htmp2, hr2⟩ := step_mul_nat_ex (idx := idx + 1) (by omega) hpc1 hd1
    ((hr1 ri hneq1.symm).trans hri) htmp1 htmp
  obtain ⟨s3, r3, hpc3, hm3, htmp3, hr3⟩ := step_srli1_nat_ex (idx := idx + 2) (by omega) hpc2 hd2
    htmp2 (by
      have h1 : i * (i - 1) ≤ i * i := Nat.mul_le_mul_left i (Nat.sub_le i 1)
      have h2 : i * i < 2 ^ 20 * 2 ^ 20 := Nat.mul_lt_mul'' hi_lt hi_lt
      omega) htmp
  obtain ⟨s4, r4, hpc4, hm4, htmp4, hr4⟩ := step_add_nat_ex (idx := idx + 3) (by omega) hpc3 hd3
    htmp3 ((hr3 rj hneq2.symm).trans ((hr2 rj hneq2.symm).trans ((hr1 rj hneq2.symm).trans hrj))) htmp
  obtain ⟨s5, r5, hpc5, hm5, hrd5, hr5⟩ := step_li_nat_ex (idx := idx + 4) (by omega) hpc4 hd4
    hrd himm hLmu_lt
  obtain ⟨s6, r6, hpc6, hm6, htmp6, hr6⟩ := step_mul_nat_ex (idx := idx + 5) (by omega) hpc5 hd5
    ((hr5 tmp hneq3).trans htmp4) hrd5 htmp
  obtain ⟨s7, r7, hpc7, hm7, hrd7, hr7⟩ := step_add_nat_ex (idx := idx + 6) (by omega) hpc6 hd6
    ((hr6 base_reg hneq5.symm).trans ((hr5 base_reg hneq4.symm).trans
      ((hr4 base_reg hneq5.symm).trans ((hr3 base_reg hneq5.symm).trans
        ((hr2 base_reg hneq5.symm).trans ((hr1 base_reg hneq5.symm).trans hbase)))))) htmp6 hrd
  refine ⟨s7, ?_, hpc7,
    hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))),
    hrd7, fun r h1 h2 => ?_⟩
  · exact (((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
      (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
      (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)).mono (by omega) (by omega)
  · exact (hr7 r h1).trans ((hr6 r h2).trans ((hr5 r h1).trans
      ((hr4 r h2).trans ((hr3 r h2).trans ((hr2 r h2).trans (hr1 r h2))))))

end HermiteSVP.Gen

end _mod_Submission_FPDBKZLayout
