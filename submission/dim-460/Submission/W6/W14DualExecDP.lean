import Submission.W6.W14DualExecDP_B
import Submission.W6.W14DPTopCerts

/-!
# Wave-14 `DP-Pr` Top Solver — Master Certification (`W14DualExecDP`)

Certifies the complete Wave-14 Option-2 (`b_2 = 130`, `m = s - 130 ≤ 47`, `tInner = 25`,
`EPS_TOP_172 = 73650`) `DP-Pr` top block solver `w14SolveBlockTopDPCode` (`225` instrs at
`w14EntryBase cfg1 + w14OffTopDP`):

1. **Section 0**: Certified drop bound `w14_dp_drop_42_130_le_20_9_8` (`hkzDropQ24 47 + LN_BDRY34_NAT +
   hkzDropQ24 130 ≤ DROP_20_9_8_Q24`), 2-tier Hermite shrink slack bound `w14_top_shrink_factor_le_exp`
   (`enumTopFactor 172 * ((1 + 2^-47)/(1 - 2^-47))^172 * (4097/4096)^2 ≤ exp(EPS_TOP_172 / D24)`),
   and recursive monotone cycle budget `w14DP_body` / `w14C_TOP`.
2. **Section 1 (`w14_dp_after_prep_top_at`)**: Certifies `6454..6546 → retPC` when
   `w14SolveBlockTopDPCode` jumps to `LBL_w6_sb_after_prep_top = 6454` with `isTop = true`,
   `frame[3] = 0`, `s_eff = s_len`, reusing `w6_sb_ret_at`, `w6_sb_shrink_loop_top172_at`, and
   `w6_sb_chk_triv_and_insert_gen_at` + `w14_dp_top_dw5_bound`.
3. **Section 2 (`w14_dp_from20_at`)**: Strong induction on `131 ≤ s_len ≤ 172` certifying
   `base + 20 .. base + 223 → retPC`:
   - `20..29`: `w6_local_lll_span_at` on `[pos, pos + s_len)`
   - `30..90`: `w14_dp_stageA_at` (`25` primal `130`-dim tours via `w6_child_l3`)
   - `91..182`: `w14_dp_loop_at` (`D+P` loop via `w6_child_l3` + `w6_child_l0` on `w14Cfg2 cfg1`)
   - `183..195`: `w6_fp128_prep_at` (`isTop = true`)
   - `196..223`: 4-way `s_eff` dispatch (`s_eff = 1` fast exit, `s_eff = s_len` → `6454`,
     `2 ≤ s_eff ≤ 130` tail-call `w6_child_l3`, `131 ≤ s_eff < s_len` shrink & recurse).
4. **Section 3 (`w14_solve_block_top_dp_spec`)**: Entry point at `base + 0` (`sp = 0 → sp = 0`,
   `2 ≤ s_len ≤ 172`), outputting the exact `EPS_TOP_172 = 73650` Hermite log inequality
   required by `W14OuterSched` / `W14HermiteDim1024`, in `≤ w14C_TOP s_len + 10` cycles!

Strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`.
-/

set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

namespace HermiteSVP.W14.DualExecDP

open scoped BigOperators RealInnerProductSpace
open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll CellLayout64 CellHeap64 CellControl64 CellStaging64
open ControlLoop64 (Cps)
open CellPlan64 CellInitializerSafety64 CellReduction64 LLLBounds
open HermiteSVP.Bkz HermiteSVP.Bkz.Transport HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase
open HermiteSVP.W6.CertsBase HermiteSVP.W8.Poly180
open HermiteSVP.W6.Layout HermiteSVP.W6.Transport HermiteSVP.W6.Program
open HermiteSVP.W6.ExecBase HermiteSVP.W6.CellSafety HermiteSVP.W6.ExecCell
open HermiteSVP.W6.ExecLocal HermiteSVP.W6.ExecLocalSpan HermiteSVP.W6.ExecPrep
open HermiteSVP.W6.ExecEnum HermiteSVP.W6.BlockMath HermiteSVP.W14.L2Helpers HermiteSVP.W6.PolyTop34
open HermiteSVP.W6.CoroutineA HermiteSVP.W6.CoroutineB HermiteSVP.W6.Coroutine
open HermiteSVP.W14.DualPrimal HermiteSVP.W14.DPTopCerts
open Compressor.Common Compressor.Primal Compressor.Dual
open HermiteSVP.W14.DualLayout HermiteSVP.W14.DualProgram
open HermiteSVP.W14.DualExecLeaves HermiteSVP.W14.DualExecRows HermiteSVP.W14.DualExecNested
open HermiteSVP.W14.DualExecMath HermiteSVP.W14.DualExecSvpA HermiteSVP.W14.DualExecSvpB
open HermiteSVP.W14.DualExecHkz HermiteSVP.W14.DualExecDPA HermiteSVP.W14.DualExecDPB

/-! ## Section 0: Drop Bound, TOP Shrink Slack, & Monotone Cycle Budget (`w14C_TOP`) -/


/-!
Drop-in replacement for `w14_dp_drop_47_130_le_20` in `W14DualExecDP.lean` Section 0
(lines 62-66, inside `namespace HermiteSVP.W14.DualExecDP`).

Provides:
- `DROP_20_9_8_Q24 : Nat := 234550000`
- `exp_drop20_9_8_le : Real.exp ((DROP_20_9_8_Q24 : ℝ) / (D24 : ℝ)) ≤ (9 : ℝ) * (2 : ℝ) ^ (17 : Int)`
- `w14_dp_drop_42_130_le_20_9_8 : hkzDropQ24 42 + LN_BDRY34_NAT + hkzDropQ24 130 ≤ DROP_20_9_8_Q24`
- `w14_dp_drop_le_9_8_2p20` (local clone of `w14_dp_drop_le_2p20_21` targeting `(9 : ℝ) * (2 : ℝ) ^ (17 : Int)`)
-/

/-- Certified `exp(234550000 / D24) ≤ (9/8) * 2^20 = 9 * 2^17` (`1,179,648`) via pure-`Nat` `expMulCheckNat`! -/
def DROP_20_9_8_Q24 : Nat := 234550000

private theorem check_drop20_9_8_exp :
    expMulCheckNat 1 DROP_20_9_8_Q24 D24 (9 * 2 ^ 17) 1 = true := by decide

theorem exp_drop20_9_8_le :
    Real.exp ((DROP_20_9_8_Q24 : ℝ) / (D24 : ℝ)) ≤ (9 : ℝ) * (2 : ℝ) ^ (17 : Int) := by
  have h := (expMulCheckNat_sound check_drop20_9_8_exp).2.2
  have h1 : Real.exp ((DROP_20_9_8_Q24 : ℝ) / (D24 : ℝ)) ≤ 1179648 := by simpa using h
  exact h1.trans (by norm_num)

/-- Certified Wave-14 Option-2 (`b_2 = 130, m ≤ 47`) drop bound:
`hkzDropQ24 42 + LN_BDRY34_NAT + hkzDropQ24 130 = 233,603,309 ≤ 234,550,000 = DROP_20_9_8_Q24`! -/
theorem w14_dp_drop_42_130_le_20_9_8 :
    hkzDropQ24 42 + LN_BDRY34_NAT + hkzDropQ24 130 ≤ DROP_20_9_8_Q24 := by decide

/-- **Wave-14 Option-2 `D+P` Block Drop Bound (`≤ (9/8) * 2^20 = 9 * 2^17`):**
Combines Dual-HKZ Half-1 (`dual_hkz_half_drop_le` on `[0, m)`) + `3/4` seam (`LN_BDRY34_Q24`) +
Primal-HKZ Half-2 (`hkz_half_drop_le` on `[m, s)`), parametric in `(s, m)`! -/
theorem w14_dp_drop_le_9_8_2p20 {s m : Nat} {b_sq : Nat → ℝ}
    (hb : ∀ j < s, 0 < b_sq j) (hm1 : 1 ≤ m) (hms : m < s)
    (hm132 : m ≤ 132) (hsm132 : s - m ≤ 132)
    (hcap : hkzDropQ24 m + LN_BDRY34_NAT + hkzDropQ24 (s - m) ≤ DROP_20_9_8_Q24)
    (hce_dual_lo : ∀ j, 2 ≤ j → j ≤ m → ∀ k, 2 ≤ k → k ≤ j →
      (∑ u ∈ Finset.Ico (j - k) (j - 1), Real.log (b_sq u)) -
        ((k - 1 : Nat) : ℝ) * Real.log (b_sq (j - 1)) ≤
          ((k : Int) * ((lnGbCENat180 k : Int) + 4096) : ℝ) / (D24 : ℝ))
    (hce_hi : ∀ i, m ≤ i → i < s - 1 → ∀ k, 2 ≤ k → i + k ≤ s →
      ((k - 1 : Nat) : ℝ) * Real.log (b_sq i) - ∑ u ∈ Finset.Ico (i + 1) (i + k), Real.log (b_sq u) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ))
    (hbdry : Real.log (b_sq (m - 1)) - Real.log (b_sq m) ≤ (LN_BDRY34_Q24 : ℝ) / (D24 : ℝ)) :
    ∀ a b, a ≤ b → b < s → b_sq a ≤ (9 : ℝ) * (2 : ℝ) ^ (17 : Int) * b_sq b := by
  have hd_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; positivity
  have h1 := dual_hkz_half_drop_le (a0 := 0) (b0 := m) (epsDualQ24 := 4096) (dropTbl := hkzDropQ24)
    (z := fun j => Real.log (b_sq j))
    (fun d hd2 hdm => by
      have hst := hkzDropQ24_step_ineq hd2 (by omega)
      have heq : lnGbCENat180 d = lnGbCENat160 d := lnGbCENat180_eq_160 (by omega)
      have hR : ((d * (lnGbCENat160 d + EPS_FP_NAT) + ∑ r ∈ Finset.Ico 2 d, hkzDropQ24 r : Nat) : ℝ) ≤
          (((d - 1) * hkzDropQ24 d : Nat) : ℝ) := by exact_mod_cast hst
      rw [heq]; unfold EPS_FP_NAT at hR; push_cast at hR ⊢; linarith)
    (fun j hj1 hj2 k hk2 hkj => hce_dual_lo j (by omega) hj2 k hk2 (by omega))
  have h2 := hkz_half_drop_le (a0 := m) (b0 := s) (z := fun j => Real.log (b_sq j)) (by omega) hce_hi
  have hlog : ∀ a b, a ≤ b → b < s →
      Real.log (b_sq a) - Real.log (b_sq b) ≤ (DROP_20_9_8_Q24 : ℝ) / (D24 : ℝ) := fun a b hab hbs => by
    by_cases hbm : b < m
    · have hd := h1 a b (Nat.zero_le _) hab hbm
      have hm_le : hkzDropQ24 (b - a + 1) ≤ DROP_20_9_8_Q24 :=
        (hkzDropQ24_mono (by omega) hm132).trans (by omega)
      exact hd.trans (div_le_div_of_nonneg_right (by exact_mod_cast hm_le) hd_pos.le)
    · by_cases ham : m ≤ a
      · have hd := h2 a b ham hab hbs
        have hm_le : hkzDropQ24 (b - a + 1) ≤ DROP_20_9_8_Q24 :=
          (hkzDropQ24_mono (by omega) hsm132).trans (by omega)
        exact hd.trans (div_le_div_of_nonneg_right (by exact_mod_cast hm_le) hd_pos.le)
      · have ha1 := h1 a (m - 1) (Nat.zero_le _) (by omega) (by omega)
        have hb2 := h2 m b le_rfl (by omega) hbs
        have hm1_le : hkzDropQ24 (m - 1 - a + 1) ≤ hkzDropQ24 m := hkzDropQ24_mono (by omega) hm132
        have hm2_le : hkzDropQ24 (b - m + 1) ≤ hkzDropQ24 (s - m) := hkzDropQ24_mono (by omega) hsm132
        have hbdry' : Real.log (b_sq (m - 1)) - Real.log (b_sq m) ≤ (LN_BDRY34_NAT : ℝ) / (D24 : ℝ) := by
          simpa [LN_BDRY34_Q24, LN_BDRY34_NAT] using hbdry
        have htot : ((hkzDropQ24 (m - 1 - a + 1) : ℝ) + (LN_BDRY34_NAT : ℝ) + (hkzDropQ24 (b - m + 1) : ℝ)) / (D24 : ℝ) ≤
            (DROP_20_9_8_Q24 : ℝ) / (D24 : ℝ) := by
          apply div_le_div_of_nonneg_right _ hd_pos.le
          have hnat : hkzDropQ24 (m - 1 - a + 1) + LN_BDRY34_NAT + hkzDropQ24 (b - m + 1) ≤
              DROP_20_9_8_Q24 := by omega
          exact_mod_cast hnat
        have hadd := add_le_add (add_le_add ha1 hbdry') hb2
        rw [← add_div, ← add_div] at hadd
        linarith
  intro a b hab hbs
  have ha := hb a (by omega); have hbb := hb b hbs
  have h3 := Real.exp_le_exp.mpr (hlog a b hab hbs)
  rw [Real.exp_sub, Real.exp_log ha, Real.exp_log hbb] at h3
  exact (div_le_iff₀ hbb).mp (h3.trans exp_drop20_9_8_le)

private theorem w14_exp_log_div_eq_rpow {X : ℝ} (hX : 0 < X) (s : ℝ) :
    Real.exp (Real.log X / s) = X ^ (1 / s) := by
  rw [Real.rpow_def_of_pos hX, mul_one_div]

/-- Elementary TOP shrink slack bound for `s ≤ 172`:
`enumTopFactor 172 * ((1 + 2^-47)/(1 - 2^-47))^172 * (4097/4096)^2 ≤ exp(EPS_TOP_172 / D24)`! -/
theorem w14_top_shrink_factor_le_exp :
    enumTopFactor 172 * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ (172 : Nat) *
      ((4097 : ℝ) / 4096) ^ 2 ≤ Real.exp ((EPS_TOP_172 : ℝ) / (D24 : ℝ)) := by
  have hpoly : ∀ x : ℝ, 0 ≤ x → 1 + x + x ^ 2 / 2 ≤ Real.exp x := fun x hx => by
    have h := Real.sum_le_exp_of_nonneg hx 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, div_one, zero_add, Nat.cast_ofNat] at h
    linarith
  have hrat_le : (1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int)) ≤ 1 + (2 : ℝ) ^ (-45 : Int) := by
    norm_num
  -- `(1 + 2^-45)^172 ≤ 1 + 2^-37` via `(1 + x)^n ≤ exp(n x)`!
  have hpow_le : ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ (172 : Nat) ≤
      1 + (2 : ℝ) ^ (-37 : Int) := by
    have h1 : ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ (172 : Nat) ≤
        (1 + (2 : ℝ) ^ (-45 : Int)) ^ (172 : Nat) :=
      pow_le_pow_left₀ (by norm_num) hrat_le 172
    have h2 : (1 + (2 : ℝ) ^ (-45 : Int)) ^ (172 : Nat) ≤ Real.exp ((172 : ℝ) * (2 : ℝ) ^ (-45 : Int)) := by
      have hle := Real.add_one_le_exp ((2 : ℝ) ^ (-45 : Int))
      have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-45 : Int)) (by linarith only [hle] : 1 + (2 : ℝ) ^ (-45 : Int) ≤ Real.exp ((2 : ℝ) ^ (-45 : Int))) 172
      rw [← Real.exp_nat_mul] at hp
      simpa only [Nat.cast_ofNat] using hp
    have h3 : Real.exp ((172 : ℝ) * (2 : ℝ) ^ (-45 : Int)) ≤ 1 + (2 : ℝ) ^ (-37 : Int) := by
      have hx_le : (172 : ℝ) * (2 : ℝ) ^ (-45 : Int) ≤ ((3 : ℝ) / 4 * (2 : ℝ) ^ (-37 : Int)) := by norm_num
      have h4 := Real.exp_le_exp.mpr hx_le
      have h5 : Real.exp (((3 : ℝ) / 4 * (2 : ℝ) ^ (-37 : Int))) ≤ (1 - ((3 : ℝ) / 4 * (2 : ℝ) ^ (-37 : Int)))⁻¹ := by
        have hinv := Real.add_one_le_exp (-((3 : ℝ) / 4 * (2 : ℝ) ^ (-37 : Int)))
        have hpos : (0 : ℝ) < 1 - ((3 : ℝ) / 4 * (2 : ℝ) ^ (-37 : Int)) := by norm_num
        rw [Real.exp_neg] at hinv
        have hmul := mul_le_mul_of_nonneg_left hinv (Real.exp_pos (((3 : ℝ) / 4 * (2 : ℝ) ^ (-37 : Int)))).le
        rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hmul
        exact (le_inv_comm₀ (Real.exp_pos _) hpos).mpr (by linarith only [hinv])
      exact h4.trans (h5.trans (by norm_num))
    exact h1.trans (h2.trans h3)
  have hfac : enumTopFactor 172 * (1 + (2 : ℝ) ^ (-37 : Int)) * ((4097 : ℝ) / 4096) ^ 2 ≤
      1 + (EPS_TOP_172 : ℝ) / (D24 : ℝ) + ((EPS_TOP_172 : ℝ) / (D24 : ℝ)) ^ 2 / 2 := by
    unfold enumTopFactor EPS_TOP_172 D24
    rw [if_pos le_rfl]
    norm_num
  have hmul : enumTopFactor 172 * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ (172 : Nat) *
      ((4097 : ℝ) / 4096) ^ 2 ≤
      enumTopFactor 172 * (1 + (2 : ℝ) ^ (-37 : Int)) * ((4097 : ℝ) / 4096) ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hpow_le (enumTopFactor_pos 172).le
  exact hmul.trans (hfac.trans (hpoly _ (by unfold EPS_TOP_172 D24; positivity)))

/-- Exact pre-computed `w6C_Inner 130` (avoids redundant kernel WHNF reduction in `W6TargetDim1024`). -/
def W14_C_INNER_130 : Nat :=
  5822340980414515065233075040891911620637642368412722705194477482675

/-- Exact pre-computed Stage A tail sum `∑_{j=0}^{128} (w6C_Inner (130 - j) + localLLLBudget + 100)`. -/
def W14_STAGEA_TAIL_130 : Nat :=
  33620512031914815328093551041088561486626581919096088904086322379223

private theorem w6C_Inner_130_eq : w6C_Inner 130 = W14_C_INNER_130 := by decide +kernel

private theorem w14StageA_tail_130_eq :
    ((List.range 129).map fun j => w6C_Inner (130 - j) + localLLLBudget + 100).sum = W14_STAGEA_TAIL_130 := by
  decide +kernel

private theorem stageA_tour_eq {s_len : Nat} (hs : 131 ≤ s_len) :
    ((List.range (s_len - 1)).map fun i => w6C_Inner (min 130 (s_len - i)) + localLLLBudget + 100).sum =
      (s_len - 130) * (W14_C_INNER_130 + localLLLBudget + 100) + W14_STAGEA_TAIL_130 := by
  have hsplit : s_len - 1 = (s_len - 130) + 129 := by omega
  rw [hsplit, List.range_add, List.map_append, List.sum_append]
  have h1 : ((List.range (s_len - 130)).map fun i => w6C_Inner (min 130 (s_len - i)) + localLLLBudget + 100).sum =
      (s_len - 130) * (W14_C_INNER_130 + localLLLBudget + 100) := by
    have hmap : (List.range (s_len - 130)).map (fun i => w6C_Inner (min 130 (s_len - i)) + localLLLBudget + 100) =
        List.replicate (s_len - 130) (W14_C_INNER_130 + localLLLBudget + 100) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        rw [show min 130 (s_len - i) = 130 by simp only [List.length_map, List.length_range] at hi1; omega,
            w6C_Inner_130_eq]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have h2 : (((List.range 129).map ((s_len - 130) + ·)).map fun i =>
        w6C_Inner (min 130 (s_len - i)) + localLLLBudget + 100).sum = W14_STAGEA_TAIL_130 := by
    rw [← w14StageA_tail_130_eq, List.map_map]
    congr 1
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.getElem_map, Function.comp_apply, List.getElem_range]
      rw [show min 130 (s_len - (s_len - 130 + j)) = 130 - j by simp only [List.length_map, List.length_range] at hj1; omega]
  rw [h1, h2]

/-- Single-level `DP-Pr` body cycle budget for `131 ≤ s ≤ 172` (`b_2 = 130, tInner = 25, beta ≤ 172`). -/
def w14DP_body (s : Nat) : Nat :=
  let m := s - 130
  (localLLLBudget + 300) +
  (25 * (m * (W14_C_INNER_130 + localLLLBudget + 100) + W14_STAGEA_TAIL_130 + 50) + 25) +
  ((67 * (m * 130)) / 64 + 1) * w14DPLoopIterCy w6C_Inner (fun _ => w6C_L0) 130 172 +
  W6_C_PREP + 1000000

/-- Recursive Wave-14 Option-2 `DP-Pr` top-solver cycle budget for `s ≤ 172`. -/
def w14C_TOP : Nat → Nat
  | 0 => w6C_Inner 0
  | s + 1 =>
    if s + 1 ≤ 130 then w6C_Inner (s + 1)
    else w14DP_body (s + 1) + max (w14DPTopEnumCap (s + 1) + W6_C_EUCLID + 1000000) (w14C_TOP s)

theorem w14C_TOP_le130 {s : Nat} (hs : s ≤ 130) : w14C_TOP s = w6C_Inner s := by
  cases s with
  | zero => rfl
  | succ s' => unfold w14C_TOP; rw [if_pos hs]

theorem w14C_TOP_gt130 {s : Nat} (hs : 131 ≤ s) :
    w14C_TOP s = w14DP_body s + max (w14DPTopEnumCap s + W6_C_EUCLID + 1000000) (w14C_TOP (s - 1)) := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have h : ¬ (s' + 1 ≤ 130) := by omega
  rw [w14C_TOP.eq_2 s', if_neg h]; rfl

theorem w14C_TOP_mono {s1 s2 : Nat} (h : s1 ≤ s2) : w14C_TOP s1 ≤ w14C_TOP s2 := by
  induction s2 with
  | zero =>
    have : s1 = 0 := by omega
    subst this; exact le_rfl
  | succ k ih =>
    by_cases heq : s1 = k + 1
    · subst heq; exact le_rfl
    · have h1 := ih (by omega)
      by_cases hk : k + 1 ≤ 130
      · rw [w14C_TOP_le130 hk, w14C_TOP_le130 (by omega : s1 ≤ 130)]
        exact w6C_Inner_mono h hk
      · rw [w14C_TOP_gt130 (s := k + 1) (by omega)]
        have h2 : w14C_TOP k ≤ max (w14DPTopEnumCap (k + 1) + W6_C_EUCLID + 1000000) (w14C_TOP k) :=
          le_max_right _ _
        simp only [Nat.add_sub_cancel]
        omega

theorem w14C_TOP_ge16 {s : Nat} : 16 ≤ w14C_TOP s := by
  have h0 : 16 ≤ w14C_TOP 0 := by
    rw [w14C_TOP_le130 (by decide)]
    unfold w6C_Inner w6C_InnerL2 w6C_L0 W6_C_OVERHEAD
    simp
  exact h0.trans (w14C_TOP_mono (Nat.zero_le s))

private theorem w14DualHkzBudget_mono_beta {cBound2 : Nat → Nat} {b1 b2 : Nat} (h : b1 ≤ b2) :
    w14DualHkzBudget cBound2 b1 ≤ w14DualHkzBudget cBound2 b2 := by
  unfold w14DualHkzBudget w14DualSvpBudget
  have h1 : 12 * b1 ≤ 12 * b2 := by omega
  omega

private theorem w14DPLoopIterCy_mono_beta {cBound cBound2 : Nat → Nat} {b2 beta1 beta2 : Nat}
    (h : beta1 ≤ beta2) :
    w14DPLoopIterCy cBound cBound2 b2 beta1 ≤ w14DPLoopIterCy cBound cBound2 b2 beta2 := by
  unfold w14DPLoopIterCy
  have h1 := w14DualHkzBudget_mono_beta (cBound2 := cBound2) h
  omega


/-! ## Section 1: Post-Prep TOP Execution (`6454..6546 → retPC`) -/

private theorem dp_b0_ptr_x4_eq :
    (blkSolveBlock_p4.drop 166).take 3 =
      [.LUI .x4 (BitVec.ofNat 20 3), .ADDI .x4 .x4 (BitVec.ofNat 12 2736), .ADD .x4 .x28 .x4] := by decide

private theorem dp_b0_exp_x5_eq :
    (blkSolveBlock_p4.drop 171).take 2 =
      [.ANDI .x5 .x5 (BitVec.ofNat 12 255), .ADDI .x5 .x5 (BitVec.ofNat 12 3968)] := by decide

private theorem dp_frame_x5_eq :
    (blkSolveBlock_p4.drop 175).take 5 =
      [.ADDI .x3 .x3 (BitVec.ofNat 12 4095), .SLLI .x4 .x3 (BitVec.ofNat 6 7),
       .ADDI .x5 .x0 (BitVec.ofNat 12 512), .ADD .x5 .x28 .x5, .ADD .x5 .x5 .x4] := by decide

private theorem dp_b_base_eq (heap : Nat) :
    BitVec.ofNat 64 (heap + W6_BASE_OFF) +
      (((BitVec.ofNat 20 3).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 2736)) =
    w6BAddr heap 0 := by
  have h1 : (((BitVec.ofNat 20 3).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 2736)) =
      BitVec.ofNat 64 W6_B_OFF := by decide
  rw [h1, ← BitVec.ofNat_add]; unfold w6BAddr w6Addr; congr 1

private theorem dp_frame_base_eq (heap sp1 : Nat) (hsp : sp1 < 6) :
    BitVec.ofNat 64 (heap + W6_BASE_OFF) + signExtend12 (BitVec.ofNat 12 512) +
      (BitVec.ofNat 64 sp1 <<< 7) = w6StackAddr heap sp1 0 := by
  have h512 : signExtend12 (BitVec.ofNat 12 512) = BitVec.ofNat 64 512 := by decide
  have hsh : (BitVec.ofNat 64 sp1 <<< 7) = BitVec.ofNat 64 (sp1 * 128) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [h512, hsh, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  unfold w6StackAddr w6Addr; congr 1
  rw [show W6_FRAME_WORDS = 16 from rfl, show W6_STACK_OFF = 512 from rfl]; omega

private theorem dp_ofNat_sub1 {x : Nat} (h1 : 1 ≤ x) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x + signExtend12 (BitVec.ofNat 12 4095) = BitVec.ofNat 64 (x - 1) := by
  have hm1 : signExtend12 (BitVec.ofNat 12 4095) = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
  rw [hm1, ← BitVec.ofNat_add]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hmod : (x + (2 ^ 64 - 1)) = (x - 1) + 2 ^ 64 := by omega
  rw [hmod, Nat.add_mod_right]

private theorem w14DP1_val_lt1 (X : ℝ) (e : Int) (hX : X < (2 : ℝ) ^ (64 : Int)) (hX0 : 0 ≤ X) (he : e < 0) :
    X * (2 : ℝ) ^ (e - 63) < 1 := by
  have hexp : (2 : ℝ) ^ (e - 63) ≤ (2 : ℝ) ^ (-64 : Int) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hB : (0 : ℝ) < (2 : ℝ) ^ (-64 : Int) := by positivity
  have h1 : (2 : ℝ) ^ (64 : Int) * (2 : ℝ) ^ (-64 : Int) = 1 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  calc X * (2 : ℝ) ^ (e - 63) ≤ X * (2 : ℝ) ^ (-64 : Int) := mul_le_mul_of_nonneg_left hexp hX0
    _ < (2 : ℝ) ^ (64 : Int) * (2 : ℝ) ^ (-64 : Int) := mul_lt_mul_of_pos_right hX hB
    _ = 1 := h1

private theorem w14DP1_unpackB56Val_lt1 (w : Word) (hne : w ≠ 0#64) (hneg : unpackB56Exp w < 0) :
    unpackB56Val w < 1 := by
  unfold unpackB56Val; rw [if_neg hne]
  have hlt : ((w >>> 8) <<< 8).toNat < 2 ^ 64 := ((w >>> 8) <<< 8).isLt
  have hX0 : (0 : ℝ) ≤ (((w >>> 8) <<< 8).toNat : ℝ) := Nat.cast_nonneg _
  have hlt64 : (((w >>> 8) <<< 8).toNat : ℝ) < (2 : ℝ) ^ (64 : Int) := by
    have hR : (((w >>> 8) <<< 8).toNat : ℝ) < ((2 ^ 64 : Nat) : ℝ) := by exact_mod_cast hlt
    simpa only [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast] using hR
  generalize unpackB56Exp w = e at hneg ⊢
  generalize (((w >>> 8) <<< 8).toNat : ℝ) = X at hX0 hlt64 ⊢
  exact w14DP1_val_lt1 X e hlt64 hX0 hneg

private theorem dp_top_fast_exit_ineq {s_eff : Nat} {b0 R0 : ℝ} {b0w : Word}
    (hR0 : 0 < R0) (hne : b0w ≠ 0#64) (hneg : unpackB56Exp b0w < 0)
    (hlo : (1 - (2 : ℝ) ^ (-54 : Int)) * (b0 / R0) ≤ unpackB56Val b0w) :
    b0 ≤ enumTopFactor s_eff * R0 := by
  have hval_lt1 : unpackB56Val b0w < 1 := w14DP1_unpackB56Val_lt1 b0w hne hneg
  have hbr : b0 / R0 ≤ enumTopFactor s_eff := by
    have h1m : (0 : ℝ) < 1 - (2 : ℝ) ^ (-54 : Int) := by norm_num
    have hdiv : b0 / R0 ≤ 1 / (1 - (2 : ℝ) ^ (-54 : Int)) :=
      (le_div_iff₀ h1m).mpr (by rw [mul_comm]; linarith only [hlo, hval_lt1])
    exact hdiv.trans (by unfold enumTopFactor; split_ifs <;> norm_num)
  exact (div_le_iff₀ hR0).mp hbr

private theorem dp_enum_card_of_dw5_top {s_eff : Nat} {caps : DW5Caps}
    {b_sq : Nat → ℝ} {R0 avg : ℝ} {μ : Nat → Nat → ℝ}
    (hb : ∀ u < s_eff, 0 < b_sq u) (hR0 : 0 < R0)
    (hdw : DW5LogBoundsCap s_eff 1 (fun u => Real.log (b_sq u) - avg)
      (Real.log ((1 + enumEllipSlack s_eff) * R0) - avg) caps) :
    ∀ j ≤ s_eff, ∀ T : Finset (Fin (s_eff - j) → ℤ),
      (∀ y ∈ T, EnumEllipsoid s_eff b_sq R0 μ j y) →
      T.card ≤ caps.toFn j := by
  obtain ⟨⟨c0, b0, hc0, hl0, he0⟩, ⟨c16, b16, hc16, hl16, he16⟩, ⟨c24, b24, hc24, hl24, he24⟩,
          ⟨c32, b32, hc32, hl32, he32⟩, ⟨c44, b44, hc44, hl44, he44⟩⟩ := hdw
  intro j hj T hT
  unfold DW5Caps.toFn mkDW5Cap
  split_ifs with h16 h24 h32 h44
  · exact enum_finset_card_le_of_suffix_log_bound hb hR0 (Nat.cast_pos.mpr (by omega)) hl0 he0 j (Nat.zero_le _) hj T hT
  · exact enum_finset_card_le_of_suffix_log_bound hb hR0 (Nat.cast_pos.mpr (by omega)) hl16 he16 j (by omega) hj T hT
  · exact enum_finset_card_le_of_suffix_log_bound hb hR0 (Nat.cast_pos.mpr (by omega)) hl24 he24 j (by omega) hj T hT
  · exact enum_finset_card_le_of_suffix_log_bound hb hR0 (Nat.cast_pos.mpr (by omega)) hl32 he32 j (by omega) hj T hT
  · exact enum_finset_card_le_of_suffix_log_bound hb hR0 (Nat.cast_pos.mpr (by omega)) hl44 he44 j (by omega) hj T hT

/-- **Post-Prep TOP Execution (`6454..6546 → retPC`)**:
Called when `w14SolveBlockTopDPCode` jumps to `LBL_w6_sb_after_prep_top = 6454` with
`isTop = true`, `frame[3] = 0`, `s_eff = s_len` (`131 ≤ s_len ≤ 172`), after `w6_fp128_prep_at`
has populated `B[0..s_len-1]` and `M[i][j]`! -/
theorem w14_dp_after_prep_top_at {maxDim S a b p k n pos s_len sp : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hs131 : 131 ≤ s_len) (hs172 : s_len ≤ 172) (hstop : pos + s_len ≤ n)
    (hsp1 : 1 ≤ sp) (hsp6 : sp ≤ 6)
    (st0 : Core.State n n) (vals0 : Heap) (q0 : State) (retPC : Word)
    (R0 : ℝ) (hR0 : 0 < R0)
    (hpc : q0.pc = pcAt 6454)
    (hx28 : q0.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx29 : q0.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hslot2 : q0.getMem (slotAddress (w6Heap cfg1 p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN : q0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hctrlPos : q0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_CUR_POS) = BitVec.ofNat 64 pos)
    (hctrlSeff : q0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_S_EFF) = BitVec.ofNat 64 s_len)
    (hctrlTop : q0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_CUR_IS_TOP) = 1#64)
    (hsp_m : q0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hfr_bp0 : q0.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 3) = 0#64)
    (hfr_ret : q0.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 8) = retPC)
    (hret_even : retPC &&& ~~~1#64 = retPC)
    (hreal : Realizes q0 (w6Heap cfg1 p k a b) vals0)
    (hview : Controller64.NativeView (project vals0) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants vals0)
    (hred0 : PrefixSizeReduced st0.b (pos + s_len))
    (hdrop20 : ∀ a' b', a' ≤ b' → b' < s_len → caBSq st0 pos a' ≤ (9 : ℝ) * (2 : ℝ) ^ (17 : Int) * caBSq st0 pos b')
    (hR0_lo : (1 - (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s_len : Rat) : ℝ) *
      (((D st0 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ)) ≤ R0)
    (hlast_2R : caBSq st0 pos (s_len - 1) ≤ 2 * R0)
    (hB_spec : ∀ r < s_len,
      let w := q0.getMem (w6BAddr (w6Heap cfg1 p k a b) r)
      w ≠ 0#64 ∧ 2 ^ 63 ≤ ((w >>> 8) <<< 8).toNat ∧
      (1 - (2 : ℝ) ^ (-54 : Int)) * (caBSq st0 pos r / R0) ≤ unpackB56Val w ∧
      unpackB56Val w ≤ (1 + (2 : ℝ) ^ (-54 : Int)) * (caBSq st0 pos r / R0))
    (hM_spec : ∀ i' j', i' < j' → j' < s_len →
      let lo := q0.getMem (w6MuAddr (w6Heap cfg1 p k a b) i' j' 0)
      let hi := q0.getMem (w6MuAddr (w6Heap cfg1 p k a b) i' j' 1)
      |HermiteSVP.W6.AluFast.s128 hi lo| ≤ 2 ^ 125 + 4 ∧
      |((HermiteSVP.W6.AluFast.s128 hi lo : ℝ) / (2 : ℝ) ^ (126 : Int)) - caMu st0 pos j' i'| ≤ 5 * (2 : ℝ) ^ (-127 : Int))
    (N0 : Nat → Nat)
    (hN0 : ∀ j ≤ s_len, ∀ T : Finset (Fin (s_len - j) → ℤ),
      (∀ y ∈ T, EnumEllipsoid s_len (caBSq st0 pos) R0 (caMu st0 pos) j y) →
      T.card ≤ N0 j)
    (hN0_cy : w6EnumCyFn s_len N0 ≤ w14DPTopEnumCap s_len) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    ∃ t stp cy valsOut stOut,
      Cps (w6Image cfg1) (some regs1) q0 t stp cy ∧
      t.pc = retPC ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      t.getReg .x30 = q0.getReg .x30 ∧
      Realizes t heap1 valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      PrefixSizeReduced stOut.b (pos + s_len) ∧
      (∀ bound (hb1 : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan st0.b stOut.b pos (bound - pos)) ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stOut j = D st0 j) ∧
      ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) ≤
        enumTopFactor s_len * R0 ∧
      t.getMem (w6CtrlAddr heap1 CTRL_SP) = BitVec.ofNat 64 (sp - 1) ∧
      W14DPPreserved heap1 (sp - 1) q0 t ∧
      stp ≤ w14DPTopEnumCap s_len + W6_C_EUCLID + 3000 ∧
      cy ≤ w14DPTopEnumCap s_len + W6_C_EUCLID + 3000 := by
  intro heap1 regs1
  have hs := hw.hs1
  have hsp_lt := (hs.layout_facts hkp hp).2.2.2.1
  let b_sq : Nat → ℝ := caBSq st0 pos
  let μ : Nat → Nat → ℝ := caMu st0 pos
  have hD_pos_R : ∀ q (hqs : q ≤ s_len), (0 : ℝ) < ((D st0 ⟨pos + q, by omega⟩ : Int) : ℝ) := fun q hq => by
    exact_mod_cast (hbdry.determinant ⟨pos + q, by omega⟩).1
  have hb_pos : ∀ j < s_len, 0 < b_sq j := fun j hj => by
    dsimp only [b_sq, caBSq]; rw [dif_pos (by omega)]
    exact div_pos (hD_pos_R (j + 1) (by omega)) (hD_pos_R j (by omega))
  have hμ_le : ∀ i j, i < j → j < s_len → |μ j i| ≤ (1 : ℝ) / 2 := fun i j hij hjs => by
    dsimp only [μ, caMu]; rw [dif_pos (by omega), dif_pos (by omega)]
    have hr := hred0 (pos + j) (pos + i) (by omega) (by omega) (by omega)
    have h4 : (4 : ℝ) * ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ : Rat) : ℝ) ^ 2 ≤ 1 := by
      have h' : ((4 * Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ *
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ : Rat) : ℝ) ≤ 1 := by
        exact_mod_cast hr
      simpa only [Rat.cast_mul, Rat.cast_ofNat, sq, mul_assoc] using h'
    rw [abs_le]; constructor <;> nlinarith only [h4]
  -- `6454..6463`: load `CTRL_CUR_IS_TOP = 1`, check `B[0]` exponent!
  have cLdTop := w6_step_ld (regions := some regs1) (by decide) .x3 .x28 _
    (w6_code_solveBlock_p4_at cfg1 6454 164 rfl (by decide) _ rfl) q0 hpc
    (addr := w6CtrlAddr heap1 CTRL_CUR_IS_TOP) (val := 1#64)
    (by rw [hx28]; exact w6_ctrl_addr_eq heap1 CTRL_CUR_IS_TOP (by decide))
    (hs.w6_rw hkp hp (off := CTRL_CUR_IS_TOP * 8) (by decide) (by decide)) hctrlTop
  let q1 := (q0.setReg .x3 1#64).setPC (pcAt 6455)
  have cBeq := w6_step_beq_ne (regions := some regs1) (by decide) .x3 .x0 _
    (w6_code_solveBlock_p4_at cfg1 6455 165 rfl (by decide) _ rfl) q1 rfl
    (by simp only [q1, HermiteSVP.W6.ExecBase.getReg_setPC, getReg_setReg_ite, HermiteSVP.W6.ExecBase.getReg_x0, reduceCtorEq, ↓reduceIte]; decide)
  let aluB0 : List Instr := [.LUI .x4 (BitVec.ofNat 20 3), .ADDI .x4 .x4 (BitVec.ofNat 12 2736), .ADD .x4 .x28 .x4]
  have cB0p := HermiteSVP.W6.AluFast.w6_cps_alu_slice (whole := w6Image cfg1) (regions := some regs1) (idx := 6456)
    aluB0 (by decide) (w6_code_slice_solveBlock_p4 cfg1 166 3 (by decide) _ dp_b0_ptr_x4_eq) (by decide) (q1.setPC (pcAt 6456)) rfl
  obtain ⟨q2, hq2_def⟩ : ∃ q2 : State, q2 = (HermiteSVP.W6.AluFast.execAluList (q1.setPC (pcAt 6456)) aluB0).setPC (pcAt 6459) := ⟨_, rfl⟩
  change Cps _ _ _ ((HermiteSVP.W6.AluFast.execAluList (q1.setPC (pcAt 6456)) aluB0).setPC (pcAt 6459)) _ _ at cB0p; rw [← hq2_def] at cB0p
  have hq2_mem : q2.mem = q0.mem := by rw [hq2_def, HermiteSVP.W6.ExecBase.mem_setPC, HermiteSVP.W6.AluFast.mem_execAluList]; simp only [q1, HermiteSVP.W6.ExecBase.mem_setPC, mem_setReg_eq]
  have hq2_4 : q2.getReg .x4 = w6BAddr heap1 0 := by
    rw [hq2_def]; simp only [aluB0, HermiteSVP.W6.AluFast.execAluList, HermiteSVP.W6.ExecBase.getReg_setPC, HermiteSVP.W6.AluFast.getReg_execAlu1_ite,
      HermiteSVP.W6.AluFast.aluDestReg, HermiteSVP.W6.AluFast.aluVal, reduceCtorEq, ↓reduceIte]
    simp only [q1, HermiteSVP.W6.ExecBase.getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]
    exact dp_b_base_eq heap1
  have hq2_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → q2.getReg r = q0.getReg r := fun r hr => by
    rw [hq2_def, HermiteSVP.W6.ExecBase.getReg_setPC, HermiteSVP.W6.AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl|rfl|rfl <;> decide)]
    rcases hr with rfl|rfl|rfl <;> simp only [q1, HermiteSVP.W6.ExecBase.getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  let b0w := q0.getMem (w6BAddr heap1 0)
  have hb0_spec := hB_spec 0 (by omega)
  have hbok0 : W6_B_OFF + 0 * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (W6_B_OFF + 0 * 8) % 8 = 0 := by
    have := w6_extra_bytes_val; have : W6_B_OFF = 10928 := rfl; omega
  have cLdB0 := w6_step_ld (regions := some regs1) (by decide) .x5 .x4 _
    (w6_code_solveBlock_p4_at cfg1 6459 169 rfl (by decide) _ rfl) q2 (by rw [hq2_def, HermiteSVP.W6.ExecBase.pc_setPC]; rfl)
    (addr := w6BAddr heap1 0) (val := b0w)
    (by rw [hq2_4, signExtend12_ofNat_small (by decide : 0 < 2048), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
    (hs.w6_rw hkp hp hbok0.1 hbok0.2) (by unfold MachineState.getMem; rw [hq2_mem]; rfl)
  let q3 := (q2.setReg .x5 b0w).setPC (pcAt 6460)
  have cNz := w6_step_beq_ne (regions := some regs1) (by decide) .x5 .x0 _
    (w6_code_solveBlock_p4_at cfg1 6460 170 rfl (by decide) _ rfl) q3 rfl
    (by simp only [q3, HermiteSVP.W6.ExecBase.getReg_setPC, getReg_setReg_ite, HermiteSVP.W6.ExecBase.getReg_x0, reduceCtorEq, ↓reduceIte]; exact hb0_spec.1)
  let aluExp : List Instr := [.ANDI .x5 .x5 (BitVec.ofNat 12 255), .ADDI .x5 .x5 (BitVec.ofNat 12 3968)]
  have cExp := HermiteSVP.W6.AluFast.w6_cps_alu_slice (whole := w6Image cfg1) (regions := some regs1) (idx := 6461)
    aluExp (by decide) (w6_code_slice_solveBlock_p4 cfg1 171 2 (by decide) _ dp_b0_exp_x5_eq) (by decide) (q3.setPC (pcAt 6461)) rfl
  obtain ⟨q4, hq4_def⟩ : ∃ q4 : State, q4 = (HermiteSVP.W6.AluFast.execAluList (q3.setPC (pcAt 6461)) aluExp).setPC (pcAt 6463) := ⟨_, rfl⟩
  change Cps _ _ _ ((HermiteSVP.W6.AluFast.execAluList (q3.setPC (pcAt 6461)) aluExp).setPC (pcAt 6463)) _ _ at cExp; rw [← hq4_def] at cExp
  have hq4_mem : q4.mem = q0.mem := by rw [hq4_def, HermiteSVP.W6.ExecBase.mem_setPC, HermiteSVP.W6.AluFast.mem_execAluList]; simp only [q3, HermiteSVP.W6.ExecBase.mem_setPC, mem_setReg_eq, hq2_mem]
  have hq4_5_int : (q4.getReg .x5).toInt = unpackB56Exp b0w := by
    rw [hq4_def]; simp only [aluExp, HermiteSVP.W6.AluFast.execAluList, HermiteSVP.W6.ExecBase.getReg_setPC, HermiteSVP.W6.AluFast.getReg_execAlu1_ite,
      HermiteSVP.W6.AluFast.aluDestReg, HermiteSVP.W6.AluFast.aluVal, reduceCtorEq, ↓reduceIte]
    simp only [q3, HermiteSVP.W6.ExecBase.getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rfl
  have hq4_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → q4.getReg r = q0.getReg r := fun r hr => by
    rw [hq4_def, HermiteSVP.W6.ExecBase.getReg_setPC, HermiteSVP.W6.AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl|rfl|rfl <;> decide)]
    rcases hr with rfl|rfl|rfl <;> (simp only [q3, HermiteSVP.W6.ExecBase.getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hq2_keep _ (by simp))
  have hcy_a : HermiteSVP.W6.AluFast.aluCycles aluB0 = 3 ∧ aluB0.length = 3 ∧ HermiteSVP.W6.AluFast.aluCycles aluExp = 2 ∧ aluExp.length = 2 :=
    ⟨by decide, rfl, by decide, rfl⟩
  have cTo4 := ((((cLdTop.trans cBeq).trans cB0p).trans cLdB0).trans cNz).trans cExp
  by_cases hneg : unpackB56Exp b0w < 0
  · -- Fast exit (`6463 → 6538 → retPC`)!
    have cBlt := w6_step_blt_lt (regions := some regs1) (target := 6538) (by decide) .x5 .x0 _
      (w6_code_solveBlock_p4_at cfg1 6463 173 rfl (by decide) _ rfl) q4 (by rw [hq4_def, HermiteSVP.W6.ExecBase.pc_setPC]; rfl)
      (by rw [HermiteSVP.W6.ExecBase.getReg_x0, BitVec.slt, hq4_5_int, BitVec.toInt_zero]; exact decide_eq_true hneg) (by decide)
    let uFe := q4.setPC (pcAt 6538)
    have huFe_mem : uFe.mem = q0.mem := (HermiteSVP.W6.ExecBase.mem_setPC _ _).trans hq4_mem
    obtain ⟨t, cRet, ht_pc, ht_28, ht_29, ht_30, hfwR, ht_sp⟩ :=
      w6_sb_ret_at hs hkp hp hsp1 hsp6 uFe retPC rfl
        ((HermiteSVP.W6.ExecBase.getReg_setPC _ _ _).trans ((hq4_keep .x28 (by simp)).trans hx28))
        (by unfold MachineState.getMem; rw [huFe_mem]; exact hsp_m)
        (by unfold MachineState.getMem; rw [huFe_mem]; exact hfr_ret) hret_even
    have hfw_tot : W6OnlyWrites heap1 q0 t (fun off => off = CTRL_SP * 8) :=
      (W6OnlyWrites.of_mem_eq huFe_mem).trans hfwR
    have hfp : W14DPPreserved heap1 (sp - 1) q0 t :=
      ⟨fun sl hsl => hfw_tot.read_slot (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; rcases hsl with rfl|rfl|rfl <;> decide) hsp_lt,
       fun off h1 h2 h3 => hfw_tot.read_w6 h1 h2 (by
         rcases h3 with h3 | ⟨h3a, _⟩ | ⟨h3a, _⟩
         · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
           rcases h3 with rfl|rfl|rfl|rfl|rfl <;> (try simp only [CTRL_SP, CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE]) <;> omega
         · have : W6_STACK_OFF = 512 := rfl; unfold CTRL_SP; omega
         · have : W6_CE_OFF = 9480 := rfl; unfold CTRL_SP; omega) hsp_lt⟩
    have hb0_eq : caBSq st0 pos 0 = ((D st0 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ) := by
      simp only [caBSq, Nat.add_zero, dif_pos (by omega : pos + 1 ≤ n)]
    refine ⟨t, _, _, vals0, st0, (cTo4.trans cBlt).trans cRet, ht_pc,
      ht_28.trans ((HermiteSVP.W6.ExecBase.getReg_setPC _ _ _).trans ((hq4_keep .x28 (by simp)).trans hx28)),
      ht_29.trans ((HermiteSVP.W6.ExecBase.getReg_setPC _ _ _).trans ((hq4_keep .x29 (by simp)).trans hx29)),
      ht_30.trans ((HermiteSVP.W6.ExecBase.getReg_setPC _ _ _).trans (hq4_keep .x30 (by simp))),
      hfw_tot.realizes hreal hsp_lt, hview, hbdry, hconst, hred0,
      fun _ _ _ => BlockSubspaceSpan.refl _ _ _ _, rfl, fun _ => Iff.rfl, fun _ _ => rfl,
      by rw [← hb0_eq]; exact dp_top_fast_exit_ineq hR0 hb0_spec.1 hneg hb0_spec.2.2.1,
      ht_sp, hfp,
      by rw [hcy_a.2.1, hcy_a.2.2.2]; omega, by rw [hcy_a.1, hcy_a.2.2.1]; omega⟩
  · -- Enumerate (`6463 → 6464..6471 → 6476..6477 → w6_sb_shrink_loop_at → w6_sb_chk_triv_and_insert_at → retPC`)!
    have cBlt := w6_step_blt_ge (regions := some regs1) (by decide) .x5 .x0 _
      (w6_code_solveBlock_p4_at cfg1 6463 173 rfl (by decide) _ rfl) q4 (by rw [hq4_def, HermiteSVP.W6.ExecBase.pc_setPC]; rfl)
      (by rw [HermiteSVP.W6.ExecBase.getReg_x0, BitVec.slt, hq4_5_int, BitVec.toInt_zero]; exact decide_eq_false hneg)
    have hR0_le_3_2_b0 : R0 ≤ ((3 : ℝ) / 2) * b_sq 0 := by
      -- Directly from `hb0_spec`: `1 ≤ unpackB56Val b0w ≤ (1 + 2^-54) * (b_sq 0 / R0)` ⇒ `R0 ≤ (3/2) * b_sq 0`!
      have hge1 : (1 : ℝ) ≤ unpackB56Val b0w := by
        unfold unpackB56Val; rw [if_neg hb0_spec.1]
        have hmR : (2 : ℝ) ^ (63 : Int) ≤ (((b0w >>> 8) <<< 8).toNat : ℝ) := by
          have h : ((2 ^ 63 : Nat) : ℝ) ≤ (((b0w >>> 8) <<< 8).toNat : ℝ) := by exact_mod_cast hb0_spec.2.1
          simpa only [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast] using h
        have hp0 : (2 : ℝ) ^ (-63 : Int) ≤ (2 : ℝ) ^ (unpackB56Exp b0w - 63) :=
          zpow_le_zpow_right₀ (by norm_num) (by linarith only [not_lt.mp hneg])
        have hmul := mul_le_mul hmR hp0 (by positivity) (by positivity)
        have h1 : (2 : ℝ) ^ (63 : Int) * (2 : ℝ) ^ (-63 : Int) = 1 := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        linarith only [hmul, h1]
      have hle32 : 1 ≤ ((3 : ℝ) / 2) * (b_sq 0 / R0) := by
        have h1 := hge1.trans hb0_spec.2.2.2
        have hnn : 0 ≤ b_sq 0 / R0 := div_nonneg (hb_pos 0 (by omega)).le hR0.le
        have hcoef : (1 : ℝ) + (2 : ℝ) ^ (-54 : Int) ≤ (3 : ℝ) / 2 := by norm_num
        nlinarith only [h1, hnn, hcoef]
      rw [mul_div_assoc', le_div_iff₀ hR0] at hle32; linarith only [hle32]
    have hR0_le_2b0 : R0 ≤ 2 * b_sq 0 := by
      have hb0p := hb_pos 0 (by omega)
      linarith only [hR0_le_3_2_b0, hb0p]
    -- `6464..6471 → 6476`: load `frame[3] = 0`, branch to `6476`, set `CTRL_TMP4 := 0`!
    let uSy := q4.setPC (pcAt 6464)
    have cLdSp := w6_step_ld (regions := some regs1) (by decide) .x3 .x28 _
      (w6_code_solveBlock_p4_at cfg1 6464 174 rfl (by decide) _ rfl) uSy rfl
      (addr := w6CtrlAddr heap1 CTRL_SP) (val := BitVec.ofNat 64 sp)
      (by simp only [uSy, HermiteSVP.W6.ExecBase.getReg_setPC, hq4_keep .x28 (by simp), hx28]; exact w6_ctrl_addr_eq heap1 CTRL_SP (by decide))
      (hs.w6_rw hkp hp (off := CTRL_SP * 8) (by decide) (by decide))
      (by simp only [uSy, getMem_setPC]; unfold MachineState.getMem; rw [hq4_mem]; exact hsp_m)
    let sy1 := (uSy.setReg .x3 (BitVec.ofNat 64 sp)).setPC (pcAt 6465)
    let aluFr : List Instr := [.ADDI .x3 .x3 (BitVec.ofNat 12 4095), .SLLI .x4 .x3 (BitVec.ofNat 6 7),
      .ADDI .x5 .x0 (BitVec.ofNat 12 512), .ADD .x5 .x28 .x5, .ADD .x5 .x5 .x4]
    have cFr5 := HermiteSVP.W6.AluFast.w6_cps_alu_slice (whole := w6Image cfg1) (regions := some regs1) (idx := 6465)
      aluFr (by decide) (w6_code_slice_solveBlock_p4 cfg1 175 5 (by decide) _ dp_frame_x5_eq) (by decide) sy1 rfl
    obtain ⟨sy2, hsy2_def⟩ : ∃ sy2 : State, sy2 = (HermiteSVP.W6.AluFast.execAluList sy1 aluFr).setPC (pcAt 6470) := ⟨_, rfl⟩
    change Cps _ _ _ ((HermiteSVP.W6.AluFast.execAluList sy1 aluFr).setPC (pcAt 6470)) _ _ at cFr5; rw [← hsy2_def] at cFr5
    have hsy2_mem : sy2.mem = q0.mem := by rw [hsy2_def, HermiteSVP.W6.ExecBase.mem_setPC, HermiteSVP.W6.AluFast.mem_execAluList]; simp only [sy1, uSy, HermiteSVP.W6.ExecBase.mem_setPC, mem_setReg_eq, hq4_mem]
    have hsy2_5 : sy2.getReg .x5 = w6StackAddr heap1 (sp - 1) 0 := by
      rw [hsy2_def]; simp only [aluFr, HermiteSVP.W6.AluFast.execAluList, HermiteSVP.W6.ExecBase.getReg_setPC, HermiteSVP.W6.AluFast.getReg_execAlu1_ite,
        HermiteSVP.W6.AluFast.aluDestReg, HermiteSVP.W6.AluFast.aluVal, HermiteSVP.W6.ExecBase.getReg_x0, reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 7).toNat = 7 from rfl]
      simp only [sy1, uSy, HermiteSVP.W6.ExecBase.getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hq4_keep .x28 (by simp), hx28, dp_ofNat_sub1 hsp1 (by omega)]
      exact dp_frame_base_eq heap1 (sp - 1) (by omega)
    have hsy2_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → sy2.getReg r = q0.getReg r := fun r hr => by
      rw [hsy2_def, HermiteSVP.W6.ExecBase.getReg_setPC, HermiteSVP.W6.AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl|rfl|rfl <;> decide)]
      rcases hr with rfl|rfl|rfl <;> (simp only [sy1, uSy, HermiteSVP.W6.ExecBase.getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hq4_keep _ (by simp))
    have hst3_ok := dp_stack_off_ok (sp1 := sp - 1) (field := 3) (by omega) (by decide)
    have cLdBp := w6_step_ld (regions := some regs1) (by decide) .x6 .x5 _
      (w6_code_solveBlock_p4_at cfg1 6470 180 rfl (by decide) _ rfl) sy2 (by rw [hsy2_def, HermiteSVP.W6.ExecBase.pc_setPC]; rfl)
      (addr := w6StackAddr heap1 (sp - 1) 3) (val := 0#64)
      (by rw [hsy2_5, dp_stack_addr_eq, dp_stack_addr_eq, signExtend12_ofNat_small (by decide : 24 < 2048), ← BitVec.ofNat_add]; congr 1; omega)
      (hs.w6_rw hkp hp hst3_ok.1 hst3_ok.2) (by unfold MachineState.getMem; rw [hsy2_mem]; exact hfr_bp0)
    let sy3 := (sy2.setReg .x6 0#64).setPC (pcAt 6471)
    have cBeq0 := w6_step_beq_eq (regions := some regs1) (target := 6476) (by decide) .x6 .x0 _
      (w6_code_solveBlock_p4_at cfg1 6471 181 rfl (by decide) _ rfl) sy3 rfl
      (by simp only [sy3, HermiteSVP.W6.ExecBase.getReg_setPC, getReg_setReg_ite, HermiteSVP.W6.ExecBase.getReg_x0, reduceCtorEq, ↓reduceIte]) (by decide)
    let uDe := sy3.setPC (pcAt 6476)
    have cPass0 := w6_step_sd (regions := some regs1) (by decide) .x28 .x0 _
      (w6_code_solveBlock_p4_at cfg1 6476 186 rfl (by decide) _ rfl) uDe rfl
      (addr := w6CtrlAddr heap1 CTRL_TMP4) (val := 0#64)
      (by simp only [uDe, sy3, HermiteSVP.W6.ExecBase.getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hsy2_keep .x28 (by simp), hx28]; exact w6_ctrl_addr_eq heap1 CTRL_TMP4 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP4 * 8) (by decide) (by decide)) (HermiteSVP.W6.ExecBase.getReg_x0 _)
    let uEn := (uDe.setMem (w6CtrlAddr heap1 CTRL_TMP4) 0#64).setPC (pcAt 6477)
    have hfw_uEn : W6OnlyWrites heap1 q0 uEn (fun off => off = CTRL_TMP4 * 8) :=
      (W6OnlyWrites.of_mem_eq (by simp only [uDe, sy3, HermiteSVP.W6.ExecBase.mem_setPC, mem_setReg_eq, hsy2_mem])).trans
        ((W6OnlyWrites.setMem_ctrl (P := fun off => off = CTRL_TMP4 * 8) (idx := CTRL_TMP4) (by decide) rfl).trans
          (W6OnlyWrites.of_mem_eq (HermiteSVP.W6.ExecBase.mem_setPC _ _)))
    -- Short vector existence at `pass = 0` via `w6_inner_short_exists_in_seff`:
    have hex_enum_0 : ∃ v : Nat → Int, (∃ l < s_len, v l ≠ 0) ∧
        enumTruePartial b_sq R0 μ v 0 s_len ≤ 1 := by
      let Dfun : Nat → ℝ := fun q => if hq : q ≤ s_len then ((D st0 ⟨pos + q, by omega⟩ : Int) : ℝ) else 1
      let μfun : Nat → Nat → ℝ := fun j i => if hj : j < s_len then if hi : i < s_len then
        ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ : Rat) : ℝ) else 0 else 0
      obtain ⟨v0, hv0_nz, hv0_le⟩ := w6_inner_short_exists_in_seff (s_eff := s_len) (s_len := s_len) (r_best := s_len)
        (D := Dfun) (μ := μfun) (R0 := R0) (by omega) le_rfl (by omega) (by omega) le_rfl hR0
        (fun q hq => by dsimp only [Dfun]; rw [dif_pos hq]; exact hD_pos_R q hq)
        (fun i hi => by dsimp only [μfun]; rw [dif_pos hi, dif_pos hi, Hex.GramSchmidt.Int.coeffs_diag, Rat.cast_one])
        (by dsimp only [Dfun]; rw [dif_pos le_rfl, dif_pos (Nat.zero_le _)]; simpa only [Nat.add_zero] using hR0_lo)
        (fun _ h1 h2 => by omega)
      refine ⟨v0, hv0_nz, ?_⟩
      have heq : R0 * enumTruePartial b_sq R0 μ v0 0 s_len =
          ∑ i ∈ Finset.Ico 0 s_len, (Dfun (i + 1) / Dfun i) *
            ((v0 i : ℝ) + ∑ l ∈ Finset.Ico (i + 1) s_len, μfun l i * (v0 l : ℝ)) ^ 2 := by
        unfold enumTruePartial enumTrueResidual; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i hi; rw [Finset.mem_Ico] at hi
        dsimp only [b_sq, μ, caBSq, caMu, Dfun, μfun]; rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
        have hsum_eq : ∑ l ∈ Finset.Ico (i + 1) s_len,
            (if hl : pos + l < n then if hi' : pos + i < n then
              ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) ⟨pos + l, hl⟩ ⟨pos + i, hi'⟩ : Rat) : ℝ) else 0 else 0) * (v0 l : ℝ) =
            ∑ l ∈ Finset.Ico (i + 1) s_len,
              (if hl : l < s_len then if hi' : i < s_len then
                ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) ⟨pos + l, by omega⟩ ⟨pos + i, by omega⟩ : Rat) : ℝ) else 0 else 0) * (v0 l : ℝ) := by
          apply Finset.sum_congr rfl; intro l hl; rw [Finset.mem_Ico] at hl
          rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
        have hD_idx : D st0 ⟨pos + (i + 1), by omega⟩ = D st0 ⟨pos + i + 1, by omega⟩ :=
          congrArg (D st0) (Fin.ext (show pos + (i + 1) = pos + i + 1 by omega))
        rw [hsum_eq, hD_idx, ← mul_assoc, mul_div_cancel₀ _ hR0.ne']
      have h159 : (1 - (2 : ℝ) ^ (-159 : Int)) * R0 ≤ R0 := by
        have : (0 : ℝ) < (2 : ℝ) ^ (-159 : Int) := by positivity
        nlinarith only [this, hR0]
      exact le_of_mul_le_mul_left (by rw [mul_one, heq]; exact hv0_le.trans h159) hR0
    -- Call `w6_sb_shrink_loop_top172_at` (`isTop = true, pass = 0, 9 * 2^17` drop bound)!
    let B0 : Nat → Word := fun r => q0.getMem (w6BAddr heap1 r)
    let M_hi : Nat → Nat → Word := fun i' j' => q0.getMem (w6MuAddr heap1 i' j' 1)
    let M_lo : Nat → Nat → Word := fun i' j' => q0.getMem (w6MuAddr heap1 i' j' 0)
    have hne_tmp4 : ∀ idx, idx ≠ CTRL_TMP4 → idx * 8 ≠ CTRL_TMP4 * 8 := fun idx h => by omega
    obtain ⟨uSh, stSh, cySh, bestNorm, bestX, cSh, huSh_pc, huSh_28, huSh_29, huSh_30, hfwSh,
      htOk, htab_sh, hbn_lt, hbn_m, hbx_m, hbx_nz, hbx_bd, hbn_err, htrue_le, hcomp, hstSh, hcySh⟩ :=
      w6_sb_shrink_loop_top172_at hs hkp hp (b_sq := b_sq) (R0 := R0) (μ := μ) (M_hi := M_hi) (M_lo := M_lo)
        (by omega) hs172 hR0 hb_pos hdrop20 hR0_le_3_2_b0 hlast_2R hμ_le
        (fun i j hij hj => (hM_spec i j hij hj).1) (fun i j hij hj => (hM_spec i j hij hj).2)
        N0 hN0 B0
        (fun r hr => (hB_spec r hr).1) (fun r hr => (hB_spec r hr).2.1)
        (fun r hr => (hB_spec r hr).2.2.1) (fun r hr => (hB_spec r hr).2.2.2)
        hex_enum_0 uEn rfl
        (by simp only [uEn, uDe, sy3, HermiteSVP.W6.ExecBase.getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hsy2_keep .x28 (by simp), hx28])
        (by rw [hfw_uEn.read_ctrl (idx := CTRL_S_EFF) (by decide) (hne_tmp4 _ (by decide)) hsp_lt]; exact hctrlSeff)
        (by rw [hfw_uEn.read_ctrl (idx := CTRL_CUR_IS_TOP) (by decide) (hne_tmp4 _ (by decide)) hsp_lt]; exact hctrlTop)
        ⟨fun r hr => by
           have hok : W6_B_OFF + r * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (W6_B_OFF + r * 8) % 8 = 0 := by
             have := w6_extra_bytes_val; have : W6_B_OFF = 10928 := rfl; omega
           exact hfw_uEn.read_w6 hok.1 hok.2 (by have : W6_B_OFF = 10928 := rfl; unfold CTRL_TMP4; omega) hsp_lt,
         fun i j hij hj => ⟨by
           have hok : W6_MU_OFF + ((i * 192 + j) * 2 + 0) * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (W6_MU_OFF + ((i * 192 + j) * 2 + 0) * 8) % 8 = 0 := by
             have := w6_extra_bytes_val; have : W6_MU_OFF = 12464 := rfl; omega
           exact hfw_uEn.read_w6 hok.1 hok.2 (by have : W6_MU_OFF = 12464 := rfl; unfold CTRL_TMP4; omega) hsp_lt,
         by
           have hok : W6_MU_OFF + ((i * 192 + j) * 2 + 1) * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (W6_MU_OFF + ((i * 192 + j) * 2 + 1) * 8) % 8 = 0 := by
             have := w6_extra_bytes_val; have : W6_MU_OFF = 12464 := rfl; omega
           exact hfw_uEn.read_w6 hok.1 hok.2 (by have : W6_MU_OFF = 12464 := rfl; unfold CTRL_TMP4; omega) hsp_lt⟩⟩
    have hfw_toSh : W6OnlyWrites heap1 q0 uSh
        (fun off => EnumWrites off ∨ off = CTRL_TMP4 * 8 ∨ (W6_B_OFF ≤ off ∧ off < W6_MU_OFF)) :=
      (hfw_uEn.mono (fun _ h => Or.inr (Or.inl h))).trans (hfwSh.mono (fun _ h => Or.inl h))
    have hnot_sh : ∀ off, (off ∈ ([CTRL_OUTER_T * 8, CTRL_OUTER_I * 8, CTRL_N * 8, CTRL_HEAP * 8, CTRL_PHASE * 8, CTRL_SP * 8, CTRL_CUR_POS * 8, CTRL_S_EFF * 8, CTRL_CUR_IS_TOP * 8] : List Nat) ∨
        (208 ≤ off ∧ off < W6_LOGD_OFF) ∨ (W6_CE_OFF ≤ off ∧ off < W6_B_OFF)) →
        ¬ (EnumWrites off ∨ off = CTRL_TMP4 * 8 ∨ (W6_B_OFF ≤ off ∧ off < W6_MU_OFF)) := by
      intro off hcat hwr
      have : W6_B_OFF = 10928 := rfl; have : W6_MU_OFF = 12464 := rfl; have : W6_X_OFF = 602288 := rfl
      have : W6_LOGD_OFF = 1280 := rfl; have : W6_CE_OFF = 9480 := rfl
      unfold EnumWrites at hwr
      rcases hcat with h1 | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          (rcases hwr with (h|⟨ha,_⟩) | h | ⟨ha,_⟩
           · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
             rcases h with h|h|h|h|h|h|h|h|h|h|h <;> revert h <;> decide
           · (try simp only [CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE, CTRL_SP, CTRL_CUR_POS, CTRL_S_EFF, CTRL_CUR_IS_TOP] at ha) <;> omega
           · (try simp only [CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE, CTRL_SP, CTRL_CUR_POS, CTRL_S_EFF, CTRL_CUR_IS_TOP, CTRL_TMP4] at h) <;> omega
           · (try simp only [CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE, CTRL_SP, CTRL_CUR_POS, CTRL_S_EFF, CTRL_CUR_IS_TOP] at ha) <;> omega)
      · rcases hwr with (h|⟨ha,_⟩) | h | ⟨ha,_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
        · omega
        · (try simp only [CTRL_TMP4] at h) <;> omega
        · omega
      · rcases hwr with (h|⟨ha,_⟩) | h | ⟨ha,_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
        · omega
        · (try simp only [CTRL_TMP4] at h) <;> omega
        · omega
    have hst8_ok := dp_stack_off_ok (sp1 := sp - 1) (field := 8) (by omega) (by decide)
    -- Call `w6_sb_chk_triv_and_insert_gen_at` (`6504..6546 → retPC`, `isTop = true, pFin = 0`)!
    obtain ⟨t, stI, cyI, valsOut, stOut, cIns, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
      ht_red, ht_span, ht_det, ht_lat, ht_Dout, _, ht_top, _, ht_sp, ht_slots, ht_ext, hstI, hcyI⟩ :=
      w6_sb_chk_triv_and_insert_gen_at hs hkp hp hn (by omega) le_rfl (by omega) hstop hsp1 hsp6 (pFin := 0) (by decide) true (fun _ => rfl)
        (fun h => Bool.noConfusion h) st0 vals0 uSh retPC hR0 huSh_pc
        (huSh_28.trans (by simp only [uEn, uDe, sy3, HermiteSVP.W6.ExecBase.getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hsy2_keep .x28 (by simp), hx28]))
        (huSh_29.trans (by simp only [uEn, uDe, sy3, HermiteSVP.W6.ExecBase.getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hsy2_keep .x29 (by simp), hx29]))
        ((hfw_toSh.read_slot (by decide) hsp_lt).trans hslot2)
        ((hfw_toSh.read_ctrl (by decide) (hnot_sh _ (Or.inl (by simp))) hsp_lt).trans hctrlN)
        ((hfw_toSh.read_ctrl (by decide) (hnot_sh _ (Or.inl (by simp))) hsp_lt).trans hctrlPos)
        ((hfw_toSh.read_ctrl (by decide) (hnot_sh _ (Or.inl (by simp))) hsp_lt).trans hctrlSeff)
        ((hfw_toSh.read_ctrl (by decide) (hnot_sh _ (Or.inl (by simp))) hsp_lt).trans hctrlTop)
        ((hfw_toSh.read_ctrl (by decide) (hnot_sh _ (Or.inl (by simp))) hsp_lt).trans hsp_m)
        ((hfw_toSh.read_w6 hst8_ok.1 hst8_ok.2 (hnot_sh _ (Or.inr (Or.inl ⟨by have : W6_STACK_OFF = 512 := rfl; omega, by (try simp only [show W6_STACK_OFF = 512 from rfl, show W6_FRAME_WORDS = 16 from rfl, show W6_LOGD_OFF = 1280 from rfl]); omega⟩))) hsp_lt).trans hfr_ret)
        hret_even (hfw_toSh.realizes hreal hsp_lt) hview hbdry hconst hred0
        hbn_lt hbn_m hbx_m hbx_nz hbx_bd (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
        (by have h := hR0_le_2b0; simp only [b_sq, caBSq, Nat.add_zero, dif_pos (show pos + 1 ≤ n by omega)] at h; exact h)
        (fun h => Bool.noConfusion h)
        (fun h => Bool.noConfusion h)
        (by simpa only [pow_zero, div_one] using htOk) htab_sh
        (by simpa only [pow_zero, div_one] using hbn_err)
        (by simpa only [pow_zero, div_one] using htrue_le)
        (by simpa only [pow_zero, div_one] using hcomp)
    have hfp_uSh : W14DPPreserved heap1 (sp - 1) q0 uSh :=
      ⟨fun sl hsl => hfw_toSh.read_slot (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; rcases hsl with rfl|rfl|rfl <;> decide) hsp_lt,
       fun off h1 h2 h3 => hfw_toSh.read_w6 h1 h2 (hnot_sh off (by
         rcases h3 with h3 | ⟨h3a, h3b⟩ | h3
         · exact Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h3 ⊢; rcases h3 with h|h|h|h|h <;> simp [h])
         · exact Or.inr (Or.inl ⟨by (try simp only [show W6_STACK_OFF = 512 from rfl] at h3a); omega, by (try simp only [show W6_STACK_OFF = 512 from rfl, show W6_FRAME_WORDS = 16 from rfl, show W6_LOGD_OFF = 1280 from rfl] at h3b ⊢); omega⟩)
         · exact Or.inr (Or.inr h3))) hsp_lt⟩
    have hfp_ins : W14DPPreserved heap1 (sp - 1) uSh t :=
      ⟨ht_slots, fun off h1 h2 h3 => ht_ext off h1 h2 (by
        rcases h3 with h3 | ⟨h3a, h3b⟩ | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl ⟨by (try simp only [show W6_STACK_OFF = 512 from rfl] at h3a); omega, by (try simp only [show W6_STACK_OFF = 512 from rfl, show W6_FRAME_WORDS = 16 from rfl, show W6_LOGD_OFF = 1280 from rfl] at h3b ⊢); omega⟩)
        · exact Or.inr (Or.inr h3))⟩
    have hcy_fr : HermiteSVP.W6.AluFast.aluCycles aluFr = 5 ∧ aluFr.length = 5 := ⟨by decide, rfl⟩
    have cAll := ((((((cTo4.trans cBlt).trans cLdSp).trans cFr5).trans cLdBp).trans cBeq0).trans cPass0).trans (cSh.trans cIns)
    refine ⟨t, _, _, valsOut, stOut, cAll, ht_pc, ht_28, ht_29,
      ht_30.trans (huSh_30.trans (by simp only [uEn, uDe, sy3, HermiteSVP.W6.ExecBase.getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hsy2_keep .x30 (by simp))),
      ht_real, ht_view, ht_bdry, ht_const, ht_red, ht_span, ht_det, ht_lat, ht_Dout, ht_top rfl, ht_sp,
      hfp_uSh.trans hfp_ins,
      by rw [hcy_a.2.1, hcy_a.2.2.2, hcy_fr.2]; omega,
      by rw [hcy_a.1, hcy_a.2.2.1, hcy_fr.1]; omega⟩

/-! ## Section 2: Decomposed Strong-Induction `DP-Pr` Body (`20..223 → retPC`) -/

private abbrev W14DPExitInv {n : Nat} (stOut : Core.State n n) (pos s_len m : Nat) : Prop :=
  let Df (q : Nat) : ℝ := if hq : pos + q ≤ n then ((D stOut ⟨pos + q, by omega⟩ : Int) : ℝ) else 1
  ((s_len - m : Nat) : ℝ) * Real.log (Df m / Df 0) - (m : ℝ) * Real.log (Df s_len / Df m) ≤
    ((s_len : Int) * ((gsIterUQ24 s_len 130 25).getD m 0 : Int) : ℝ) / (D24 : ℝ) ∧
  (∀ i < m - 1, Real.log (Df (i + 1) / Df i) - Real.log (Df (i + 2) / Df (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) ∧
  (∀ i, m ≤ i → i < s_len - 1 → Real.log (Df (i + 1) / Df i) - Real.log (Df (i + 2) / Df (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) ∧
  (∀ j, 2 ≤ j → j ≤ m → ∀ k', 2 ≤ k' → k' ≤ j →
    (∑ u ∈ Finset.Ico (j - k') (j - 1), Real.log (Df (u + 1) / Df u)) -
      ((k' - 1 : Nat) : ℝ) * Real.log (Df j / Df (j - 1)) ≤
        ((k' : Int) * ((lnGbCENat180 k' : Int) + 4096) : ℝ) / (D24 : ℝ)) ∧
  (∀ i, m ≤ i → i < s_len - 1 → ∀ k', 2 ≤ k' → i + k' ≤ s_len →
    ((k' - 1 : Nat) : ℝ) * Real.log (Df (i + 1) / Df i) - ∑ j ∈ Finset.Ico (i + 1) (i + k'), Real.log (Df (j + 1) / Df j) ≤
      ((k' : Int) * ((lnGbCENat180 k' : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) ∧
  Real.log (Df m / Df (m - 1)) - Real.log (Df (m + 1) / Df m) ≤ (LN_BDRY34_Q24 : ℝ) / (D24 : ℝ)

private theorem w14_dp_not_prepWrites (off : Nat)
    (hcat : off ∈ ([CTRL_OUTER_T * 8, CTRL_OUTER_I * 8, CTRL_N * 8, CTRL_HEAP * 8, CTRL_PHASE * 8,
        CTRL_SP * 8, CTRL_CUR_POS * 8, CTRL_CUR_S * 8, CTRL_CUR_IS_TOP * 8] : List Nat) ∨
        (208 ≤ off ∧ off < W6_LOGD_OFF) ∨ (W6_CE_OFF ≤ off ∧ off < W6_B_OFF)) :
    ¬ PrepWrites off := by
  intro hpw
  have : W6_B_OFF = 10928 := rfl
  have : W6_LOGD_OFF = 1280 := rfl
  have : W6_CE_OFF = 9480 := rfl
  unfold PrepWrites at hpw
  rcases hcat with h1 | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      (rcases hpw with h | ⟨ha, _⟩
       · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
         rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> revert h <;> decide
       · exact absurd ha (by decide))
  · rcases hpw with h | ⟨ha, _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · omega
  · rcases hpw with h | ⟨ha, _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · omega

private theorem w14_dp_sr3_of_red {n pos s_len : Nat} {st3 : Core.State n n} {vals3 : Heap}
    (hstop : pos + s_len ≤ n)
    (hview3 : Controller64.NativeView (project vals3) st3)
    (hbdry3 : TargetBounds.Boundary st3)
    (hred3 : PrefixSizeReduced st3.b (pos + s_len)) :
    ∀ i j, i < j → j < s_len →
      2 * |vals3 (CellLayout64.Cell.mk .nu (1024 * (pos + j) + (pos + i)))| ≤
        vals3 (CellLayout64.Cell.mk .determinant (pos + i + 1)) := by
  intro i j hij hjs
  have hbr : ((Nu st3 ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ : Int) : Rat) =
      ((D st3 ⟨pos + i + 1, by omega⟩ : Int) : Rat) *
      Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st3.b) ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ :=
    HexLLLTheory.lllState_ν_eq_coeffs st3 hbdry3.valid (pos + j) (pos + i) (by omega) (by omega) (by omega)
  have hnu : vals3 (CellLayout64.Cell.mk .nu (1024 * (pos + j) + (pos + i))) = Nu st3 ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ := by
    have h := hview3.coefficient ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ (by dsimp; omega)
    simpa only [project, Initializer64.Cell.toLayout, CellStaging64.nu, Nu] using h
  have hDi : vals3 (CellLayout64.Cell.mk .determinant (pos + i + 1)) = (D st3 ⟨pos + i + 1, by omega⟩ : Int) := by
    have hv := hview3.determinant ⟨pos + i + 1, by omega⟩
    simpa only [project, Initializer64.Cell.toLayout, D] using hv
  have hred := hred3 (pos + j) (pos + i) (by omega) (by omega) (by omega)
  have hdp : (0 : ℝ) < ((D st3 ⟨pos + i + 1, by omega⟩ : Int) : ℝ) := by
    exact_mod_cast (hbdry3.determinant ⟨pos + i + 1, by omega⟩).1
  have hbrR : ((Nu st3 ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ : Int) : ℝ) =
      ((D st3 ⟨pos + i + 1, by omega⟩ : Int) : ℝ) *
      ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st3.b) ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ : Rat) : ℝ) := by
    have h' := congrArg (Rat.cast (K := ℝ)) hbr; simpa only [Rat.cast_mul, Rat.cast_intCast] using h'
  have hmu_le : |((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st3.b) ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ : Rat) : ℝ)| ≤ 1 / 2 := by
    have h4 : (4 : ℝ) * ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st3.b) ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ : Rat) : ℝ) ^ 2 ≤ 1 := by
      have h' : ((4 * Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st3.b) ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ *
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st3.b) ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ : Rat) : ℝ) ≤ 1 := by exact_mod_cast hred
      simpa only [Rat.cast_mul, Rat.cast_ofNat, sq, mul_assoc] using h'
    rw [abs_le]; constructor <;> nlinarith only [h4]
  rw [hnu, hDi]
  have hrat : (2 : ℝ) * |((Nu st3 ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ : Int) : ℝ)| ≤ ((D st3 ⟨pos + i + 1, by omega⟩ : Int) : ℝ) := by
    rw [hbrR, abs_mul, abs_of_pos hdp]; nlinarith only [hmu_le, hdp]
  exact_mod_cast (show ((2 * |Nu st3 ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩| : Int) : ℝ) ≤ ((D st3 ⟨pos + i + 1, by omega⟩ : Int) : ℝ) by
    simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_abs] using hrat)

private theorem w14_dp_drop3_of_exitInv {n pos s_len : Nat} {st3 : Core.State n n}
    (hs131 : 131 ≤ s_len) (hs172 : s_len ≤ 172) (hstop : pos + s_len ≤ n)
    (hbdry3 : TargetBounds.Boundary st3)
    (hDP_inv : W14DPExitInv st3 pos s_len (s_len - 130)) :
    ∀ a' b', a' ≤ b' → b' < s_len →
      caBSq st3 pos a' ≤ (9 : ℝ) * (2 : ℝ) ^ (17 : Int) * caBSq st3 pos b' := by
  let m := s_len - 130
  have hDf3_pos : ∀ q (hqs : q ≤ s_len), (0 : ℝ) < ((D st3 ⟨pos + q, by omega⟩ : Int) : ℝ) := fun q hq => by
    exact_mod_cast (hbdry3.determinant ⟨pos + q, by omega⟩).1
  have hcap : hkzDropQ24 m + LN_BDRY34_NAT + hkzDropQ24 (s_len - m) ≤ DROP_20_9_8_Q24 := by
    have hm := hkzDropQ24_mono (a := m) (b := 42) (by omega) (by decide)
    have h130 : s_len - m = 130 := by omega
    rw [h130]; have := w14_dp_drop_42_130_le_20_9_8; omega
  exact w14_dp_drop_le_9_8_2p20 (s := s_len) (m := m) (b_sq := caBSq st3 pos)
    (fun j hj => by simp only [caBSq, dif_pos (by omega : pos + j + 1 ≤ n)]; exact div_pos (hDf3_pos (j + 1) (by omega)) (hDf3_pos j (by omega)))
    (by omega) (by omega) (by omega) (by omega) hcap
    (fun j hj1 hj2 k' hk1 hk2 => by
      have h1 := hDP_inv.2.2.2.1 j hj1 hj2 k' hk1 hk2
      convert h1 using 1
      · congr 1
        · apply Finset.sum_congr rfl; intro u hu; have := Finset.mem_Ico.mp hu
          simp only [caBSq, dif_pos (by omega : pos + u + 1 ≤ n), dif_pos (by omega : pos + u ≤ n), show pos + (u + 1) = pos + u + 1 by omega]
        · simp only [caBSq, dif_pos (by omega : pos + (j - 1) + 1 ≤ n), dif_pos (by omega : pos + j ≤ n), dif_pos (by omega : pos + (j - 1) ≤ n), show pos + (j - 1) + 1 = pos + j by omega])
    (fun i hi1 hi2 k' hk1 hk2 => by
      have h1 := hDP_inv.2.2.2.2.1 i hi1 hi2 k' hk1 hk2
      rw [lnGbCENat180_eq_160 (by omega)] at h1
      convert h1 using 1
      · congr 1
        · simp only [caBSq, dif_pos (by omega : pos + i + 1 ≤ n), dif_pos (by omega : pos + i ≤ n), show pos + (i + 1) = pos + i + 1 by omega]
        · apply Finset.sum_congr rfl; intro u hu; have := Finset.mem_Ico.mp hu
          simp only [caBSq, dif_pos (by omega : pos + u + 1 ≤ n), dif_pos (by omega : pos + u ≤ n), show pos + (u + 1) = pos + u + 1 by omega])
    (by
      have h1 := hDP_inv.2.2.2.2.2
      dsimp only [m]
      convert h1 using 1
      simp only [caBSq, dif_pos (by omega : pos + (s_len - 130 - 1) + 1 ≤ n), dif_pos (by omega : pos + (s_len - 130) + 1 ≤ n), dif_pos (by omega : pos + (s_len - 130) ≤ n), dif_pos (by omega : pos + (s_len - 130 - 1) ≤ n), dif_pos (by omega : pos + ((s_len - 130) + 1) ≤ n), show pos + ((s_len - 130) + 1) = pos + (s_len - 130) + 1 by omega, show pos + (s_len - 130 - 1) + 1 = pos + (s_len - 130) by omega])

private theorem w14DP2_to183_le {s_len beta stL stA stP : Nat} (hs131 : 131 ≤ s_len) (hbeta : beta ≤ 172)
    (hL : stL ≤ localLLLBudget)
    (hA : stA ≤ 25 * (((List.range (s_len - 1)).map fun i => w6C_Inner (min 130 (s_len - i)) + localLLLBudget + 100).sum + 50) + 25)
    (hP : stP ≤ (67 * ((s_len - 130) * 130) / 64 + 1) * w14DPLoopIterCy w6C_Inner (fun _ => w6C_L0) 130 beta) :
    10 + stL + stA + stP ≤ w14DP_body s_len - W6_C_PREP - 500000 := by
  rw [stageA_tour_eq hs131] at hA
  have hiter := w14DPLoopIterCy_mono_beta (cBound := w6C_Inner) (cBound2 := fun _ => w6C_L0) (b2 := 130) hbeta
  have hP_le : ((67 * ((s_len - 130) * 130)) / 64 + 1) * w14DPLoopIterCy w6C_Inner (fun _ => w6C_L0) 130 beta ≤
      ((67 * ((s_len - 130) * 130)) / 64 + 1) * w14DPLoopIterCy w6C_Inner (fun _ => w6C_L0) 130 172 :=
    Nat.mul_le_mul_left _ hiter
  unfold w14DP_body; dsimp only; omega

/-- **Prologue Part A (`base + 20 → base + 183`)**: LLL + Stage A (`25` tours) + `D+P` loop + `9 * 2^17` drop bound! -/
private theorem w14_dp_from20_to183_at {maxDim S a b p k n pos s_len sp : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hb0 : cfg1.b0 = 45) (hb1 : cfg1.b1 = 90) (hb2 : cfg1.b2 = 114) (htIn : cfg1.tInner = 25)
    (hbeta_ge : 172 ≤ cfg1.beta) (hbeta172 : cfg1.beta ≤ 172) (hbeta45 : 45 ≤ cfg1.beta)
    (hn : n ≤ 1024) (hs131 : 131 ≤ s_len) (hs172 : s_len ≤ 172) (hstop : pos + s_len ≤ n)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2)
    (hslTramp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTramp) w14TrampCode)
    (hslNest : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffEntryLoop) (w14NestedHandlerCode (w14EntryBase cfg1)))
    (hslUnpkR : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffUnpackRows) w14UnpackBlockRowsCode)
    (hslPackR : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffPackRows) w14PackBlockRowsCode)
    (hslSvp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualSvp) (w14DualSvpModeBCode (w14EntryBase cfg1)))
    (hslHkz : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualHkz) (w14DualHkzCode (w14EntryBase cfg1)))
    (hslTop : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTopDP) (w14SolveBlockTopDPCode (w14EntryBase cfg1) 130 25))
    (hslLib : W14LibSlices (w6Image cfg1) (w14EntryBase cfg1 + w14OffLib))
    (hslEucl : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffEuclid) Compressor.Adapters.dualEuclidCode)
    (st_floor : Core.State n n) (s_orig : Nat) (hstop_orig : pos + s_orig ≤ n)
    (hbdry_floor : TargetBounds.Boundary st_floor)
    (hfloor_orig : ∀ t < s_orig, ((2 : ℝ) ^ (223 : Nat))⁻¹ ≤ caBSq st_floor pos t)
    (hs_orig : s_len ≤ s_orig)
    (st0 : Core.State n n) (vals0 : Heap) (s0 : State)
    (hspan_floor : BlockSubspaceSpan st_floor.b st0.b pos s_orig)
    (hceil_blk : ∀ t < s_len, caBSq st0 pos t ≤ ((3 : ℝ) / 4) * (2 : ℝ) ^ (925 : Nat))
    (hceil_out : ∀ j < n, (j < pos ∨ pos + s_len ≤ j) → caBSq st0 0 j ≤ (2 : ℝ) ^ (945 : Nat))
    (hpc : s0.pc = pcAt (w14EntryBase cfg1 + w14OffTopDP + 20))
    (hx28 : s0.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx29 : s0.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hslot2 : s0.getMem (slotAddress (w6Heap cfg1 p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN : s0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hsp_m : s0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hfr_pos : s0.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 0) = BitVec.ofNat 64 pos)
    (hfr_s : s0.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 1) = BitVec.ofNat 64 s_len)
    (hfr_b2 : s0.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 3) = BitVec.ofNat 64 130)
    (hfr_m : s0.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 4) = BitVec.ofNat 64 (s_len - 130))
    (hreal : Realizes s0 (w6Heap cfg1 p k a b) vals0)
    (hview : Controller64.NativeView (project vals0) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants vals0)
    (hred0 : PrefixSizeReduced st0.b pos)
    (hce : W6CEValid s0 (w6Heap cfg1 p k a b) cfg1.beta)
    (hx30 : s0.getReg .x30 = BitVec.ofNat 64 n) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    ∃ uP st13 cy13 vals3 st3,
      Cps (w6Image cfg1) (some regs1) s0 uP st13 cy13 ∧
      uP.pc = pcAt (w14EntryBase cfg1 + w14OffTopDP + 183) ∧
      uP.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      uP.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      uP.getReg .x30 = s0.getReg .x30 ∧
      Realizes uP heap1 vals3 ∧
      Controller64.NativeView (project vals3) st3 ∧
      TargetBounds.Boundary st3 ∧
      CellLovasz64.Constants vals3 ∧
      PrefixSizeReduced st3.b (pos + s_len) ∧
      (∀ bound (hb1' : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan st0.b st3.b pos (bound - pos)) ∧
      Hex.GramSchmidt.Int.gramDet st3.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice st3.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D st3 j = D st0 j) ∧
      W14DPExitInv st3 pos s_len (s_len - 130) ∧
      (∀ a' b', a' ≤ b' → b' < s_len → caBSq st3 pos a' ≤ (9 : ℝ) * (2 : ℝ) ^ (17 : Int) * caBSq st3 pos b') ∧
      uP.getMem (w6CtrlAddr heap1 CTRL_SP) = BitVec.ofNat 64 sp ∧
      (∀ f < 16, f ≠ 6 → f ≠ 7 → uP.getMem (w6StackAddr heap1 (sp - 1) f) = s0.getMem (w6StackAddr heap1 (sp - 1) f)) ∧
      W14DPPreserved heap1 (sp - 1) s0 uP ∧
      st13 ≤ w14DP_body s_len - W6_C_PREP - 500000 ∧
      cy13 ≤ w14DP_body s_len - W6_C_PREP - 500000 := by
  intro heap1 regs1
  let base := w14EntryBase cfg1 + w14OffTopDP
  let m := s_len - 130
  have hs := hw.hs1
  have hb40 : base < 2 ^ 40 := by have := hs.entry_lt_2p20; unfold base w14OffTopDP; omega
  have hfr_ok : ∀ f < 16, W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8 + 8 ≤ W6_EXTRA_BYTES ∧
      (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8) % 8 = 0 := fun f hf =>
    dp_stack_off_ok (sp1 := sp - 1) (field := f) (by omega) hf
  have hfst : ∀ idx (hidx : idx < 225) (h1 : idx ≠ 1) (h13 : idx ≠ 13) (h29 : idx ≠ 29) (h44 : idx ≠ 44)
      (h66 : idx ≠ 66) (h76 : idx ≠ 76) (h100 : idx ≠ 100) (h134 : idx ≠ 134) (h148 : idx ≠ 148)
      (h160 : idx ≠ 160) (h171 : idx ≠ 171) (h181 : idx ≠ 181) (h195 : idx ≠ 195) (h207 : idx ≠ 207)
      (h216 : idx ≠ 216) (h221 : idx ≠ 221) (h223 : idx ≠ 223) (h224 : idx ≠ 224) (st : State),
      st.pc = pcAt (base + idx) →
      fetch (w6Image cfg1) st = some ((w14SolveBlockTopDPCode 0 0 0)[idx]'(by rw [w14SolveBlockTopDPCode_length]; omega)) := by
    intro idx hidx h1 h13 h29 h44 h66 h76 h100 h134 h148 h160 h171 h181 h195 h207 h216 h221 h223 h224 st hst
    have h := fetch_of_slice hslTop (k := idx) (by rw [w14SolveBlockTopDPCode_length]; omega) hst
    rwa [dp_static_idx_eq (w14EntryBase cfg1) 130 25 idx hidx h1 h13 h29 h44 h66 h76 h100 h134 h148 h160 h171 h181 h195 h207 h216 h221 h223 h224] at h
  have hfa : ∀ idx (hidx : idx < 225) (h1 : idx ≠ 1) (h13 : idx ≠ 13) (h29 : idx ≠ 29) (h44 : idx ≠ 44)
      (h66 : idx ≠ 66) (h76 : idx ≠ 76) (h100 : idx ≠ 100) (h134 : idx ≠ 134) (h148 : idx ≠ 148)
      (h160 : idx ≠ 160) (h171 : idx ≠ 171) (h181 : idx ≠ 181) (h195 : idx ≠ 195) (h207 : idx ≠ 207)
      (h216 : idx ≠ 216) (h221 : idx ≠ 221) (h223 : idx ≠ 223) (h224 : idx ≠ 224),
      fetchAt (w6Image cfg1) (pcAt (base + idx)) = some ((w14SolveBlockTopDPCode 0 0 0)[idx]'(by rw [w14SolveBlockTopDPCode_length]; omega)) :=
    fun idx hidx h1 h13 h29 h44 h66 h76 h100 h134 h148 h160 h171 h181 h195 h207 h216 h221 h223 h224 =>
      hfst idx hidx h1 h13 h29 h44 h66 h76 h100 h134 h148 h160 h171 h181 h195 h207 h216 h221 h223 h224 { s0 with pc := pcAt (base + idx) } rfl
  -- 1. `20..29`: load `pos, s_len`, call `w6_local_lll_span_at`
  obtain ⟨p1, rFr0, hp1, hm1, _, hx4_1, hr1⟩ :=
    w14_dp_load_frame_x4_at hw hkp hp hsp1 (by omega) (idx := base + 20)
      (hfa 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hfa 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hfa 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hfa 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hfa 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hfa 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      hpc hx28 hsp_m
  obtain ⟨p2, r26, hp2, hm2, hx10_2, hr2⟩ := step_ld_buf_ex (regions := regs1)
    (hfst 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p1 (by simpa only [Nat.add_assoc] using hp1))
    (by simpa only [Nat.add_assoc] using hp1) (dp_ctrl_buf hw hkp hp _ (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2 false) (i := 0) (by decide)
    (by rw [hx4_1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨p3, r27, hp3, hm3, hx6_3, hr3⟩ := step_ld_buf_ex (regions := regs1)
    (hfst 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p2 (by simpa only [Nat.add_assoc] using hp2))
    (by simpa only [Nat.add_assoc] using hp2) (dp_ctrl_buf hw hkp hp _ (hfr_ok 1 (by decide)).1 (hfr_ok 1 (by decide)).2 false) (i := 0) (by decide)
    (by rw [hr2 .x4 (by decide), hx4_1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (off := 8) (by decide)).trans (congrArg (BitVec.ofNat 64) ?_); rw [show W6_FRAME_WORDS = 16 from rfl]; omega) (by decide)
  obtain ⟨p4, r28, hp4, hm4, hx11_4, hr4⟩ := step_add_ex (regions := regs1)
    (hfst 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p3 (by simpa only [Nat.add_assoc] using hp3))
    (by simpa only [Nat.add_assoc] using hp3) (by decide)
  have hf29 : fetch (w6Image cfg1) p4 = some (w14JalAbs .x1 (w14EntryBase cfg1 + 3445) LBL_fn_local_lll) := by
    have h := fetch_of_slice hslTop (k := 29) (by rw [w14SolveBlockTopDPCode_length]; decide) (hp4.trans (congrArg pcAt (by unfold base w14OffTopDP; omega)))
    rwa [dp_slot_29 (w14EntryBase cfg1) 130 25] at h
  have hp4_pc : p4.pc = pcAt (w14EntryBase cfg1 + 3445) := by
    rw [show base + 20 + 6 + 1 + 1 + 1 = w14EntryBase cfg1 + 3445 by unfold base w14OffTopDP; omega] at hp4; exact hp4
  obtain ⟨p5, r29, hp5, hm5, hx1_5, hr5⟩ := step_jal_ex (regions := regs1) hf29 hp4_pc
    (w14JalAbs_target (w14EntryBase cfg1 + 3445) LBL_fn_local_lll (by have := hs.entry_lt_2p20; omega) (by unfold LBL_fn_local_lll; decide)) (by decide)
  have hmp5 : p5.mem = s0.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  have hret30 : pcAt (w14EntryBase cfg1 + 3445 + 1) = pcAt (base + 30) := by refine congrArg pcAt ?_; unfold base w14OffTopDP; omega
  obtain ⟨uL, stL, cyL, vals1, st1, cL, huL_pc, huL_28, huL_29, huL_30, hreal1, hview1, hbdry1, hconst1,
    hred1, hlov1, _, hDout1, hgd1, hlat1, hspan1, hslL, hextL, hstL, hcyL⟩ :=
    w6_local_lll_span_at hs hkp hp n pos (pos + s_len) vals0 st0 p5 (pcAt (base + 30)) hp5
      (by rw [hx1_5, hret30]) (dp_pc_even (base + 30) (by omega))
      (by rw [hr5 .x10 (by decide), hr4 .x10 (by decide), hr3 .x10 (by decide), hx10_2, Nat.mul_zero, Nat.add_zero]; unfold rdW MachineState.getMem; rw [hm1]; exact hfr_pos)
      (by rw [hr5 .x11 (by decide), hx11_4, hr3 .x10 (by decide), hx10_2, hx6_3, Nat.mul_zero, Nat.add_zero]
          have h1 : rdW p1 (heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 0) * 8)) = BitVec.ofNat 64 pos := by unfold rdW MachineState.getMem; rw [hm1]; exact hfr_pos
          have h2 : rdW p2 (w6Heap cfg1 p k a b + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 1) * 8) + 0) = BitVec.ofNat 64 s_len := by unfold rdW MachineState.getMem; rw [hm2, hm1]; exact hfr_s
          rw [h1, h2, bv64_add])
      ((hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28 (by decide) (by decide) (by decide)).trans hx28)))))
      ((hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide)).trans ((hr3 .x29 (by decide)).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide) (by decide) (by decide)).trans hx29)))))
      (by omega) hstop hn
      (by unfold MachineState.getMem; rw [hmp5]; exact hslot2)
      (realizes_of_memory hreal hmp5) hview hbdry hconst hred0
  have hfpL0 := localLLL_preserves_frame (heap := heap1) (sp := sp - 1) (by omega) hslL hextL
  have hfpL : W14DPPreserved heap1 (sp - 1) s0 uL := W14DPPreserved.of_framePreserved (w14DA_fp_of_mem_eq_left hfpL0.1 hmp5)
  have huL_sp : uL.getMem (w6CtrlAddr heap1 CTRL_SP) = BitVec.ofNat 64 sp :=
    hfpL0.2.1.trans (by unfold MachineState.getMem; rw [hmp5]; exact hsp_m)
  have huL_fr : ∀ f < 16, uL.getMem (w6StackAddr heap1 (sp - 1) f) = s0.getMem (w6StackAddr heap1 (sp - 1) f) := fun f hf =>
    (hfpL0.2.2 (sp - 1) (by omega) f hf).trans (by unfold MachineState.getMem; rw [hmp5])
  -- 2. Stage A (`30..90 → 91`)
  have hChild1 : W6ChildSpec cfg1 maxDim S a b p k n sp 130 w6C_Inner :=
    w6_child_l3 hs hkp hp hb0 hb1 hb2 htIn hn hsp2
  obtain ⟨uA, stA, cyA, vals2, st2, cA, huA_pc, huA_28, huA_29, huA_30, hreal2, hview2, hbdry2, hconst2,
    hred2, hlov2, hspan2, hgd2, hlat2, hDout2, hpot2, huA_sp, huA_fr, hfpA, hstA, hcyA⟩ :=
    w14_dp_stageA_at hw hkp hp hn (by omega) (by omega) hstop (by decide) (by omega) (by decide) (by decide)
      hsp1 (by omega) hChild1 hslTop st1 vals1 uL huL_pc huL_28 huL_29
      ((hfpL.1 2 (by simp)).trans hslot2)
      ((hfpL.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hctrlN)
      huL_sp ((huL_fr 0 (by decide)).trans hfr_pos) ((huL_fr 1 (by decide)).trans hfr_s)
      ((huL_fr 3 (by decide)).trans hfr_b2) hreal1 hview1 hbdry1 hconst1 hred1 hlov1
      (W6CEValid.mono (by omega) (hfpL.ceValid (by omega) hce))
  have hfpA' : W14DPPreserved heap1 (sp - 1) uL uA := by
    first | exact hfpA | exact W14DPPreserved.of_framePreserved hfpA
  -- 3. `D+P` Loop (`91..182 → 183`): weaken `hceil_blk` from `(3/4)*2^925` to `2^925` so `DP_B` stays untouched!
  have hChild2 : ∀ k', 2 ≤ k' → k' ≤ m → W6ChildSpec cfg1 maxDim (w14TightS maxDim cfg1 a b) a b p k k' 0 45 (fun _ => w6C_L0) :=
    fun k' _ _ => w6_child_l0 hw.tight_spaceOk hkp hp hb0 hb1 hb2 (by omega) (by decide)
  have hspan_ref2 : BlockSubspaceSpan st0.b st2.b pos s_len := by
    simpa only [Nat.add_sub_cancel_left] using (hspan1 (pos + s_len) le_rfl hstop).trans (hspan2 (pos + s_len) le_rfl hstop)
  have hD_ref2 : ∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D st2 j = D st0 j :=
    fun j hj => (hDout2 j hj).trans (hDout1 j hj)
  have hspan_floor2 : BlockSubspaceSpan st_floor.b st2.b pos s_orig :=
    hspan_floor.trans (by simpa only [Nat.add_sub_cancel_left] using (hspan1 (pos + s_orig) (by omega) hstop_orig).trans (hspan2 (pos + s_orig) (by omega) hstop_orig))
  have hceil_blk_weak : ∀ t < s_len, caBSq st0 pos t ≤ (2 : ℝ) ^ (925 : Nat) := fun t ht =>
    (hceil_blk t ht).trans (mul_le_of_le_one_left (by positivity) (by norm_num))
  obtain ⟨uP, stP, cyP, vals3, st3, cP, huP_pc, huP_28, huP_29, huP_30, hreal3, hview3, hbdry3, hconst3,
    hred3, hspan3, hgd3, hlat3, hDout3, hDP_inv, huP_sp, huP_fr, hfpP, hstP, hcyP⟩ :=
    w14_dp_loop_at hw hkp hp hn (by omega) hs172 hstop (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
      (by omega) hbeta45 hsp1 (by omega) (fun _ _ _ _ => le_rfl) hChild1 hChild2
      hslTramp hslNest hslUnpkR hslPackR hslSvp hslHkz hslTop hslLib hslEucl
      st0 st_floor st2 vals2 uA s_orig hs_orig hstop_orig
      hbdry hceil_blk_weak hceil_out hspan_ref2 hD_ref2 hbdry_floor hfloor_orig hspan_floor2
      huA_pc huA_28 huA_29
      ((hfpA.1 2 (by simp)).trans ((hfpL.1 2 (by simp)).trans hslot2))
      ((hfpA.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans ((hfpL.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hctrlN))
      huA_sp ((huA_fr 0 (by decide) (by decide) (by decide)).trans ((huL_fr 0 (by decide)).trans hfr_pos))
      ((huA_fr 1 (by decide) (by decide) (by decide)).trans ((huL_fr 1 (by decide)).trans hfr_s))
      ((huA_fr 4 (by decide) (by decide) (by decide)).trans ((huL_fr 4 (by decide)).trans hfr_m))
      hreal2 hview2 hbdry2 hconst2 hred2 hlov2 (hpot2 m (by omega))
      ((hfpL.trans hfpA').ceValid (by omega) hce)
      (huA_30.trans (huL_30.trans ((hr5 .x30 (by decide)).trans ((hr4 .x30 (by decide)).trans ((hr3 .x30 (by decide)).trans ((hr2 .x30 (by decide)).trans ((hr1 .x30 (by decide) (by decide) (by decide)).trans hx30)))))))
  have hfpP' : W14DPPreserved heap1 (sp - 1) uA uP := by
    first | exact hfpP | exact W14DPPreserved.of_framePreserved hfpP
  have hdrop3_9_8 := w14_dp_drop3_of_exitInv hs131 hs172 hstop hbdry3 hDP_inv
  have hx30_uP : uP.getReg .x30 = s0.getReg .x30 := by
    rw [huP_30, huA_30, huL_30, hr5 .x30 (by decide), hr4 .x30 (by decide), hr3 .x30 (by decide),
      hr2 .x30 (by decide), hr1 .x30 (by decide) (by decide) (by decide)]
  refine ⟨uP, _, _, vals3, st3,
    (((guardedRuns_to_cps ((((rFr0.thenDo r26).thenDo r27).thenDo r28).thenDo r29)).trans cL).trans cA).trans cP,
    huP_pc, huP_28, huP_29, hx30_uP, hreal3, hview3, hbdry3, hconst3, hred3,
    fun bound hb1' hb2' => ((hspan1 bound hb1' hb2').trans (hspan2 bound hb1' hb2')).trans (hspan3 bound hb1' hb2'),
    hgd3.trans (hgd2.trans hgd1),
    fun v => (hlat3 v).trans ((hlat2 v).trans (hlat1 v)),
    fun j hj => (hDout3 j hj).trans ((hDout2 j hj).trans (hDout1 j hj)),
    hDP_inv, hdrop3_9_8, huP_sp,
    fun f hf h6 h7 => (huP_fr f hf h7).trans ((huA_fr f hf h6 h7).trans (huL_fr f hf)),
    (hfpL.trans hfpA').trans hfpP',
    w14DP2_to183_le hs131 hbeta172 hstL hstA hstP,
    w14DP2_to183_le hs131 hbeta172 hcyL hcyA hcyP⟩

/-- **Prologue Part B (`base + 183 → base + 205`)**: FP128 prep (`9 * 2^17 ≤ 2^80`) + load `s_eff`/`s_len` into `d4`! -/
private theorem w14_dp_from20_prep_at {maxDim S a b p k n pos s_len sp : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hs131 : 131 ≤ s_len) (hs172 : s_len ≤ 172) (hstop : pos + s_len ≤ n)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2)
    (hslTop : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTopDP) (w14SolveBlockTopDPCode (w14EntryBase cfg1) 130 25))
    (st3 : Core.State n n) (vals3 : Heap) (uP : State) (retPC : Word)
    (huP_pc : uP.pc = pcAt (w14EntryBase cfg1 + w14OffTopDP + 183))
    (huP_28 : uP.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (huP_29 : uP.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (huP_sp : uP.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (huP_fr0 : uP.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 0) = BitVec.ofNat 64 pos)
    (huP_fr1 : uP.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 1) = BitVec.ofNat 64 s_len)
    (huP_fr3 : uP.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 3) = BitVec.ofNat 64 130)
    (huP_fr8 : uP.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 8) = retPC)
    (hreal3 : Realizes uP (w6Heap cfg1 p k a b) vals3)
    (hview3 : Controller64.NativeView (project vals3) st3)
    (hbdry3 : TargetBounds.Boundary st3)
    (hred3 : PrefixSizeReduced st3.b (pos + s_len))
    (hce3 : W6CEValid uP (w6Heap cfg1 p k a b) s_len)
    (hdrop3_9_8 : ∀ a' b', a' ≤ b' → b' < s_len → caBSq st3 pos a' ≤ (9 : ℝ) * (2 : ℝ) ^ (17 : Int) * caBSq st3 pos b') :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    ∃ (uPr d4 : State) (stP2 cyP2 : Nat) (R0 : ℝ) (s_eff : Nat),
      Cps (w6Image cfg1) (some regs1) uP d4 stP2 cyP2 ∧
      d4.pc = pcAt (w14EntryBase cfg1 + w14OffTopDP + 205) ∧
      d4.mem = uPr.mem ∧
      d4.getReg .x10 = BitVec.ofNat 64 s_eff ∧
      d4.getReg .x6 = BitVec.ofNat 64 s_len ∧
      d4.getReg .x5 = signExtend12 (2 : BitVec 12) ∧
      d4.getReg .x4 = w6StackAddr heap1 (sp - 1) 0 ∧
      d4.getReg .x2 = BitVec.ofNat 64 (sp - 1) ∧
      d4.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      d4.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      d4.getReg .x30 = uP.getReg .x30 ∧
      1 ≤ s_eff ∧ ∃ (hse_le : s_eff ≤ s_len),
      0 < R0 ∧
      ((1 - (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s_eff : Rat) : ℝ) *
        (((D st3 ⟨pos + s_eff, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_eff : ℝ)) ≤ R0) ∧
      (∀ q (hq1 : 1 ≤ q) (hqs : q ≤ s_len),
        R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 q : Rat) : ℝ) *
          (((D st3 ⟨pos + q, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (q : ℝ))) ∧
      (2 ≤ s_eff → caBSq st3 pos (s_eff - 1) ≤ 2 * R0) ∧
      (∀ r < s_eff,
        let w := uPr.getMem (w6BAddr heap1 r)
        w ≠ 0#64 ∧ 2 ^ 63 ≤ ((w >>> 8) <<< 8).toNat ∧
        (1 - (2 : ℝ) ^ (-54 : Int)) * (caBSq st3 pos r / R0) ≤ unpackB56Val w ∧
        unpackB56Val w ≤ (1 + (2 : ℝ) ^ (-54 : Int)) * (caBSq st3 pos r / R0)) ∧
      (∀ i' j', i' < j' → j' < s_eff →
        let lo := uPr.getMem (w6MuAddr heap1 i' j' 0)
        let hi := uPr.getMem (w6MuAddr heap1 i' j' 1)
        |HermiteSVP.W6.AluFast.s128 hi lo| ≤ 2 ^ 125 + 4 ∧
        |((HermiteSVP.W6.AluFast.s128 hi lo : ℝ) / (2 : ℝ) ^ (126 : Int)) - caMu st3 pos j' i'| ≤ 5 * (2 : ℝ) ^ (-127 : Int)) ∧
      Realizes uPr heap1 vals3 ∧
      W14DPPreserved heap1 (sp - 1) uP uPr ∧
      uPr.getMem (w6CtrlAddr heap1 CTRL_SP) = BitVec.ofNat 64 sp ∧
      uPr.getMem (w6CtrlAddr heap1 CTRL_CUR_POS) = BitVec.ofNat 64 pos ∧
      uPr.getMem (w6CtrlAddr heap1 CTRL_S_EFF) = BitVec.ofNat 64 s_eff ∧
      uPr.getMem (w6CtrlAddr heap1 CTRL_CUR_IS_TOP) = 1#64 ∧
      uPr.getMem (w6StackAddr heap1 (sp - 1) 0) = BitVec.ofNat 64 pos ∧
      uPr.getMem (w6StackAddr heap1 (sp - 1) 1) = BitVec.ofNat 64 s_len ∧
      uPr.getMem (w6StackAddr heap1 (sp - 1) 3) = BitVec.ofNat 64 130 ∧
      uPr.getMem (w6StackAddr heap1 (sp - 1) 8) = retPC ∧
      stP2 ≤ W6_C_PREP + 30 ∧
      cyP2 ≤ W6_C_PREP + 30 := by
  intro heap1 regs1
  let base := w14EntryBase cfg1 + w14OffTopDP
  have hs := hw.hs1
  have hb40 : base < 2 ^ 40 := by have := hs.entry_lt_2p20; unfold base w14OffTopDP; omega
  have hsp_lt := (hs.layout_facts hkp hp).2.2.2.1
  have hheap_hi : heap1 + 297267280648 ≤ 2 ^ 64 := by
    have h1 := hw.w14_space_lt hkp hp; have h2 := w14TotalScratchBytes_val; have h3 : heap1 = w6Heap cfg1 p k a b := rfl; omega
  have hslot_lt : ∀ sl, sl < 64 → heap1 + 8 * sl < 2 ^ 64 := fun sl hsl => by clear * - hheap_hi hsl; omega
  have hstk : ∀ off, off < W6_STACK_OFF + (sp - 1) * W6_FRAME_WORDS * 8 → off < 1024 := fun off h => by
    have h1 : W6_STACK_OFF = 512 := rfl; have h2 : W6_FRAME_WORDS = 16 := rfl; rw [h2] at h; clear * - h h1 hsp2; omega
  have hstk2 : ∀ f < 16, W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8 < W6_LOGD_OFF := fun f hf => by
    have h1 : W6_STACK_OFF = 512 := rfl; have h2 : W6_FRAME_WORDS = 16 := rfl; have h3 : W6_LOGD_OFF = 1280 := rfl; rw [h2]; clear * - hf h1 h3 hsp2; omega
  have hlt64_c : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → heap1 + W6_BASE_OFF + off < 2 ^ 64 := fun off hoff => by
    have h2 : W6_BASE_OFF + off < w14TotalScratchBytes := by
      unfold w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF CA_BASE_OFF W6_BASE_OFF CA_GUARD_BYTES; omega
    have h3 := w14TotalScratchBytes_val; clear * - hheap_hi h2 h3; omega
  have hfr_ok : ∀ f < 16, W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8 + 8 ≤ W6_EXTRA_BYTES ∧
      (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8) % 8 = 0 := fun f hf =>
    dp_stack_off_ok (sp1 := sp - 1) (field := f) (by omega) hf
  have hfst : ∀ idx (hidx : idx < 225) (h1 : idx ≠ 1) (h13 : idx ≠ 13) (h29 : idx ≠ 29) (h44 : idx ≠ 44)
      (h66 : idx ≠ 66) (h76 : idx ≠ 76) (h100 : idx ≠ 100) (h134 : idx ≠ 134) (h148 : idx ≠ 148)
      (h160 : idx ≠ 160) (h171 : idx ≠ 171) (h181 : idx ≠ 181) (h195 : idx ≠ 195) (h207 : idx ≠ 207)
      (h216 : idx ≠ 216) (h221 : idx ≠ 221) (h223 : idx ≠ 223) (h224 : idx ≠ 224) (st : State),
      st.pc = pcAt (base + idx) →
      fetch (w6Image cfg1) st = some ((w14SolveBlockTopDPCode 0 0 0)[idx]'(by rw [w14SolveBlockTopDPCode_length]; omega)) := by
    intro idx hidx h1 h13 h29 h44 h66 h76 h100 h134 h148 h160 h171 h181 h195 h207 h216 h221 h223 h224 st hst
    have h := fetch_of_slice hslTop (k := idx) (by rw [w14SolveBlockTopDPCode_length]; omega) hst
    rwa [dp_static_idx_eq (w14EntryBase cfg1) 130 25 idx hidx h1 h13 h29 h44 h66 h76 h100 h134 h148 h160 h171 h181 h195 h207 h216 h221 h223 h224] at h
  have hfa : ∀ idx (hidx : idx < 225) (h1 : idx ≠ 1) (h13 : idx ≠ 13) (h29 : idx ≠ 29) (h44 : idx ≠ 44)
      (h66 : idx ≠ 66) (h76 : idx ≠ 76) (h100 : idx ≠ 100) (h134 : idx ≠ 134) (h148 : idx ≠ 148)
      (h160 : idx ≠ 160) (h171 : idx ≠ 171) (h181 : idx ≠ 181) (h195 : idx ≠ 195) (h207 : idx ≠ 207)
      (h216 : idx ≠ 216) (h221 : idx ≠ 221) (h223 : idx ≠ 223) (h224 : idx ≠ 224),
      fetchAt (w6Image cfg1) (pcAt (base + idx)) = some ((w14SolveBlockTopDPCode 0 0 0)[idx]'(by rw [w14SolveBlockTopDPCode_length]; omega)) :=
    fun idx hidx h1 h13 h29 h44 h66 h76 h100 h134 h148 h160 h171 h181 h195 h207 h216 h221 h223 h224 =>
      hfst idx hidx h1 h13 h29 h44 h66 h76 h100 h134 h148 h160 h171 h181 h195 h207 h216 h221 h223 h224 { uP with pc := pcAt (base + idx) } rfl
  -- `183..195`: load `pos, s_len`, store `CTRL_CUR_POS, CTRL_CUR_S, CTRL_CUR_IS_TOP = 1`, call `w6_fp128_prep_at`
  obtain ⟨q1, rFrP, hq1_pc, hq1_mem, _, hx4_q1, hrq1⟩ :=
    w14_dp_load_frame_x4_at hw hkp hp hsp1 (by omega) (idx := base + 183)
      (hfa 183 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hfa 184 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hfa 185 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hfa 186 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hfa 187 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hfa 188 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      huP_pc huP_28 huP_sp
  obtain ⟨q2, r189, hq2_pc, hq2_mem, hx5_q2, hrq2⟩ := step_ld_buf_ex (regions := regs1)
    (hfst 189 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) q1 (by simpa only [Nat.add_assoc] using hq1_pc))
    (by simpa only [Nat.add_assoc] using hq1_pc) (dp_ctrl_buf hw hkp hp _ (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2 false) (i := 0) (by decide)
    (by rw [hx4_q1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨q3, r190, hq3_pc, hq3_mem, hx6_q3, hrq3⟩ := step_ld_buf_ex (regions := regs1)
    (hfst 190 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) q2 (by simpa only [Nat.add_assoc] using hq2_pc))
    (by simpa only [Nat.add_assoc] using hq2_pc) (dp_ctrl_buf hw hkp hp _ (hfr_ok 1 (by decide)).1 (hfr_ok 1 (by decide)).2 false) (i := 0) (by decide)
    (by rw [hrq2 .x4 (by decide), hx4_q1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (off := 8) (by decide)).trans (congrArg (BitVec.ofNat 64) ?_); rw [show W6_FRAME_WORDS = 16 from rfl]; omega) (by decide)
  have hx28_q3 : q3.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) :=
    (hrq3 .x28 (by decide)).trans ((hrq2 .x28 (by decide)).trans ((hrq1 .x28 (by decide) (by decide) (by decide)).trans huP_28))
  obtain ⟨q4, r191, hq4_pc, hwq4, hfq4, hrq4⟩ := step_sd_buf_ex (regions := regs1)
    (hfst 191 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) q3 (by simpa only [Nat.add_assoc] using hq3_pc))
    (by simpa only [Nat.add_assoc] using hq3_pc) (dp_ctrl_buf hw hkp hp 64 (by decide) (by decide) true) (i := 0) (by decide)
    (by rw [hx28_q3, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨q5, r192, hq5_pc, hwq5, hfq5, hrq5⟩ := step_sd_buf_ex (regions := regs1)
    (hfst 192 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) q4 (by simpa only [Nat.add_assoc] using hq4_pc))
    (by simpa only [Nat.add_assoc] using hq4_pc) (dp_ctrl_buf hw hkp hp 72 (by decide) (by decide) true) (i := 0) (by decide)
    (by rw [hrq4 .x28, hx28_q3, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨q6, r193, hq6_pc, hq6_mem, hx7_q6, hrq6⟩ := step_li12_ex (regions := regs1)
    (hfst 193 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) q5 (by simpa only [Nat.add_assoc] using hq5_pc))
    (by simpa only [Nat.add_assoc] using hq5_pc) (by decide)
  obtain ⟨q7, r194, hq7_pc, hwq7, hfq7, hrq7⟩ := step_sd_buf_ex (regions := regs1)
    (hfst 194 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) q6 (by simpa only [Nat.add_assoc] using hq6_pc))
    (by simpa only [Nat.add_assoc] using hq6_pc) (dp_ctrl_buf hw hkp hp 88 (by decide) (by decide) true) (i := 0) (by decide)
    (by rw [hrq6 .x28 (by decide), hrq5 .x28, hrq4 .x28, hx28_q3, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
  have hf195 : fetch (w6Image cfg1) q7 = some (w14JalAbs .x1 (w14EntryBase cfg1 + 3611) LBL_fn_fp128_prep) := by
    have h := fetch_of_slice hslTop (k := 195) (by rw [w14SolveBlockTopDPCode_length]; decide) (hq7_pc.trans (congrArg pcAt (by unfold base w14OffTopDP; omega)))
    rwa [dp_slot_195 (w14EntryBase cfg1) 130 25] at h
  have hq7_pc' : q7.pc = pcAt (w14EntryBase cfg1 + 3611) := by
    rw [show base + 183 + 6 + 1 + 1 + 1 + 1 + 1 + 1 = w14EntryBase cfg1 + 3611 by unfold base w14OffTopDP; omega] at hq7_pc; exact hq7_pc
  obtain ⟨q8, r195, hq8_pc, hq8_mem, hx1_q8, hrq8⟩ := step_jal_ex (regions := regs1) hf195 hq7_pc'
    (w14JalAbs_target (w14EntryBase cfg1 + 3611) LBL_fn_fp128_prep (by have := hs.entry_lt_2p20; omega) (by unfold LBL_fn_fp128_prep; decide)) (by decide)
  have hmq8 : ∀ a, a < 2 ^ 64 → a ≠ heap1 + W6_BASE_OFF + 64 → a ≠ heap1 + W6_BASE_OFF + 72 → a ≠ heap1 + W6_BASE_OFF + 88 →
      rdW q8 a = rdW uP a := fun a ha h64 h72 h88 => by
    rw [show rdW q8 a = rdW q7 a by unfold rdW MachineState.getMem; rw [hq8_mem],
        hfq7 a ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h88),
        show rdW q6 a = rdW q5 a by unfold rdW MachineState.getMem; rw [hq6_mem],
        hfq5 a ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h72),
        hfq4 a ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h64)]
    unfold rdW MachineState.getMem; rw [hq3_mem, hq2_mem, hq1_mem]
  have hreal_q8 : Realizes q8 heap1 vals3 := by
    intro cell hpl; have hhold := hreal3 cell hpl
    have hfr : CellHeap64.Frame uP q8 heap1 cell := fun idx hidx => by
      have hlt : (cell.wordAddress heap1 idx).toNat < heap1 + CellLayout64.scratchBytes := dp_wordAddress_lt hpl hidx (hs.layout_facts hkp hp).2.2.2.2
      have hsb : CellLayout64.scratchBytes = 297132359760 := rfl
      have h1 := hmq8 _ (cell.wordAddress heap1 idx).isLt (by unfold W6_BASE_OFF; omega) (by unfold W6_BASE_OFF; omega) (by unfold W6_BASE_OFF; omega)
      unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
    exact ⟨CellHeap64.Frame.valid hfr hhold.1, (CellHeap64.Frame.value hfr hhold.1).trans hhold.2⟩
  have hD_val3 : ∀ q (hqs : q ≤ s_len), vals3 (CellLayout64.Cell.mk .determinant (pos + q)) = (D st3 ⟨pos + q, by omega⟩ : Int) := fun q hq => by
    have hv := hview3.determinant ⟨pos + q, by omega⟩; simpa only [project, Initializer64.Cell.toLayout, D] using hv
  have hD_val3z : vals3 (CellLayout64.Cell.mk .determinant pos) = (D st3 ⟨pos, by omega⟩ : Int) := hD_val3 0 (Nat.zero_le _)
  have hDf3_pos : ∀ q (hqs : q ≤ s_len), (0 : ℝ) < ((D st3 ⟨pos + q, by omega⟩ : Int) : ℝ) := fun q hq => by
    exact_mod_cast (hbdry3.determinant ⟨pos + q, by omega⟩).1
  have hret196 : pcAt (w14EntryBase cfg1 + 3611 + 1) = pcAt (base + 196) := by refine congrArg pcAt ?_; unfold base w14OffTopDP; omega
  have hce_q8 : W6CEValid q8 heap1 s_len := fun r hr1 hr2 => by
    have hok : W6_CE_OFF + r * 8 + 8 ≤ W6_EXTRA_BYTES := by have := w6_extra_bytes_val; have : W6_CE_OFF = 9480 := rfl; omega
    have h1 := hmq8 _ (hlt64_c _ hok) (by have : W6_CE_OFF = 9480 := rfl; omega) (by have : W6_CE_OFF = 9480 := rfl; omega) (by have : W6_CE_OFF = 9480 := rfl; omega)
    unfold rdW at h1; exact h1.trans (hce3 r hr1 hr2)
  have hq8_pos : q8.getMem (w6CtrlAddr heap1 CTRL_CUR_POS) = BitVec.ofNat 64 pos := by
    rw [w6CtrlAddr_eq]; change rdW q8 (heap1 + W6_BASE_OFF + 64) = _
    rw [show rdW q8 _ = rdW q7 _ by unfold rdW MachineState.getMem; rw [hq8_mem],
        hfq7 _ (hlt64_c 64 (by decide)) (by omega),
        show rdW q6 _ = rdW q5 _ by unfold rdW MachineState.getMem; rw [hq6_mem],
        hfq5 _ (hlt64_c 64 (by decide)) (by omega),
        show heap1 + W6_BASE_OFF + 64 = heap1 + W6_BASE_OFF + 64 + 8 * 0 by omega, hwq4,
        hrq3 .x5 (by decide), hx5_q2, Nat.mul_zero, Nat.add_zero]
    have h1 : rdW q1 (heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 0) * 8)) = uP.getMem (w6StackAddr heap1 (sp - 1) 0) := by
      unfold rdW MachineState.getMem; rw [hq1_mem, dp_stack_addr_eq]
    rw [h1, huP_fr0]
  have hq8_s : q8.getMem (w6CtrlAddr heap1 CTRL_CUR_S) = BitVec.ofNat 64 s_len := by
    rw [w6CtrlAddr_eq]; change rdW q8 (heap1 + W6_BASE_OFF + 72) = _
    rw [show rdW q8 _ = rdW q7 _ by unfold rdW MachineState.getMem; rw [hq8_mem],
        hfq7 _ (hlt64_c 72 (by decide)) (by omega),
        show rdW q6 _ = rdW q5 _ by unfold rdW MachineState.getMem; rw [hq6_mem],
        show heap1 + W6_BASE_OFF + 72 = heap1 + W6_BASE_OFF + 72 + 8 * 0 by omega, hwq5,
        hrq4 .x6, hx6_q3, Nat.mul_zero, Nat.add_zero]
    have h1 : rdW q2 (heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 1) * 8)) = uP.getMem (w6StackAddr heap1 (sp - 1) 1) := by
      unfold rdW MachineState.getMem; rw [hq2_mem, hq1_mem, dp_stack_addr_eq]
    rw [h1, huP_fr1]
  have hq8_top : q8.getMem (w6CtrlAddr heap1 CTRL_CUR_IS_TOP) = 1#64 := by
    rw [w6CtrlAddr_eq]; change rdW q8 (heap1 + W6_BASE_OFF + 88) = _
    rw [show rdW q8 _ = rdW q7 _ by unfold rdW MachineState.getMem; rw [hq8_mem],
        show heap1 + W6_BASE_OFF + 88 = heap1 + W6_BASE_OFF + 88 + 8 * 0 by omega, hwq7, hx7_q6]; decide
  obtain ⟨uPr, stPr, cyPr, R_man, R_exp, s_eff, cPr, huPr_pc, huPr_28, huPr_29, huPr_30, hfwPr,
    _, _, huPr_se, hse1, hse_le, hRm, _, hC_spec, _, _, hlast_2R, hB_pr, hM_pr, hstPr, hcyPr⟩ :=
    w6_fp128_prep_at hs hkp hp pos s_len (by omega) (by omega) (by omega) true vals3
      (fun r hr => by rw [hD_val3 r hr]; exact (hbdry3.determinant ⟨pos + r, by omega⟩).1)
      (fun a' b' h1 h2 => by
        rw [show pos + a' + 1 = pos + (a' + 1) by omega, show pos + b' + 1 = pos + (b' + 1) by omega,
          hD_val3 (a' + 1) (by omega), hD_val3 a' (by omega), hD_val3 (b' + 1) (by omega), hD_val3 b' (by omega)]
        have hd := hdrop3_9_8 a' b' h1 h2
        simp only [caBSq, dif_pos (by omega : pos + a' + 1 ≤ n), dif_pos (by omega : pos + b' + 1 ≤ n)] at hd
        have h9 : (9 : ℝ) * (2 : ℝ) ^ (17 : Int) ≤ (2 : ℝ) ^ (80 : Int) := by norm_num
        have hnn : 0 ≤ ((D st3 ⟨pos + b' + 1, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos + b', by omega⟩ : Int) : ℝ) :=
          div_nonneg (hDf3_pos (b' + 1) (by omega)).le (hDf3_pos b' (by omega)).le
        exact hd.trans (mul_le_mul_of_nonneg_right h9 hnn))
      (w14_dp_sr3_of_red hstop hview3 hbdry3 hred3)
      q8 (pcAt (base + 196)) hq8_pc (by rw [hx1_q8, hret196]) (dp_pc_even (base + 196) (by omega))
      ((hrq8 .x28 (by decide)).trans ((hrq7 .x28).trans ((hrq6 .x28 (by decide)).trans ((hrq5 .x28).trans ((hrq4 .x28).trans hx28_q3)))))
      ((hrq8 .x29 (by decide)).trans ((hrq7 .x29).trans ((hrq6 .x29 (by decide)).trans ((hrq5 .x29).trans ((hrq4 .x29).trans ((hrq3 .x29 (by decide)).trans ((hrq2 .x29 (by decide)).trans ((hrq1 .x29 (by decide) (by decide) (by decide)).trans huP_29))))))))
      hreal_q8 hce_q8 hq8_pos hq8_s hq8_top
  let R0 : ℝ := HermiteSVP.W6.AluFast.f64Val R_man R_exp
  have hR0_pos : 0 < R0 := by
    unfold R0 HermiteSVP.W6.AluFast.f64Val
    have : (0 : ℝ) < (R_man.toNat : ℝ) := by exact_mod_cast (show 0 < R_man.toNat by omega)
    positivity
  obtain ⟨⟨r_best, hrb1, hrb_le, hrb_eq, hR0_lo, _⟩, hR0_all⟩ := hC_spec
  beta_reduce at hR0_lo hR0_all
  have hse_eq_rb : s_eff = r_best := hrb_eq rfl
  have hfp_q8 : W6FramePreserved heap1 (sp - 1) uP q8 :=
    ⟨fun sl hsl => by
      have hsl64 : sl < 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; omega
      have hne : ∀ idx, idx ∈ ([64, 72, 88] : List Nat) → (slotAddress heap1 sl).toNat ≠ heap1 + W6_BASE_OFF + idx := fun idx _ => by
        have : (slotAddress heap1 sl).toNat = heap1 + 8 * sl := by
          unfold slotAddress; rw [bv64_toNat_eq (hslot_lt sl hsl64)]
        have : W6_BASE_OFF = 297132359760 := rfl; omega
      have h1 := hmq8 _ (slotAddress heap1 sl).isLt (hne 64 (by simp)) (hne 72 (by simp)) (hne 88 (by simp))
      unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1,
     fun off hoff hal hcat => by
      have hne : off ≠ 64 ∧ off ≠ 72 ∧ off ≠ 88 := by
        rcases hcat with h1 | ⟨h2a, _⟩ | ⟨h3a, _⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl|rfl|rfl|rfl|rfl <;> decide
        · omega
        · have : W6_CE_OFF = 9480 := rfl; omega
      have h1 := hmq8 _ (hlt64_c off hoff) (by omega) (by omega) (by omega); unfold rdW at h1; exact h1⟩
  have hfp_pr : W6FramePreserved heap1 (sp - 1) q8 uPr :=
    ⟨fun sl hsl => hfwPr.read_slot (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; rcases hsl with rfl|rfl|rfl <;> decide) hsp_lt,
     fun off h1 h2 h3 => hfwPr.read_w6 h1 h2 (w14_dp_not_prepWrites off (by
       rcases h3 with h3 | ⟨h3a, h3b⟩ | h3
       · exact Or.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h3 ⊢; rcases h3 with h|h|h|h|h <;> simp [h])
       · exact Or.inr (Or.inl ⟨h3a, lt_of_lt_of_le (hstk _ h3b) (by decide)⟩)
       · exact Or.inr (Or.inr h3))) hsp_lt⟩
  have huPr_sp : uPr.getMem (w6CtrlAddr heap1 CTRL_SP) = BitVec.ofNat 64 sp :=
    (hfwPr.read_ctrl (by decide) (w14_dp_not_prepWrites _ (Or.inl (by simp))) hsp_lt).trans (by
      rw [w6CtrlAddr_eq]; change rdW q8 (heap1 + W6_BASE_OFF + 40) = _; rw [hmq8 _ (hlt64_c 40 (by decide)) (by clear * -; omega) (by clear * -; omega) (by clear * -; omega)]; exact huP_sp)
  have huPr_fr : ∀ f < 16, uPr.getMem (w6StackAddr heap1 (sp - 1) f) = uP.getMem (w6StackAddr heap1 (sp - 1) f) := fun f hf => by
    have h1 : uPr.getMem (w6StackAddr heap1 (sp - 1) f) = q8.getMem (w6StackAddr heap1 (sp - 1) f) :=
      hfwPr.read_w6 (hfr_ok f hf).1 (hfr_ok f hf).2 (w14_dp_not_prepWrites _ (Or.inr (Or.inl ⟨by have : W6_STACK_OFF = 512 := rfl; omega, hstk2 f hf⟩))) hsp_lt
    have h2 : q8.getMem (w6StackAddr heap1 (sp - 1) f) = uP.getMem (w6StackAddr heap1 (sp - 1) f) := by
      rw [dp_stack_addr_eq]; change rdW q8 _ = _; rw [hmq8 _ (hlt64_c _ (hfr_ok f hf).1) (by have : W6_STACK_OFF = 512 := rfl; clear * - this; omega) (by have : W6_STACK_OFF = 512 := rfl; clear * - this; omega) (by have : W6_STACK_OFF = 512 := rfl; clear * - this; omega)]
    exact h1.trans h2
  -- `196..204`: load `s_eff`, frame ptr `x4`, `s_len`, `x5 := 2`
  obtain ⟨d1, r196, hd1_pc, hd1_mem, hx10_d1, hrd1⟩ := step_ld_buf_ex (regions := regs1)
    (hfst 196 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) uPr huPr_pc)
    huPr_pc (dp_ctrl_buf hw hkp hp 184 (by decide) (by decide) false) (i := 0) (by decide)
    (by rw [huPr_28, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨d2, rFrD, hd2_pc, hd2_mem, hx2_d2, hx4_d2, hrd2⟩ :=
    w14_dp_load_frame_x4_at hw hkp hp hsp1 (by omega) (idx := base + 197)
      (hfa 197 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hfa 198 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hfa 199 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hfa 200 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hfa 201 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hfa 202 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by simpa only [Nat.add_assoc] using hd1_pc) ((hrd1 .x28 (by decide)).trans huPr_28)
      (by unfold MachineState.getMem; rw [hd1_mem]; exact huPr_sp)
  obtain ⟨d3, r203, hd3_pc, hd3_mem, hx6_d3, hrd3⟩ := step_ld_buf_ex (regions := regs1)
    (hfst 203 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) d2 (by simpa only [Nat.add_assoc] using hd2_pc))
    (by simpa only [Nat.add_assoc] using hd2_pc) (dp_ctrl_buf hw hkp hp _ (hfr_ok 1 (by decide)).1 (hfr_ok 1 (by decide)).2 false) (i := 0) (by decide)
    (by rw [hx4_d2, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (off := 8) (by decide)).trans (congrArg (BitVec.ofNat 64) ?_); rw [show W6_FRAME_WORDS = 16 from rfl]; omega) (by decide)
  obtain ⟨d4, r204, hd4_pc, hd4_mem, hx5_d4, hrd4⟩ := step_li12_ex (regions := regs1)
    (hfst 204 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) d3 (by simpa only [Nat.add_assoc] using hd3_pc))
    (by simpa only [Nat.add_assoc] using hd3_pc) (by decide)
  have hprep_le : 4800 * s_len * s_len + 40000 * s_len + 600 ≤ W6_C_PREP := by
    unfold W6_C_PREP; nlinarith only [hs172]
  have hx30_d4 : d4.getReg .x30 = uP.getReg .x30 := by
    rw [hrd4 .x30 (by decide), hrd3 .x30 (by decide), hrd2 .x30 (by decide) (by decide) (by decide),
      hrd1 .x30 (by decide), huPr_30, hrq8 .x30 (by decide), hrq7 .x30, hrq6 .x30 (by decide),
      hrq5 .x30, hrq4 .x30, hrq3 .x30 (by decide), hrq2 .x30 (by decide), hrq1 .x30 (by decide) (by decide) (by decide)]
  refine ⟨uPr, d4, _, _, R0, s_eff,
    ((guardedRuns_to_cps (((((((rFrP.thenDo r189).thenDo r190).thenDo r191).thenDo r192).thenDo r193).thenDo r194).thenDo r195)).trans cPr).trans
      (guardedRuns_to_cps (((r196.thenDo rFrD).thenDo r203).thenDo r204)),
    by simpa only [Nat.add_assoc, base] using hd4_pc,
    hd4_mem.trans (hd3_mem.trans (hd2_mem.trans hd1_mem)),
    by rw [hrd4 .x10 (by decide), hrd3 .x10 (by decide), hrd2 .x10 (by decide) (by decide) (by decide), hx10_d1, Nat.mul_zero, Nat.add_zero]
       unfold rdW; rw [← show w6CtrlAddr heap1 CTRL_S_EFF = BitVec.ofNat 64 (heap1 + W6_BASE_OFF + 184) by rw [w6CtrlAddr_eq]; rfl]; exact huPr_se,
    by rw [hrd4 .x6 (by decide), hx6_d3, Nat.mul_zero, Nat.add_zero]
       unfold rdW MachineState.getMem; rw [hd2_mem, hd1_mem]; exact (huPr_fr 1 (by decide)).trans huP_fr1,
    hx5_d4,
    (hrd4 .x4 (by decide)).trans ((hrd3 .x4 (by decide)).trans hx4_d2),
    (hrd4 .x2 (by decide)).trans ((hrd3 .x2 (by decide)).trans hx2_d2),
    (hrd4 .x28 (by decide)).trans ((hrd3 .x28 (by decide)).trans ((hrd2 .x28 (by decide) (by decide) (by decide)).trans ((hrd1 .x28 (by decide)).trans huPr_28))),
    (hrd4 .x29 (by decide)).trans ((hrd3 .x29 (by decide)).trans ((hrd2 .x29 (by decide) (by decide) (by decide)).trans ((hrd1 .x29 (by decide)).trans huPr_29))),
    hx30_d4, hse1, ⟨hse_le, hR0_pos,
    by rw [← hse_eq_rb, hD_val3 s_eff hse_le, hD_val3z] at hR0_lo; simpa only [mul_assoc] using hR0_lo,
    fun q hq1 hqs => by have h := hR0_all q hq1 hqs; rw [hD_val3 q hqs, hD_val3z] at h; simpa only [mul_assoc] using h,
    fun h2 => by
      have h := hlast_2R h2
      rw [show pos + s_eff - 1 = pos + (s_eff - 1) by omega, hD_val3 s_eff hse_le, hD_val3 (s_eff - 1) (by omega)] at h
      simp only [caBSq, show pos + (s_eff - 1) + 1 = pos + s_eff by omega, dif_pos (by omega : pos + s_eff ≤ n)]; exact h,
    fun r hr => by
      have h := hB_pr r hr
      have hb_eq : (vals3 (CellLayout64.Cell.mk .determinant (pos + r + 1)) : ℝ) / (vals3 (CellLayout64.Cell.mk .determinant (pos + r)) : ℝ) = caBSq st3 pos r := by
        rw [show pos + r + 1 = pos + (r + 1) by omega, hD_val3 (r + 1) (by omega), hD_val3 r (by omega)]
        simp only [caBSq, dif_pos (by omega : pos + r + 1 ≤ n), show pos + (r + 1) = pos + r + 1 by omega]
      rw [hb_eq] at h
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans (mul_le_mul_of_nonneg_right (by norm_num : (1 + (2 : ℝ) ^ (-158 : Int)) ≤ 1 + (2 : ℝ) ^ (-54 : Int))
        (div_nonneg (by simp only [caBSq, dif_pos (by omega : pos + r + 1 ≤ n)]; exact div_nonneg (hDf3_pos (r + 1) (by omega)).le (hDf3_pos r (by omega)).le) hR0_pos.le))⟩,
    fun i' j' hij hj => by
      have h := hM_pr i' j' hij hj
      have hmu_eq : (vals3 (CellLayout64.Cell.mk .nu (1024 * (pos + j') + (pos + i'))) : ℝ) /
          (vals3 (CellLayout64.Cell.mk .determinant (pos + i' + 1)) : ℝ) = caMu st3 pos j' i' := by
        have hbr : ((Nu st3 ⟨pos + j', by omega⟩ ⟨pos + i', by omega⟩ : Int) : Rat) =
            ((D st3 ⟨pos + i' + 1, by omega⟩ : Int) : Rat) *
            Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st3.b) ⟨pos + j', by omega⟩ ⟨pos + i', by omega⟩ :=
          HexLLLTheory.lllState_ν_eq_coeffs st3 hbdry3.valid (pos + j') (pos + i') (by omega) (by omega) (by omega)
        have hnu : vals3 (CellLayout64.Cell.mk .nu (1024 * (pos + j') + (pos + i'))) = Nu st3 ⟨pos + j', by omega⟩ ⟨pos + i', by omega⟩ := by
          have hv := hview3.coefficient ⟨pos + j', by omega⟩ ⟨pos + i', by omega⟩ (by dsimp; omega); simpa only [project, Initializer64.Cell.toLayout, CellStaging64.nu, Nu] using hv
        have hDi : vals3 (CellLayout64.Cell.mk .determinant (pos + i' + 1)) = (D st3 ⟨pos + i' + 1, by omega⟩ : Int) := hD_val3 (i' + 1) (by omega)
        have hbrR := congrArg (Rat.cast (K := ℝ)) hbr; simp only [Rat.cast_mul, Rat.cast_intCast] at hbrR
        rw [hnu, hDi, hbrR, mul_div_cancel_left₀ _ (show ((D st3 ⟨pos + i' + 1, by omega⟩ : Int) : ℝ) ≠ 0 from (hDf3_pos (i' + 1) (by omega)).ne')]
        simp only [caMu, dif_pos (by omega : pos + j' < n), dif_pos (by omega : pos + i' < n)]
      rw [hmu_eq] at h; exact h,
    hfwPr.realizes hreal_q8 hsp_lt,
    (W14DPPreserved.of_framePreserved hfp_q8).trans (W14DPPreserved.of_framePreserved hfp_pr),
    huPr_sp,
    (hfwPr.read_ctrl (by decide) (w14_dp_not_prepWrites _ (Or.inl (by simp))) hsp_lt).trans hq8_pos,
    huPr_se,
    (hfwPr.read_ctrl (by decide) (w14_dp_not_prepWrites _ (Or.inl (by simp))) hsp_lt).trans hq8_top,
    (huPr_fr 0 (by decide)).trans huP_fr0,
    (huPr_fr 1 (by decide)).trans huP_fr1,
    (huPr_fr 3 (by decide)).trans huP_fr3,
    (huPr_fr 8 (by decide)).trans huP_fr8,
    by omega, by omega⟩⟩

/-- Pure-math Hermite bound for Case 1 (`s_eff = 1`). -/
private theorem w14_dp_from20_case1_hbd1 {n pos s_len : Nat} {st3 : Core.State n n} {R0 : ℝ}
    (hs131 : 131 ≤ s_len) (hs172 : s_len ≤ 172) (hstop : pos + s_len ≤ n)
    (hbdry3 : TargetBounds.Boundary st3)
    (hR0_lo1 : (1 - (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 1 : Rat) : ℝ) *
      (((D st3 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (1 : ℝ)) ≤ R0)
    (hR0_hi_s : R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s_len : Rat) : ℝ) *
      (((D st3 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ))) :
    ((D st3 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ) ≤
      enumTopFactor 172 * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s_len *
      ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s_len : Rat) : ℝ) *
      (((D st3 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ)) := by
  have hratio_ge1 : (1 : ℝ) ≤ (1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int)) := by norm_num
  have h1m : (0 : ℝ) < 1 - (2 : ℝ) ^ (-47 : Int) := by norm_num
  have hg1 : ((gammaBarRatCE180 1 : Rat) : ℝ) = 1 := by
    unfold gammaBarRatCE180; rw [show gammaBarCENum180 1 = 100000 by decide]; norm_num
  rw [hg1, mul_one, div_one, Real.rpow_one] at hR0_lo1
  have hle := hR0_lo1.trans hR0_hi_s
  have h4097_pos : (0 : ℝ) < ((4097 : ℝ) / 4096) ^ 2 := by positivity
  have h1 : ((D st3 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ) ≤
      ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) *
      ((gammaBarRatCE180 s_len : Rat) : ℝ) *
      (((D st3 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ)) := by
    have h2 : (1 - (2 : ℝ) ^ (-47 : Int)) * (((D st3 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ≤
        (1 + (2 : ℝ) ^ (-47 : Int)) * (((gammaBarRatCE180 s_len : Rat) : ℝ) *
          (((D st3 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ))) := by
      nlinarith only [hle, h4097_pos]
    rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀' h1m]; linarith only [h2]
  have hpow : (1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int)) ≤
      enumTopFactor 172 * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s_len * ((4097 : ℝ) / 4096) ^ 2 := by
    have hp1 : ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ (1 : Nat) ≤
        ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s_len :=
      pow_le_pow_right₀ hratio_ge1 (by omega)
    rw [pow_one] at hp1
    have het : (1 : ℝ) ≤ enumTopFactor 172 := by unfold enumTopFactor; rw [if_pos le_rfl]; norm_num
    have h4 : (1 : ℝ) ≤ ((4097 : ℝ) / 4096) ^ 2 := by norm_num
    nlinarith only [hp1, het, h4, hratio_ge1]
  have hDpos : ∀ q (hq : q ≤ s_len), (0 : ℝ) < ((D st3 ⟨pos + q, by omega⟩ : Int) : ℝ) := fun q hq => by
    exact_mod_cast (hbdry3.determinant ⟨pos + q, by omega⟩).1
  have hgb_nn : 0 ≤ ((gammaBarRatCE180 s_len : Rat) : ℝ) *
      (((D st3 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ)) :=
    mul_nonneg (gammaBarRatCE180_pos_real (by omega) (by omega)).le
      (Real.rpow_pos_of_pos (div_pos (hDpos s_len le_rfl) (hDpos 0 (Nat.zero_le _))) _).le
  calc ((D st3 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)
      ≤ ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) *
        (((gammaBarRatCE180 s_len : Rat) : ℝ) * (((D st3 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ))) := by
        linarith only [h1]
    _ ≤ (enumTopFactor 172 * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s_len * ((4097 : ℝ) / 4096) ^ 2) *
        (((gammaBarRatCE180 s_len : Rat) : ℝ) * (((D st3 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ))) :=
        mul_le_mul_of_nonneg_right hpow hgb_nn
    _ = _ := by simp only [mul_assoc]

/-- **Case 1 (`s_eff = 1`)**: `205 → 221 → LBL_w6_sb_ret (6538) → retPC`! -/
private theorem w14_dp_from20_case1_at {maxDim S a b p k n pos s_len sp s_eff : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hs131 : 131 ≤ s_len) (hs172 : s_len ≤ 172) (hstop : pos + s_len ≤ n)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2)
    (hse1 : 1 ≤ s_eff) (hse_lt2 : s_eff < 2)
    (hslTop : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTopDP) (w14SolveBlockTopDPCode (w14EntryBase cfg1) 130 25))
    (st3 : Core.State n n) (vals3 : Heap) (uPr d4 : State) (retPC : Word) (R0 : ℝ)
    (hd4_pc : d4.pc = pcAt (w14EntryBase cfg1 + w14OffTopDP + 205))
    (hmd4 : d4.mem = uPr.mem)
    (hx10_d4 : d4.getReg .x10 = BitVec.ofNat 64 s_eff)
    (hx5_d4 : d4.getReg .x5 = signExtend12 (2 : BitVec 12))
    (hx28_d4 : d4.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx29_d4 : d4.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (huPr_sp : uPr.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (huPr_fr8 : uPr.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 8) = retPC)
    (hret_even : retPC &&& ~~~1#64 = retPC)
    (hreal_uPr : Realizes uPr (w6Heap cfg1 p k a b) vals3)
    (hbdry3 : TargetBounds.Boundary st3)
    (hR0_lo : (1 - (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s_eff : Rat) : ℝ) *
      (((D st3 ⟨pos + s_eff, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_eff : ℝ)) ≤ R0)
    (hR0_hi_s : R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s_len : Rat) : ℝ) *
      (((D st3 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ))) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    ∃ t st1 cy1,
      Cps (w6Image cfg1) (some regs1) d4 t st1 cy1 ∧
      t.pc = retPC ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      t.getReg .x30 = d4.getReg .x30 ∧
      Realizes t heap1 vals3 ∧
      ((D st3 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ) ≤
        enumTopFactor 172 * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s_len *
        ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s_len : Rat) : ℝ) *
        (((D st3 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ)) ∧
      t.getMem (w6CtrlAddr heap1 CTRL_SP) = BitVec.ofNat 64 (sp - 1) ∧
      W14DPPreserved heap1 (sp - 1) uPr t ∧
      st1 ≤ 20 ∧ cy1 ≤ 20 := by
  intro heap1 regs1
  let base := w14EntryBase cfg1 + w14OffTopDP
  have hs := hw.hs1
  have hb40 : base < 2 ^ 40 := by have := hs.entry_lt_2p20; unfold base w14OffTopDP; omega
  have hsp_lt := (hs.layout_facts hkp hp).2.2.2.1
  have hse_eq1 : s_eff = 1 := by omega
  have hf205 : fetch (w6Image cfg1) d4 = some ((w14SolveBlockTopDPCode 0 0 0)[205]'(by rw [w14SolveBlockTopDPCode_length]; decide)) := by
    have h := fetch_of_slice hslTop (k := 205) (by rw [w14SolveBlockTopDPCode_length]; decide) hd4_pc
    rwa [dp_static_idx_eq (w14EntryBase cfg1) 130 25 205 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at h
  obtain ⟨d5, r205, hd5_pc, hd5_mem, hrd5⟩ := step_blt_taken_ex (regions := regs1) hf205 hd4_pc
    (by rw [hx10_d4, hx5_d4, show signExtend12 (2 : BitVec 12) = BitVec.ofNat 64 2 from signExtend12_ofNat_lt (by decide),
            bv64_toInt_small (a := s_eff) (by clear * - hse_lt2; omega), bv64_toInt_small (a := 2) (by decide)]; clear * - hse_lt2; omega)
    (dp_pcAt_br base hb40 (by decide) (by decide))
  have hf221 : fetch (w6Image cfg1) d5 = some (w14JalAbs .x0 (w14EntryBase cfg1 + 3637) LBL_w6_sb_ret) := by
    have h := fetch_of_slice hslTop (k := 221) (by rw [w14SolveBlockTopDPCode_length]; decide) hd5_pc
    rwa [dp_slot_221 (w14EntryBase cfg1) 130 25] at h
  have hd5_pc' : d5.pc = pcAt (w14EntryBase cfg1 + 3637) := by
    rw [show base + 221 = w14EntryBase cfg1 + 3637 by unfold base w14OffTopDP; omega] at hd5_pc; exact hd5_pc
  obtain ⟨d6, r221, hd6_pc, hd6_mem, hrd6⟩ := step_j_ex (regions := regs1) hf221 hd5_pc'
    (w14JalAbs_target (w14EntryBase cfg1 + 3637) LBL_w6_sb_ret (by have := hs.entry_lt_2p20; omega) (by unfold LBL_w6_sb_ret; decide))
  have hmd6 : d6.mem = uPr.mem := hd6_mem.trans (hd5_mem.trans hmd4)
  obtain ⟨t, cRet, ht_pc, ht_28, ht_29, ht_30, hfwR, ht_sp⟩ :=
    w6_sb_ret_at hs hkp hp hsp1 (by omega) d6 retPC hd6_pc
      ((hrd6 .x28).trans ((hrd5 .x28).trans hx28_d4))
      (by unfold MachineState.getMem; rw [hmd6]; exact huPr_sp)
      (by unfold MachineState.getMem; rw [hmd6]; exact huPr_fr8) hret_even
  have hfw_tot : W6OnlyWrites heap1 uPr t (fun off => off = CTRL_SP * 8) :=
    (W6OnlyWrites.of_mem_eq hmd6).trans hfwR
  have hfp_ret : W6FramePreserved heap1 (sp - 1) uPr t :=
    ⟨fun sl hsl => hfw_tot.read_slot (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; rcases hsl with rfl|rfl|rfl <;> decide) hsp_lt,
     fun off h1 h2 h3 => hfw_tot.read_w6 h1 h2 (by
       rcases h3 with h3 | ⟨h3a, _⟩ | ⟨h3a, _⟩
       · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
         rcases h3 with rfl|rfl|rfl|rfl|rfl <;> (try simp only [CTRL_SP, CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE]) <;> omega
       · unfold CTRL_SP; omega
       · have : W6_CE_OFF = 9480 := rfl; unfold CTRL_SP; omega) hsp_lt⟩
  subst hse_eq1
  refine ⟨t, _, _, (guardedRuns_to_cps (r205.thenDo r221)).trans cRet, ht_pc,
    ht_28.trans ((hrd6 .x28).trans ((hrd5 .x28).trans hx28_d4)),
    ht_29.trans ((hrd6 .x29).trans ((hrd5 .x29).trans hx29_d4)),
    ht_30.trans ((hrd6 .x30).trans (hrd5 .x30)),
    hfw_tot.realizes hreal_uPr hsp_lt,
    w14_dp_from20_case1_hbd1 hs131 hs172 hstop hbdry3 (by simpa only [Nat.cast_one] using hR0_lo) hR0_hi_s,
    ht_sp, W14DPPreserved.of_framePreserved hfp_ret, by omega, by omega⟩

/-- Pure-math Hermite bound for Case 2 (`s_eff = s_len`). -/
private theorem w14_dp_from20_case2_hbd2 {n pos s_len : Nat} {st3 stOut : Core.State n n} {R0 : ℝ}
    (hs131 : 131 ≤ s_len) (hs172 : s_len ≤ 172) (hstop : pos + s_len ≤ n)
    (hbdry3 : TargetBounds.Boundary st3)
    (ht_Dout : ∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stOut j = D st3 j)
    (ht_top : ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) ≤ enumTopFactor s_len * R0)
    (hR0_hi_s : R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s_len : Rat) : ℝ) *
      (((D st3 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ))) :
    ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) ≤
      enumTopFactor 172 * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s_len *
      ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s_len : Rat) : ℝ) *
      (((D stOut ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ)) := by
  have hratio_ge1 : (1 : ℝ) ≤ (1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int)) := by norm_num
  have hDf3_pos : ∀ q (hq : q ≤ s_len), (0 : ℝ) < ((D st3 ⟨pos + q, by omega⟩ : Int) : ℝ) := fun q hq => by
    exact_mod_cast (hbdry3.determinant ⟨pos + q, by omega⟩).1
  rw [ht_Dout ⟨pos + s_len, by omega⟩ (Or.inr le_rfl), ht_Dout ⟨pos, by omega⟩ (Or.inl le_rfl)]
  have het : enumTopFactor s_len = enumTopFactor 172 := by unfold enumTopFactor; rw [if_pos hs172, if_pos le_rfl]
  have h1 : 1 + (2 : ℝ) ^ (-47 : Int) ≤ ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s_len := by
    have h1a : 1 + (2 : ℝ) ^ (-47 : Int) ≤ (1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int)) := by norm_num
    have hp := pow_le_pow_right₀ hratio_ge1 (show 1 ≤ s_len by omega)
    rw [pow_one] at hp; exact h1a.trans hp
  have hnn : 0 ≤ ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s_len : Rat) : ℝ) *
      (((D st3 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ)) :=
    mul_nonneg (mul_nonneg (by positivity) (gammaBarRatCE180_pos_real (by omega) (by omega)).le)
      (Real.rpow_pos_of_pos (div_pos (hDf3_pos s_len le_rfl) (hDf3_pos 0 (Nat.zero_le _))) _).le
  have hs1 : ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ) ≤
      enumTopFactor 172 * ((1 + (2 : ℝ) ^ (-47 : Int)) * (((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s_len : Rat) : ℝ) *
        (((D st3 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ)))) := by
    rw [ht_Dout ⟨pos, by omega⟩ (Or.inl le_rfl)] at ht_top
    rw [het] at ht_top
    exact ht_top.trans (mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using hR0_hi_s) (enumTopFactor_pos 172).le)
  have hs2 := hs1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hnn) (enumTopFactor_pos 172).le)
  simpa only [mul_assoc] using hs2

/-- **Case 2 (`s_eff = s_len`)**: `206 → 222` (`frame[3] := 0`) `→ 223 → 6454` (`w14_dp_after_prep_top_at`) → `retPC`! -/
private theorem w14_dp_from20_case2_at {maxDim S a b p k n pos s_len sp : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hs131 : 131 ≤ s_len) (hs172 : s_len ≤ 172) (hstop : pos + s_len ≤ n)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2)
    (hslTop : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTopDP) (w14SolveBlockTopDPCode (w14EntryBase cfg1) 130 25))
    (st3 : Core.State n n) (vals3 : Heap) (uPr d5 : State) (retPC : Word) (R0 : ℝ)
    (hd5_pc : d5.pc = pcAt (w14EntryBase cfg1 + w14OffTopDP + 206))
    (hmd5 : d5.mem = uPr.mem)
    (hx10_d5 : d5.getReg .x10 = BitVec.ofNat 64 s_len)
    (hx6_d5 : d5.getReg .x6 = BitVec.ofNat 64 s_len)
    (hx4_d5 : d5.getReg .x4 = w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 0)
    (hx28_d5 : d5.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx29_d5 : d5.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hslot2_uPr : uPr.getMem (slotAddress (w6Heap cfg1 p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN_uPr : uPr.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (huPr_pos : uPr.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_CUR_POS) = BitVec.ofNat 64 pos)
    (huPr_se : uPr.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_S_EFF) = BitVec.ofNat 64 s_len)
    (huPr_top : uPr.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_CUR_IS_TOP) = 1#64)
    (huPr_sp : uPr.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (huPr_fr8 : uPr.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 8) = retPC)
    (hret_even : retPC &&& ~~~1#64 = retPC)
    (hreal_uPr : Realizes uPr (w6Heap cfg1 p k a b) vals3)
    (hview3 : Controller64.NativeView (project vals3) st3)
    (hbdry3 : TargetBounds.Boundary st3)
    (hconst3 : CellLovasz64.Constants vals3)
    (hred3 : PrefixSizeReduced st3.b (pos + s_len))
    (hDP_inv : W14DPExitInv st3 pos s_len (s_len - 130))
    (hdrop3_9_8 : ∀ a' b', a' ≤ b' → b' < s_len → caBSq st3 pos a' ≤ (9 : ℝ) * (2 : ℝ) ^ (17 : Int) * caBSq st3 pos b')
    (hR0_pos : 0 < R0)
    (hR0_lo : (1 - (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s_len : Rat) : ℝ) *
      (((D st3 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ)) ≤ R0)
    (hR0_all : ∀ q (hq1 : 1 ≤ q) (hqs : q ≤ s_len),
      R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 q : Rat) : ℝ) *
        (((D st3 ⟨pos + q, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (q : ℝ)))
    (hlast_2R : caBSq st3 pos (s_len - 1) ≤ 2 * R0)
    (hB_uPr : ∀ r < s_len,
      let w := uPr.getMem (w6BAddr (w6Heap cfg1 p k a b) r)
      w ≠ 0#64 ∧ 2 ^ 63 ≤ ((w >>> 8) <<< 8).toNat ∧
      (1 - (2 : ℝ) ^ (-54 : Int)) * (caBSq st3 pos r / R0) ≤ unpackB56Val w ∧
      unpackB56Val w ≤ (1 + (2 : ℝ) ^ (-54 : Int)) * (caBSq st3 pos r / R0))
    (hM_uPr : ∀ i' j', i' < j' → j' < s_len →
      let lo := uPr.getMem (w6MuAddr (w6Heap cfg1 p k a b) i' j' 0)
      let hi := uPr.getMem (w6MuAddr (w6Heap cfg1 p k a b) i' j' 1)
      |HermiteSVP.W6.AluFast.s128 hi lo| ≤ 2 ^ 125 + 4 ∧
      |((HermiteSVP.W6.AluFast.s128 hi lo : ℝ) / (2 : ℝ) ^ (126 : Int)) - caMu st3 pos j' i'| ≤ 5 * (2 : ℝ) ^ (-127 : Int)) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    ∃ t stE cyE valsOut stOut,
      Cps (w6Image cfg1) (some regs1) d5 t stE cyE ∧
      t.pc = retPC ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      t.getReg .x30 = d5.getReg .x30 ∧
      Realizes t heap1 valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      PrefixSizeReduced stOut.b (pos + 2) ∧
      (∀ bound (hb1' : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan st3.b stOut.b pos (bound - pos)) ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st3.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st3.b v) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stOut j = D st3 j) ∧
      ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) ≤
        enumTopFactor 172 * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s_len *
        ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s_len : Rat) : ℝ) *
        (((D stOut ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ)) ∧
      t.getMem (w6CtrlAddr heap1 CTRL_SP) = BitVec.ofNat 64 (sp - 1) ∧
      W14DPPreserved heap1 (sp - 1) uPr t ∧
      stE ≤ w14DPTopEnumCap s_len + W6_C_EUCLID + 3010 ∧
      cyE ≤ w14DPTopEnumCap s_len + W6_C_EUCLID + 3010 := by
  intro heap1 regs1
  let base := w14EntryBase cfg1 + w14OffTopDP
  let m := s_len - 130
  have hs := hw.hs1
  have hb40 : base < 2 ^ 40 := by have := hs.entry_lt_2p20; unfold base w14OffTopDP; omega
  have hheap_hi : heap1 + 297267280648 ≤ 2 ^ 64 := by
    have h1 := hw.w14_space_lt hkp hp; have h2 := w14TotalScratchBytes_val; have h3 : heap1 = w6Heap cfg1 p k a b := rfl; omega
  have hslot_lt : ∀ sl, sl < 64 → heap1 + 8 * sl < 2 ^ 64 := fun sl hsl => by clear * - hheap_hi hsl; omega
  have hstk2 : ∀ f < 16, W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8 < W6_LOGD_OFF := fun f hf => by
    have h1 : W6_STACK_OFF = 512 := rfl; have h2 : W6_FRAME_WORDS = 16 := rfl; have h3 : W6_LOGD_OFF = 1280 := rfl; rw [h2]; clear * - hf h1 h3 hsp2; omega
  have hlt64_c : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → heap1 + W6_BASE_OFF + off < 2 ^ 64 := fun off hoff => by
    have h2 : W6_BASE_OFF + off < w14TotalScratchBytes := by
      unfold w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF CA_BASE_OFF W6_BASE_OFF CA_GUARD_BYTES; omega
    have h3 := w14TotalScratchBytes_val; clear * - hheap_hi h2 h3; omega
  have hfr_ok : ∀ f < 16, W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8 + 8 ≤ W6_EXTRA_BYTES ∧
      (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8) % 8 = 0 := fun f hf =>
    dp_stack_off_ok (sp1 := sp - 1) (field := f) (by omega) hf
  have hfst : ∀ idx (hidx : idx < 225) (h1 : idx ≠ 1) (h13 : idx ≠ 13) (h29 : idx ≠ 29) (h44 : idx ≠ 44)
      (h66 : idx ≠ 66) (h76 : idx ≠ 76) (h100 : idx ≠ 100) (h134 : idx ≠ 134) (h148 : idx ≠ 148)
      (h160 : idx ≠ 160) (h171 : idx ≠ 171) (h181 : idx ≠ 181) (h195 : idx ≠ 195) (h207 : idx ≠ 207)
      (h216 : idx ≠ 216) (h221 : idx ≠ 221) (h223 : idx ≠ 223) (h224 : idx ≠ 224) (st : State),
      st.pc = pcAt (base + idx) →
      fetch (w6Image cfg1) st = some ((w14SolveBlockTopDPCode 0 0 0)[idx]'(by rw [w14SolveBlockTopDPCode_length]; omega)) := by
    intro idx hidx h1 h13 h29 h44 h66 h76 h100 h134 h148 h160 h171 h181 h195 h207 h216 h221 h223 h224 st hst
    have h := fetch_of_slice hslTop (k := idx) (by rw [w14SolveBlockTopDPCode_length]; omega) hst
    rwa [dp_static_idx_eq (w14EntryBase cfg1) 130 25 idx hidx h1 h13 h29 h44 h66 h76 h100 h134 h148 h160 h171 h181 h195 h207 h216 h221 h223 h224] at h
  obtain ⟨d6, r206, hd6_pc, hd6_mem, hrd6⟩ := step_bge_taken_ex (regions := regs1)
    (hfst 206 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) d5 hd5_pc)
    hd5_pc
    (by rw [hx10_d5, hx6_d5])
    (dp_pcAt_br base hb40 (by decide) (by decide))
  obtain ⟨d7, r222, hd7_pc, hwd7, hfd7, hrd7⟩ := step_sd_buf_ex (regions := regs1)
    (hfst 222 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) d6 hd6_pc)
    hd6_pc (dp_ctrl_buf hw hkp hp _ (hfr_ok 3 (by decide)).1 (hfr_ok 3 (by decide)).2 true) (i := 0) (by decide)
    (by rw [hrd6 .x4, hx4_d5, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (off := 24) (by decide)).trans (congrArg (BitVec.ofNat 64) ?_); rw [show W6_FRAME_WORDS = 16 from rfl]; omega)
  have hf223 : fetch (w6Image cfg1) d7 = some (w14JalAbs .x0 (w14EntryBase cfg1 + 3639) LBL_w6_sb_after_prep_top) := by
    have h := fetch_of_slice hslTop (k := 223) (by rw [w14SolveBlockTopDPCode_length]; decide) (hd7_pc.trans (congrArg pcAt (by unfold base w14OffTopDP; omega)))
    rwa [dp_slot_223 (w14EntryBase cfg1) 130 25] at h
  have hd7_pc' : d7.pc = pcAt (w14EntryBase cfg1 + 3639) := by
    rw [show base + 222 + 1 = w14EntryBase cfg1 + 3639 by unfold base w14OffTopDP; omega] at hd7_pc; exact hd7_pc
  obtain ⟨d8, r223, hd8_pc, hd8_mem, hrd8⟩ := step_j_ex (regions := regs1) hf223 hd7_pc'
    (w14JalAbs_target (w14EntryBase cfg1 + 3639) LBL_w6_sb_after_prep_top (by have := hs.entry_lt_2p20; omega) (by unfold LBL_w6_sb_after_prep_top; decide))
  have hmd8 : ∀ a, a < 2 ^ 64 → a ≠ heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 3) * 8) →
      rdW d8 a = rdW uPr a := fun a ha hne => by
    rw [show rdW d8 a = rdW d7 a by unfold rdW MachineState.getMem; rw [hd8_mem],
        hfd7 a ha (by simpa only [Nat.mul_zero, Nat.add_zero] using hne)]
    unfold rdW MachineState.getMem; rw [hd6_mem, hmd5]
  -- Build `W14DpHkzHyp` + DW5 caps via `w14_dp_build_hyp` + `w14_dp_top_dw5_bound`!
  let Df3 (q : Nat) : ℝ := if hq : pos + q ≤ n then ((D st3 ⟨pos + q, by omega⟩ : Int) : ℝ) else 1
  have hDf3_eq : ∀ q (hqs : q ≤ s_len), Df3 q = ((D st3 ⟨pos + q, by omega⟩ : Int) : ℝ) := fun q hq => by
    dsimp only [Df3]; rw [dif_pos (by omega)]
  have hDf3_pos : ∀ q (hqs : q ≤ s_len), (0 : ℝ) < ((D st3 ⟨pos + q, by omega⟩ : Int) : ℝ) := fun q hq => by
    exact_mod_cast (hbdry3.determinant ⟨pos + q, by omega⟩).1
  obtain ⟨hyp, hlgsHi⟩ := w14_dp_build_hyp (s := s_len) (m := m) (splitUQ24 := ((gsIterUQ24 s_len 130 25).getD m 0 : Int))
    (D := Df3) (R0 := R0) (by omega) (by omega) (by omega) (by omega) hR0_pos
    (fun q hq => by rw [hDf3_eq q hq]; exact hDf3_pos q hq)
    (by rw [hDf3_eq s_len le_rfl, hDf3_eq 0 (Nat.zero_le _)]; simpa only [Nat.add_zero, mul_assoc] using hR0_lo)
    (fun q hq1 hqs => by
      rw [hDf3_eq q hqs, hDf3_eq 0 (Nat.zero_le _)]
      simpa only [Nat.add_zero, mul_assoc] using hR0_all q hq1 hqs)
    hDP_inv.1 hDP_inv.2.1 hDP_inv.2.2.1 hDP_inv.2.2.2.1 hDP_inv.2.2.2.2.1 hDP_inv.2.2.2.2.2
  obtain ⟨caps, hdw, hcy_caps⟩ := w14_dp_top_dw5_bound hs131 (by omega) hyp
    (by simpa only [w14TopEps, enumEpsTopNat, EPS_TOP_172, if_pos hs172] using hlgsHi)
  have hDf3_bsq : ∀ u < s_len, Df3 (u + 1) / Df3 u = caBSq st3 pos u := fun u hu => by
    rw [hDf3_eq (u + 1) (by omega), hDf3_eq u (by omega)]
    simp only [caBSq, dif_pos (by omega : pos + u + 1 ≤ n), show pos + (u + 1) = pos + u + 1 by omega]
  have hdw' := hdw.congr hDf3_bsq
  have hreal_d8 : Realizes d8 heap1 vals3 := by
    intro cell hpl; have hhold := hreal_uPr cell hpl
    have hfr : CellHeap64.Frame uPr d8 heap1 cell := fun idx hidx => by
      have hlt : (cell.wordAddress heap1 idx).toNat < heap1 + CellLayout64.scratchBytes := dp_wordAddress_lt hpl hidx (hs.layout_facts hkp hp).2.2.2.2
      have hsb : CellLayout64.scratchBytes = 297132359760 := rfl
      have h1 := hmd8 _ (cell.wordAddress heap1 idx).isLt (by unfold W6_BASE_OFF; omega)
      unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
    exact ⟨CellHeap64.Frame.valid hfr hhold.1, (CellHeap64.Frame.value hfr hhold.1).trans hhold.2⟩
  have hfp_d8 : W6FramePreserved heap1 (sp - 1) uPr d8 :=
    ⟨fun sl hsl => by
      have hsl64 : sl < 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; omega
      have hne : (slotAddress heap1 sl).toNat ≠ heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 3) * 8) := by
        have : (slotAddress heap1 sl).toNat = heap1 + 8 * sl := by
          unfold slotAddress; rw [bv64_toNat_eq (hslot_lt sl hsl64)]
        have : W6_BASE_OFF = 297132359760 := rfl; omega
      have h1 := hmd8 _ (slotAddress heap1 sl).isLt hne; unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1,
     fun off hoff hal hcat => by
      have hne : off ≠ W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 3) * 8 := by
        have : W6_STACK_OFF = 512 := rfl; have : W6_FRAME_WORDS = 16 := rfl; have : W6_CE_OFF = 9480 := rfl
        rcases hcat with h1 | ⟨_, h2b⟩ | ⟨h3a, _⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl|rfl|rfl|rfl|rfl <;> (try simp only [CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE]) <;> omega
        · omega
        · have h2 := hstk2 3 (by decide); have : W6_LOGD_OFF = 1280 := rfl; omega
      have h1 := hmd8 _ (hlt64_c off hoff) (by clear * - hne; omega); unfold rdW at h1; exact h1⟩
  have hd8_ctrl : ∀ c, c * 8 + 8 ≤ W6_EXTRA_BYTES → c * 8 < 512 →
      d8.getMem (w6CtrlAddr heap1 c) = uPr.getMem (w6CtrlAddr heap1 c) := fun c h1 h2 => by
    rw [w6CtrlAddr_eq]; change rdW d8 (heap1 + W6_BASE_OFF + c * 8) = rdW uPr (heap1 + W6_BASE_OFF + c * 8)
    rw [hmd8 _ (hlt64_c _ h1) (by have h3 : W6_STACK_OFF = 512 := rfl; clear * - h2 h3; omega)]
  obtain ⟨t, stE, cyE, valsOut, stOut, cE, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
    ht_red, ht_span, ht_det, ht_lat, ht_Dout, ht_top, ht_sp, ht_fp, hstE, hcyE⟩ :=
    w14_dp_after_prep_top_at hw hkp hp hn hs131 hs172 hstop hsp1 (by omega) st3 vals3 d8 retPC R0 hR0_pos
      hd8_pc ((hrd8 .x28).trans ((hrd7 .x28).trans ((hrd6 .x28).trans hx28_d5)))
      ((hrd8 .x29).trans ((hrd7 .x29).trans ((hrd6 .x29).trans hx29_d5)))
      ((hfp_d8.1 2 (by simp)).trans hslot2_uPr)
      ((hfp_d8.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hctrlN_uPr)
      ((hd8_ctrl CTRL_CUR_POS (by decide) (by decide)).trans huPr_pos)
      ((hd8_ctrl CTRL_S_EFF (by decide) (by decide)).trans huPr_se)
      ((hd8_ctrl CTRL_CUR_IS_TOP (by decide) (by decide)).trans huPr_top)
      ((hd8_ctrl CTRL_SP (by decide) (by decide)).trans huPr_sp)
      (by rw [dp_stack_addr_eq]; change rdW d8 _ = _; rw [show rdW d8 _ = rdW d7 _ by unfold rdW MachineState.getMem; rw [hd8_mem],
          show heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 3) * 8) = heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 3) * 8) + 8 * 0 by omega, hwd7, Compressor.Common.getReg_x0])
      (by rw [dp_stack_addr_eq]; change rdW d8 _ = _; rw [hmd8 _ (hlt64_c _ (hfr_ok 8 (by decide)).1) (by have : W6_STACK_OFF = 512 := rfl; have : W6_FRAME_WORDS = 16 := rfl; clear * - this; omega)]; exact huPr_fr8)
      hret_even hreal_d8 hview3 hbdry3 hconst3 hred3 hdrop3_9_8 hR0_lo hlast_2R
      (fun r hr => by
        have hok : W6_B_OFF + r * 8 + 8 ≤ W6_EXTRA_BYTES := by have h1 := w6_extra_bytes_val; have h2 : W6_B_OFF = 10928 := rfl; clear * - h1 h2 hr hs172; omega
        have hmem : d8.getMem (w6BAddr heap1 r) = uPr.getMem (w6BAddr heap1 r) := by
          unfold w6BAddr w6Addr; change rdW d8 _ = _; rw [hmd8 _ (hlt64_c _ hok) (by have h1 : W6_B_OFF = 10928 := rfl; have h2 : W6_STACK_OFF = 512 := rfl; have h3 := hstk2 3 (by decide); have h4 : W6_LOGD_OFF = 1280 := rfl; clear * - h1 h2 h3 h4; omega)]
        dsimp only; rw [hmem]; exact hB_uPr r hr)
      (fun i' j' hij hj => by
        have hok0 : W6_MU_OFF + ((i' * 192 + j') * 2 + 0) * 8 + 8 ≤ W6_EXTRA_BYTES := by have h1 := w6_extra_bytes_val; have h2 : W6_MU_OFF = 12464 := rfl; clear * - h1 h2 hij hj hs172; omega
        have hok1 : W6_MU_OFF + ((i' * 192 + j') * 2 + 1) * 8 + 8 ≤ W6_EXTRA_BYTES := by have h1 := w6_extra_bytes_val; have h2 : W6_MU_OFF = 12464 := rfl; clear * - h1 h2 hij hj hs172; omega
        have hm0 : d8.getMem (w6MuAddr heap1 i' j' 0) = uPr.getMem (w6MuAddr heap1 i' j' 0) := by
          unfold w6MuAddr w6Addr; change rdW d8 _ = _; rw [hmd8 _ (hlt64_c _ hok0) (by have h1 : W6_MU_OFF = 12464 := rfl; have h2 : W6_STACK_OFF = 512 := rfl; have h3 := hstk2 3 (by decide); have h4 : W6_LOGD_OFF = 1280 := rfl; clear * - h1 h2 h3 h4; omega)]
        have hm1 : d8.getMem (w6MuAddr heap1 i' j' 1) = uPr.getMem (w6MuAddr heap1 i' j' 1) := by
          unfold w6MuAddr w6Addr; change rdW d8 _ = _; rw [hmd8 _ (hlt64_c _ hok1) (by have h1 : W6_MU_OFF = 12464 := rfl; have h2 : W6_STACK_OFF = 512 := rfl; have h3 := hstk2 3 (by decide); have h4 : W6_LOGD_OFF = 1280 := rfl; clear * - h1 h2 h3 h4; omega)]
        dsimp only; rw [hm0, hm1]; exact hM_uPr i' j' hij hj)
      caps.toFn
      (dp_enum_card_of_dw5_top (fun u hu => by simp only [caBSq, dif_pos (by omega : pos + u + 1 ≤ n)]; exact div_pos (hDf3_pos (u + 1) (by omega)) (hDf3_pos u (by omega))) hR0_pos hdw')
      hcy_caps
  refine ⟨t, _, _, valsOut, stOut,
    (guardedRuns_to_cps ((r206.thenDo r222).thenDo r223)).trans cE,
    ht_pc, ht_28, ht_29, ht_30.trans ((hrd8 .x30).trans ((hrd7 .x30).trans (hrd6 .x30))),
    ht_real, ht_view, ht_bdry, ht_const, ht_red.mono (by omega),
    ht_span, ht_det, ht_lat, ht_Dout,
    w14_dp_from20_case2_hbd2 hs131 hs172 hstop hbdry3 ht_Dout ht_top (hR0_all s_len (by omega) le_rfl),
    ht_sp, (W14DPPreserved.of_framePreserved hfp_d8).trans ht_fp,
    by clear * - hstE; omega, by clear * - hcyE; omega⟩

/-! === BEGIN SPLICE: Cases 3 & 4 Standalone Lemmas for `w14_dp_from20_at` === -/

private theorem w14_dp_from20_case3_hbd3 {n pos s_len s_eff : Nat} {st3 stOut : Core.State n n} {R0 : ℝ}
    (hs131 : 131 ≤ s_len) (hs172 : s_len ≤ 172) (hstop : pos + s_len ≤ n)
    (hse2 : 2 ≤ s_eff) (hse130 : s_eff ≤ 130) (hse_lt : s_eff < s_len)
    (hbdry3 : TargetBounds.Boundary st3) (ht_bdry : TargetBounds.Boundary stOut)
    (ht_Dout : ∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_eff ≤ j.1) → D stOut j = D st3 j)
    (ht_svp : W6ApproxSVP stOut pos s_eff)
    (hR0_lo : (1 - (2 : ℝ) ^ (-47 : Int)) * (((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s_eff : Rat) : ℝ) *
      (((D st3 ⟨pos + s_eff, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_eff : ℝ))) ≤ R0)
    (hR0_hi_s : R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * (((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s_len : Rat) : ℝ) *
      (((D st3 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ)))) :
    ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) ≤
      enumTopFactor 172 * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s_len *
      ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s_len : Rat) : ℝ) *
      (((D stOut ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ)) := by
  have hDf3_pos : ∀ q (hqs : q ≤ s_len), (0 : ℝ) < ((D st3 ⟨pos + q, by omega⟩ : Int) : ℝ) := fun q hq => by
    exact_mod_cast (hbdry3.determinant ⟨pos + q, by omega⟩).1
  have hratio_ge1 : (1 : ℝ) ≤ (1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int)) := by norm_num
  have hce_ex := w6_hermite_short_exists (s := s_eff)
    (D := fun q => if hq : q ≤ s_eff then ((D stOut ⟨pos + q, by omega⟩ : Int) : ℝ) else 1)
    (μ := fun j i => if hj : j < s_eff then if hi : i < s_eff then
      ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs stOut.b) ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ : Rat) : ℝ) else 0 else 0)
    hse2 (by omega)
    (fun q hq => by simp only [hq, ↓reduceDIte]; exact_mod_cast (ht_bdry.determinant ⟨pos + q, by omega⟩).1)
    (fun i hi => by simp only [hi, ↓reduceDIte, Hex.GramSchmidt.Int.coeffs_diag, Rat.cast_one])
  obtain ⟨v0, hv0_nz, hv0_le⟩ := hce_ex
  have hsvp_v := ht_svp (by omega) (fun u => v0 u.1) (by obtain ⟨r, hr, hnz⟩ := hv0_nz; exact ⟨⟨r, hr⟩, hnz⟩)
  have hsum_eq : (projectedNormSq stOut.b pos (pos + s_eff) (fun u => v0 u.1) : ℝ) ≤
      ((gammaBarRatCE180 s_eff : Rat) : ℝ) *
      (((D stOut ⟨pos + s_eff, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_eff : ℝ)) := by
    have hm := enumTruePartial_mul_eq_projectedNormSq (st0 := stOut) (pos := pos) (s_eff := s_eff)
      ht_bdry (by omega) (by omega) (by norm_num : (0 : ℝ) < 1) v0
    dsimp only at hm; rw [one_mul] at hm; rw [← hm]
    unfold enumTruePartial enumTrueResidual
    have hD_fin : ((if hq : s_eff ≤ s_eff then ((D stOut ⟨pos + s_eff, by omega⟩ : Int) : ℝ) else 1) /
        (if hq : 0 ≤ s_eff then ((D stOut ⟨pos + 0, by omega⟩ : Int) : ℝ) else 1)) =
        ((D stOut ⟨pos + s_eff, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) := by
      simp only [le_rfl, Nat.zero_le, ↓reduceDIte, Nat.add_zero]
    rw [hD_fin] at hv0_le
    refine le_trans (le_of_eq ?_) hv0_le
    apply Finset.sum_congr rfl; intro i hi; rw [Finset.mem_Ico] at hi
    have h1 : pos + i + 1 ≤ n := by omega
    have h2 : i + 1 ≤ s_eff := by omega
    have h3 : i ≤ s_eff := by omega
    simp only [h1, h2, h3, ↓reduceDIte, div_one, show pos + (i + 1) = pos + i + 1 by omega]
    congr 2; congr 1; apply Finset.sum_congr rfl; intro l hl; rw [Finset.mem_Ico] at hl
    have hl1 : pos + l < n := by omega
    have hi1 : pos + i < n := by omega
    simp only [hl1, hi1, hl.2, hi.2, ↓reduceDIte]
  have hD_se : D stOut ⟨pos + s_eff, by omega⟩ = D st3 ⟨pos + s_eff, by omega⟩ := ht_Dout ⟨pos + s_eff, by omega⟩ (Or.inr le_rfl)
  have hD_0 : D stOut ⟨pos, by omega⟩ = D st3 ⟨pos, by omega⟩ := ht_Dout ⟨pos, by omega⟩ (Or.inl le_rfl)
  have hD_s : D stOut ⟨pos + s_len, by omega⟩ = D st3 ⟨pos + s_len, by omega⟩ := ht_Dout ⟨pos + s_len, by omega⟩ (Or.inr (by dsimp; omega))
  rw [hD_se, hD_0] at hsum_eq
  rw [hD_s, hD_0]
  have h1m : (0 : ℝ) < 1 - (2 : ℝ) ^ (-47 : Int) := by norm_num
  have h4097_pos : (0 : ℝ) < ((4097 : ℝ) / 4096) ^ 2 := by positivity
  have hC_cmp : ((gammaBarRatCE180 s_eff : Rat) : ℝ) *
      (((D st3 ⟨pos + s_eff, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_eff : ℝ)) ≤
      ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) *
      (((gammaBarRatCE180 s_len : Rat) : ℝ) *
        (((D st3 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ))) := by
    have h1 : (1 - (2 : ℝ) ^ (-47 : Int)) * (((gammaBarRatCE180 s_eff : Rat) : ℝ) *
        (((D st3 ⟨pos + s_eff, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_eff : ℝ))) ≤
        (1 + (2 : ℝ) ^ (-47 : Int)) * (((gammaBarRatCE180 s_len : Rat) : ℝ) *
        (((D st3 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ))) := by
      have htr := hR0_lo.trans hR0_hi_s
      nlinarith only [htr, h4097_pos]
    rw [div_mul_eq_mul_div, le_div_iff₀' h1m]; linarith only [h1]
  have hfac : (1 + (1 : ℝ) / 16384) * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ≤
      enumTopFactor 172 * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s_len * ((4097 : ℝ) / 4096) ^ 2 := by
    have hp := pow_le_pow_right₀ hratio_ge1 (show 1 ≤ s_len by omega); rw [pow_one] at hp
    have het : (1 + (1 : ℝ) / 16384) ≤ enumTopFactor 172 * ((4097 : ℝ) / 4096) ^ 2 := by
      unfold enumTopFactor; simp only [le_rfl, ↓reduceIte]; norm_num
    nlinarith only [hp, het, hratio_ge1]
  have hnn : 0 ≤ ((gammaBarRatCE180 s_len : Rat) : ℝ) *
      (((D st3 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ)) :=
    mul_nonneg (gammaBarRatCE180_pos_real (by omega) (by omega)).le
      (Real.rpow_pos_of_pos (div_pos (hDf3_pos s_len le_rfl) (hDf3_pos 0 (Nat.zero_le _))) _).le
  have hstep1 : ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ) ≤
      ((1 + (1 : ℝ) / 16384) * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int)))) *
      (((gammaBarRatCE180 s_len : Rat) : ℝ) * (((D st3 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ))) := by
    rw [hD_0] at hsvp_v
    have h0 := hsvp_v.trans (mul_le_mul_of_nonneg_left (hsum_eq.trans hC_cmp) (by norm_num))
    rwa [← mul_assoc] at h0
  have hstep2 := hstep1.trans (mul_le_mul_of_nonneg_right hfac hnn)
  exact hstep2.trans (le_of_eq (by ring))

/-- **Case 3 of `w14_dp_from20_at` (`2 ≤ s_eff ≤ 130`):**
Executes `base + 208 .. base + 216` (pop frame & tail-call `w6_child_l3` at `LBL_fn_solve_block`),
returning `Cps ... d7 t stC cyC`, `W14DPPreserved heap1 (sp - 1) uPr t`, Hermite bound `hbd3`,
and `stC, cyC ≤ w6C_Inner s_eff + 9`. -/
theorem w14_dp_from20_case3_at {maxDim S a b p k n pos s_len s_eff sp : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hb0 : cfg1.b0 = 45) (hb1 : cfg1.b1 = 90) (hb2 : cfg1.b2 = 114) (htIn : cfg1.tInner = 25)
    (hn : n ≤ 1024) (hs131 : 131 ≤ s_len) (hs172 : s_len ≤ 172) (hstop : pos + s_len ≤ n)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2)
    (hslTop : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTopDP) (w14SolveBlockTopDPCode (w14EntryBase cfg1) 130 25))
    (hse2 : 2 ≤ s_eff) (hse130 : s_eff ≤ 130) (hse_lt : s_eff < s_len)
    (st3 : Core.State n n) (vals3 : Heap) (uPr d7 : State) (retPC : Word) (R0 : ℝ)
    (hd7_pc : d7.pc = pcAt (w14EntryBase cfg1 + w14OffTopDP + 208))
    (hmd7 : d7.mem = uPr.mem)
    (hx10_d7 : d7.getReg .x10 = BitVec.ofNat 64 s_eff)
    (hx5_d7v : d7.getReg .x5 = BitVec.ofNat 64 130)
    (hx4_d7 : d7.getReg .x4 = w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 0)
    (hx2_d7 : d7.getReg .x2 = BitVec.ofNat 64 (sp - 1))
    (hx28_d7 : d7.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx29_d7 : d7.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hslot2_uPr : uPr.getMem (slotAddress (w6Heap cfg1 p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN_uPr : uPr.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (_huPr_sp : uPr.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (huPr_fr0 : uPr.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 0) = BitVec.ofNat 64 pos)
    (huPr_fr8 : uPr.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 8) = retPC)
    (hret_even : retPC &&& ~~~1#64 = retPC)
    (hreal_uPr : Realizes uPr (w6Heap cfg1 p k a b) vals3)
    (hview3 : Controller64.NativeView (project vals3) st3)
    (hbdry3 : TargetBounds.Boundary st3)
    (hconst3 : CellLovasz64.Constants vals3)
    (hred3 : PrefixSizeReduced st3.b (pos + s_len))
    (hce_uPr : W6CEValid uPr (w6Heap cfg1 p k a b) s_len)
    (_hR0_pos : 0 < R0)
    (hR0_lo : (1 - (2 : ℝ) ^ (-47 : Int)) * (((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s_eff : Rat) : ℝ) *
      (((D st3 ⟨pos + s_eff, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_eff : ℝ))) ≤ R0)
    (hR0_hi_s : R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * (((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s_len : Rat) : ℝ) *
      (((D st3 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ)))) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    ∃ t stC cyC valsOut stOut,
      Cps (w6Image cfg1) (some regs1) d7 t stC cyC ∧
      t.pc = retPC ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      t.getReg .x30 = d7.getReg .x30 ∧
      Realizes t heap1 valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      PrefixSizeReduced stOut.b (pos + 2) ∧
      (∀ bound (hb1' : pos + s_eff ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan st3.b stOut.b pos (bound - pos)) ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st3.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st3.b v) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_eff ≤ j.1) → D stOut j = D st3 j) ∧
      ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) ≤
        enumTopFactor 172 * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s_len *
        ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s_len : Rat) : ℝ) *
        (((D stOut ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ)) ∧
      t.getMem (w6CtrlAddr heap1 CTRL_SP) = BitVec.ofNat 64 (sp - 1) ∧
      W14DPPreserved heap1 (sp - 1) uPr t ∧
      stC ≤ w6C_Inner s_eff + 9 ∧ cyC ≤ w6C_Inner s_eff + 9 := by
  intro heap1 regs1
  let base := w14EntryBase cfg1 + w14OffTopDP
  have hs := hw.hs1
  have hheap_hi : heap1 + 297267280648 ≤ 2 ^ 64 := by
    have h1 := hw.w14_space_lt hkp hp
    have h2 := w14TotalScratchBytes_val
    have h3 : heap1 = w6Heap cfg1 p k a b := rfl
    omega
  have hslot_lt : ∀ sl, sl < 64 → heap1 + 8 * sl < 2 ^ 64 := fun sl hsl => by clear * - hheap_hi hsl; omega
  have hlt64_c : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → heap1 + W6_BASE_OFF + off < 2 ^ 64 := fun off hoff => by
    have h2 : W6_BASE_OFF + off < w14TotalScratchBytes := by
      unfold w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF CA_BASE_OFF W6_BASE_OFF CA_GUARD_BYTES; omega
    have h3 := w14TotalScratchBytes_val
    clear * - hheap_hi h2 h3; omega
  have hfr_ok : ∀ f < 16, W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8 + 8 ≤ W6_EXTRA_BYTES ∧
      (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8) % 8 = 0 := fun f hf =>
    dp_stack_off_ok (sp1 := sp - 1) (field := f) (by omega) hf
  have hfst : ∀ idx (hidx : idx < 225) (h1 : idx ≠ 1) (h13 : idx ≠ 13) (h29 : idx ≠ 29) (h44 : idx ≠ 44)
      (h66 : idx ≠ 66) (h76 : idx ≠ 76) (h100 : idx ≠ 100) (h134 : idx ≠ 134) (h148 : idx ≠ 148)
      (h160 : idx ≠ 160) (h171 : idx ≠ 171) (h181 : idx ≠ 181) (h195 : idx ≠ 195) (h207 : idx ≠ 207)
      (h216 : idx ≠ 216) (h221 : idx ≠ 221) (h223 : idx ≠ 223) (h224 : idx ≠ 224) (st : State),
      st.pc = pcAt (base + idx) →
      fetch (w6Image cfg1) st = some ((w14SolveBlockTopDPCode 0 0 0)[idx]'(by rw [w14SolveBlockTopDPCode_length]; omega)) := by
    intro idx hidx h1 h13 h29 h44 h66 h76 h100 h134 h148 h160 h171 h181 h195 h207 h216 h221 h223 h224 st hst
    have h := fetch_of_slice hslTop (k := idx) (by rw [w14SolveBlockTopDPCode_length]; omega) hst
    rwa [dp_static_idx_eq (w14EntryBase cfg1) 130 25 idx hidx h1 h13 h29 h44 h66 h76 h100 h134 h148 h160 h171 h181 h195 h207 h216 h221 h223 h224] at h
  have hd7_pc' : d7.pc = pcAt (base + 208) := hd7_pc
  obtain ⟨e1, r208, he1_pc, he1_mem, hre1⟩ := step_blt_nt_ex (regions := regs1)
    (hfst 208 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) d7 hd7_pc')
    hd7_pc'
    (by rw [hx5_d7v, hx10_d7, bv64_toInt_small (a := 130) (by decide), bv64_toInt_small (a := s_eff) (by omega)]; omega)
  have he1_pc' : e1.pc = pcAt (base + 209) := he1_pc.trans (congrArg pcAt (by omega))
  obtain ⟨e2, r209, he2_pc, he2_mem, hx1_e2, hre2⟩ := step_ld_buf_ex (regions := regs1)
    (hfst 209 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) e1 he1_pc')
    he1_pc' (dp_ctrl_buf hw hkp hp _ (hfr_ok 8 (by decide)).1 (hfr_ok 8 (by decide)).2 false) (i := 0) (by decide)
    (by rw [hre1 .x4, hx4_d7, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (off := 64) (by decide)).trans (congrArg (BitVec.ofNat 64) ?_); rw [show W6_FRAME_WORDS = 16 from rfl]; omega) (by decide)
  have he2_pc' : e2.pc = pcAt (base + 210) := he2_pc.trans (congrArg pcAt (by omega))
  obtain ⟨e3, r210, he3_pc, he3_mem, hx5_e3, hre3⟩ := step_ld_buf_ex (regions := regs1)
    (hfst 210 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) e2 he2_pc')
    he2_pc' (dp_ctrl_buf hw hkp hp _ (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2 false) (i := 0) (by decide)
    (by rw [hre2 .x4 (by decide), hre1 .x4, hx4_d7, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
  have hx28_e3 : e3.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) :=
    (hre3 .x28 (by decide)).trans ((hre2 .x28 (by decide)).trans ((hre1 .x28).trans hx28_d7))
  have he3_pc' : e3.pc = pcAt (base + 211) := he3_pc.trans (congrArg pcAt (by omega))
  obtain ⟨e4, r211, he4_pc, hwe4, hfe4, hre4⟩ := step_sd_buf_ex (regions := regs1)
    (hfst 211 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) e3 he3_pc')
    he3_pc' (dp_ctrl_buf hw hkp hp 40 (by decide) (by decide) true) (i := 0) (by decide)
    (by rw [hx28_e3, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
  have he4_pc' : e4.pc = pcAt (base + 212) := he4_pc.trans (congrArg pcAt (by omega))
  obtain ⟨e5, r212, he5_pc, hwe5, hfe5, hre5⟩ := step_sd_buf_ex (regions := regs1)
    (hfst 212 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) e4 he4_pc')
    he4_pc' (dp_ctrl_buf hw hkp hp 64 (by decide) (by decide) true) (i := 0) (by decide)
    (by rw [hre4 .x28, hx28_e3, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
  have he5_pc' : e5.pc = pcAt (base + 213) := he5_pc.trans (congrArg pcAt (by omega))
  obtain ⟨e6, r213, he6_pc, hwe6, hfe6, hre6⟩ := step_sd_buf_ex (regions := regs1)
    (hfst 213 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) e5 he5_pc')
    he5_pc' (dp_ctrl_buf hw hkp hp 72 (by decide) (by decide) true) (i := 0) (by decide)
    (by rw [hre5 .x28, hre4 .x28, hx28_e3, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
  have he6_pc' : e6.pc = pcAt (base + 214) := he6_pc.trans (congrArg pcAt (by omega))
  obtain ⟨e7, r214, he7_pc, he7_mem, hx7_e7, hre7⟩ := step_li12_ex (regions := regs1)
    (hfst 214 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) e6 he6_pc')
    he6_pc' (by decide)
  have he7_pc' : e7.pc = pcAt (base + 215) := he7_pc.trans (congrArg pcAt (by omega))
  obtain ⟨e8, r215, he8_pc, hwe8, hfe8, hre8⟩ := step_sd_buf_ex (regions := regs1)
    (hfst 215 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) e7 he7_pc')
    he7_pc' (dp_ctrl_buf hw hkp hp 88 (by decide) (by decide) true) (i := 0) (by decide)
    (by rw [hre7 .x28 (by decide), hre6 .x28, hre5 .x28, hre4 .x28, hx28_e3, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
  have he8_pc_base : e8.pc = pcAt (base + 216) := he8_pc.trans (congrArg pcAt (by omega))
  have hf216 : fetch (w6Image cfg1) e8 = some (w14JalAbs .x0 (w14EntryBase cfg1 + 3632) LBL_fn_solve_block) := by
    have h := fetch_of_slice hslTop (k := 216) (by rw [w14SolveBlockTopDPCode_length]; decide) he8_pc_base
    rwa [dp_slot_216 (w14EntryBase cfg1) 130 25] at h
  have he8_pc' : e8.pc = pcAt (w14EntryBase cfg1 + 3632) :=
    he8_pc_base.trans (congrArg pcAt (by unfold base w14OffTopDP; omega))
  obtain ⟨e9, r216, he9_pc, he9_mem, hre9⟩ := step_j_ex (regions := regs1) hf216 he8_pc'
    (w14JalAbs_target (w14EntryBase cfg1 + 3632) LBL_fn_solve_block (by have := hs.entry_lt_2p20; omega) (by unfold LBL_fn_solve_block; decide))
  have hme9 : ∀ a, a < 2 ^ 64 → a ≠ heap1 + W6_BASE_OFF + 40 → a ≠ heap1 + W6_BASE_OFF + 64 →
      a ≠ heap1 + W6_BASE_OFF + 72 → a ≠ heap1 + W6_BASE_OFF + 88 → rdW e9 a = rdW uPr a := fun a ha h40 h64 h72 h88 => by
    rw [show rdW e9 a = rdW e8 a by unfold rdW MachineState.getMem; rw [he9_mem],
        hfe8 a ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h88),
        show rdW e7 a = rdW e6 a by unfold rdW MachineState.getMem; rw [he7_mem],
        hfe6 a ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h72),
        hfe5 a ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h64),
        hfe4 a ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h40)]
    unfold rdW MachineState.getMem; rw [he3_mem, he2_mem, he1_mem, hmd7]
  have hfp_e9 : W6FramePreserved heap1 (sp - 1) uPr e9 :=
    ⟨fun sl hsl => by
      have hsl64 : sl < 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; omega
      have hne : ∀ idx, idx ∈ ([40, 64, 72, 88] : List Nat) → (slotAddress heap1 sl).toNat ≠ heap1 + W6_BASE_OFF + idx := fun idx _ => by
        have : (slotAddress heap1 sl).toNat = heap1 + 8 * sl := by
          unfold slotAddress; rw [bv64_toNat_eq (hslot_lt sl hsl64)]
        have : W6_BASE_OFF = 297132359760 := rfl; omega
      have h1 := hme9 _ (slotAddress heap1 sl).isLt (hne 40 (by simp)) (hne 64 (by simp)) (hne 72 (by simp)) (hne 88 (by simp))
      unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1,
     fun off hoff hal hcat => by
      have hne : off ≠ 40 ∧ off ≠ 64 ∧ off ≠ 72 ∧ off ≠ 88 := by
        rcases hcat with h1 | ⟨h2a, _⟩ | ⟨h3a, _⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl|rfl|rfl|rfl|rfl <;> simp only [CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE] <;> omega
        · omega
        · have : W6_CE_OFF = 9480 := rfl; omega
      have h1 := hme9 _ (hlt64_c off hoff) (by omega) (by omega) (by omega) (by omega); unfold rdW at h1; exact h1⟩
  have hfp_e9_dp : W14DPPreserved heap1 (sp - 1) uPr e9 := W14DPPreserved.of_framePreserved hfp_e9
  have hreal_e9 : Realizes e9 heap1 vals3 := by
    intro cell hpl; have hhold := hreal_uPr cell hpl
    have hfr : CellHeap64.Frame uPr e9 heap1 cell := fun idx hidx => by
      have hlt : (cell.wordAddress heap1 idx).toNat < heap1 + CellLayout64.scratchBytes := dp_wordAddress_lt hpl hidx (hs.layout_facts hkp hp).2.2.2.2
      have hsb : CellLayout64.scratchBytes = 297132359760 := rfl
      have h1 := hme9 _ (cell.wordAddress heap1 idx).isLt (by unfold W6_BASE_OFF; omega) (by unfold W6_BASE_OFF; omega) (by unfold W6_BASE_OFF; omega) (by unfold W6_BASE_OFF; omega)
      unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
    exact ⟨CellHeap64.Frame.valid hfr hhold.1, (CellHeap64.Frame.value hfr hhold.1).trans hhold.2⟩
  have hChild_pop := w6_child_l3 hs hkp hp hb0 hb1 hb2 htIn hn (by omega : sp - 1 ≤ 2)
  obtain ⟨t, stC, cyC, valsOut, stOut, cC, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
    ht_red, ht_span, ht_det, ht_lat, ht_Dout, ht_svp, ht_sp, ht_slots, ht_ext, hstC, hcyC⟩ :=
    hChild_pop.call pos s_eff hse2 hse130 (by omega) st3 vals3 e9 retPC he9_pc
      (by rw [hre9 .x1, hre8 .x1, hre7 .x1 (by decide), hre6 .x1, hre5 .x1, hre4 .x1, hre3 .x1 (by decide), hx1_e2, Nat.mul_zero, Nat.add_zero]
          unfold rdW MachineState.getMem; rw [he1_mem, hmd7, ← dp_stack_addr_eq]; exact huPr_fr8)
      hret_even
      ((hre9 .x28).trans ((hre8 .x28).trans ((hre7 .x28 (by decide)).trans ((hre6 .x28).trans ((hre5 .x28).trans ((hre4 .x28).trans hx28_e3))))))
      ((hre9 .x29).trans ((hre8 .x29).trans ((hre7 .x29 (by decide)).trans ((hre6 .x29).trans ((hre5 .x29).trans ((hre4 .x29).trans ((hre3 .x29 (by decide)).trans ((hre2 .x29 (by decide)).trans ((hre1 .x29).trans hx29_d7)))))))))
      ((hfp_e9.1 2 (by simp)).trans hslot2_uPr)
      ((hfp_e9.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hctrlN_uPr)
      (by rw [w6CtrlAddr_eq]; change rdW e9 (heap1 + W6_BASE_OFF + 40) = _
          rw [show rdW e9 _ = rdW e8 _ by unfold rdW MachineState.getMem; rw [he9_mem],
              hfe8 _ (hlt64_c 40 (by decide)) (by omega), show rdW e7 _ = rdW e6 _ by unfold rdW MachineState.getMem; rw [he7_mem],
              hfe6 _ (hlt64_c 40 (by decide)) (by omega), hfe5 _ (hlt64_c 40 (by decide)) (by omega),
              show heap1 + W6_BASE_OFF + 40 = heap1 + W6_BASE_OFF + 40 + 8 * 0 by omega, hwe4,
              hre3 .x2 (by decide), hre2 .x2 (by decide), hre1 .x2, hx2_d7])
      (by rw [w6CtrlAddr_eq]; change rdW e9 (heap1 + W6_BASE_OFF + 64) = _
          rw [show rdW e9 _ = rdW e8 _ by unfold rdW MachineState.getMem; rw [he9_mem],
              hfe8 _ (hlt64_c 64 (by decide)) (by omega), show rdW e7 _ = rdW e6 _ by unfold rdW MachineState.getMem; rw [he7_mem],
              hfe6 _ (hlt64_c 64 (by decide)) (by omega),
              show heap1 + W6_BASE_OFF + 64 = heap1 + W6_BASE_OFF + 64 + 8 * 0 by omega, hwe5,
              hre4 .x5, hx5_e3, Nat.mul_zero, Nat.add_zero]
          unfold rdW MachineState.getMem; rw [he2_mem, he1_mem, hmd7, ← dp_stack_addr_eq]; exact huPr_fr0)
      (by rw [w6CtrlAddr_eq]; change rdW e9 (heap1 + W6_BASE_OFF + 72) = _
          rw [show rdW e9 _ = rdW e8 _ by unfold rdW MachineState.getMem; rw [he9_mem],
              hfe8 _ (hlt64_c 72 (by decide)) (by omega), show rdW e7 _ = rdW e6 _ by unfold rdW MachineState.getMem; rw [he7_mem],
              show heap1 + W6_BASE_OFF + 72 = heap1 + W6_BASE_OFF + 72 + 8 * 0 by omega, hwe6,
              hre5 .x10, hre4 .x10, hre3 .x10 (by decide), hre2 .x10 (by decide), hre1 .x10, hx10_d7])
      (by rw [w6CtrlAddr_eq]; change rdW e9 (heap1 + W6_BASE_OFF + 88) = _
          rw [show rdW e9 _ = rdW e8 _ by unfold rdW MachineState.getMem; rw [he9_mem],
              show heap1 + W6_BASE_OFF + 88 = heap1 + W6_BASE_OFF + 88 + 8 * 0 by omega, hwe8, hx7_e7]; decide)
      hreal_e9 hview3 hbdry3 hconst3 (hred3.mono (by omega))
      (W6CEValid.mono (by omega) (hfp_e9_dp.ceValid (by omega) hce_uPr))
  have hbd3 := w14_dp_from20_case3_hbd3 hs131 hs172 hstop hse2 hse130 hse_lt hbdry3 ht_bdry ht_Dout ht_svp hR0_lo hR0_hi_s
  have hfp_t : W14DPPreserved heap1 (sp - 1) uPr t :=
    hfp_e9_dp.trans (W14DPPreserved.of_framePreserved ⟨ht_slots, ht_ext⟩)
  have cToE9 := guardedRuns_to_cps ((((((((r208.thenDo r209).thenDo r210).thenDo r211).thenDo r212).thenDo r213).thenDo r214).thenDo r215).thenDo r216)
  refine ⟨t, _, _, valsOut, stOut, cToE9.trans cC,
    ht_pc, ht_28, ht_29,
    ht_30.trans ((hre9 .x30).trans ((hre8 .x30).trans ((hre7 .x30 (by decide)).trans ((hre6 .x30).trans ((hre5 .x30).trans ((hre4 .x30).trans ((hre3 .x30 (by decide)).trans ((hre2 .x30 (by decide)).trans (hre1 .x30))))))))),
    ht_real, ht_view, ht_bdry, ht_const, ht_red, ht_span, ht_det, ht_lat, ht_Dout,
    hbd3, ht_sp, hfp_t, by omega, by omega⟩

/-- **Case 4 Step of `w14_dp_from20_at` (`131 ≤ s_eff < s_len`):**
Executes `base + 208 → base + 217..220 → base + 20` (5 steps/cycles), storing `frame[1] := s_eff` and
`frame[4] := s_eff - 130` and returning all state/memory/register invariants needed for `ih s_eff`. -/
theorem w14_dp_from20_case4_step_at {maxDim S a b p k n pos s_len s_eff sp : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hs131 : 131 ≤ s_len) (hs172 : s_len ≤ 172) (hstop : pos + s_len ≤ n)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2)
    (hslTop : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTopDP) (w14SolveBlockTopDPCode (w14EntryBase cfg1) 130 25))
    (hse131 : 131 ≤ s_eff) (hse_lt : s_eff < s_len)
    (vals3 : Heap) (uPr d7 : State) (retPC : Word)
    (hd7_pc : d7.pc = pcAt (w14EntryBase cfg1 + w14OffTopDP + 208))
    (hmd7 : d7.mem = uPr.mem)
    (hx10_d7 : d7.getReg .x10 = BitVec.ofNat 64 s_eff)
    (hx5_d7v : d7.getReg .x5 = BitVec.ofNat 64 130)
    (hx4_d7 : d7.getReg .x4 = w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 0)
    (hx28_d7 : d7.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx29_d7 : d7.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hslot2_uPr : uPr.getMem (slotAddress (w6Heap cfg1 p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN_uPr : uPr.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (huPr_sp : uPr.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (huPr_fr0 : uPr.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 0) = BitVec.ofNat 64 pos)
    (huPr_fr3 : uPr.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 3) = BitVec.ofNat 64 130)
    (huPr_fr8 : uPr.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 8) = retPC)
    (hreal_uPr : Realizes uPr (w6Heap cfg1 p k a b) vals3)
    (hce_uPr : W6CEValid uPr (w6Heap cfg1 p k a b) s_len) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    ∃ f5,
      GuardedRuns regs1 (w6Image cfg1) d7 f5 5 5 ∧
      f5.pc = pcAt (w14EntryBase cfg1 + w14OffTopDP + 20) ∧
      f5.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      f5.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      f5.getReg .x30 = d7.getReg .x30 ∧
      f5.getMem (slotAddress heap1 2) = BitVec.ofNat 64 n ∧
      f5.getMem (w6CtrlAddr heap1 CTRL_N) = BitVec.ofNat 64 n ∧
      f5.getMem (w6CtrlAddr heap1 CTRL_SP) = BitVec.ofNat 64 sp ∧
      f5.getMem (w6StackAddr heap1 (sp - 1) 0) = BitVec.ofNat 64 pos ∧
      f5.getMem (w6StackAddr heap1 (sp - 1) 1) = BitVec.ofNat 64 s_eff ∧
      f5.getMem (w6StackAddr heap1 (sp - 1) 3) = BitVec.ofNat 64 130 ∧
      f5.getMem (w6StackAddr heap1 (sp - 1) 4) = BitVec.ofNat 64 (s_eff - 130) ∧
      f5.getMem (w6StackAddr heap1 (sp - 1) 8) = retPC ∧
      Realizes f5 heap1 vals3 ∧
      W6CEValid f5 heap1 s_eff ∧
      W14DPPreserved heap1 (sp - 1) uPr f5 := by
  intro heap1 regs1
  let base := w14EntryBase cfg1 + w14OffTopDP
  have hs := hw.hs1
  have hb40 : base < 2 ^ 40 := by have := hs.entry_lt_2p20; unfold base w14OffTopDP; omega
  have hheap_hi : heap1 + 297267280648 ≤ 2 ^ 64 := by
    have h1 := hw.w14_space_lt hkp hp
    have h2 := w14TotalScratchBytes_val
    have h3 : heap1 = w6Heap cfg1 p k a b := rfl
    omega
  have hslot_lt : ∀ sl, sl < 64 → heap1 + 8 * sl < 2 ^ 64 := fun sl hsl => by clear * - hheap_hi hsl; omega
  have hstk2 : ∀ f < 16, W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8 < W6_LOGD_OFF := fun f hf => by
    have h1 : W6_STACK_OFF = 512 := rfl
    have h2 : W6_FRAME_WORDS = 16 := rfl
    have h3 : W6_LOGD_OFF = 1280 := rfl
    rw [h2]; clear * - hf h1 h3 hsp2; omega
  have hlt64_c : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → heap1 + W6_BASE_OFF + off < 2 ^ 64 := fun off hoff => by
    have h2 : W6_BASE_OFF + off < w14TotalScratchBytes := by
      unfold w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF CA_BASE_OFF W6_BASE_OFF CA_GUARD_BYTES; omega
    have h3 := w14TotalScratchBytes_val
    clear * - hheap_hi h2 h3; omega
  have hfr_ok : ∀ f < 16, W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8 + 8 ≤ W6_EXTRA_BYTES ∧
      (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8) % 8 = 0 := fun f hf =>
    dp_stack_off_ok (sp1 := sp - 1) (field := f) (by omega) hf
  have hfst : ∀ idx (hidx : idx < 225) (h1 : idx ≠ 1) (h13 : idx ≠ 13) (h29 : idx ≠ 29) (h44 : idx ≠ 44)
      (h66 : idx ≠ 66) (h76 : idx ≠ 76) (h100 : idx ≠ 100) (h134 : idx ≠ 134) (h148 : idx ≠ 148)
      (h160 : idx ≠ 160) (h171 : idx ≠ 171) (h181 : idx ≠ 181) (h195 : idx ≠ 195) (h207 : idx ≠ 207)
      (h216 : idx ≠ 216) (h221 : idx ≠ 221) (h223 : idx ≠ 223) (h224 : idx ≠ 224) (st : State),
      st.pc = pcAt (base + idx) →
      fetch (w6Image cfg1) st = some ((w14SolveBlockTopDPCode 0 0 0)[idx]'(by rw [w14SolveBlockTopDPCode_length]; omega)) := by
    intro idx hidx h1 h13 h29 h44 h66 h76 h100 h134 h148 h160 h171 h181 h195 h207 h216 h221 h223 h224 st hst
    have h := fetch_of_slice hslTop (k := idx) (by rw [w14SolveBlockTopDPCode_length]; omega) hst
    rwa [dp_static_idx_eq (w14EntryBase cfg1) 130 25 idx hidx h1 h13 h29 h44 h66 h76 h100 h134 h148 h160 h171 h181 h195 h207 h216 h221 h223 h224] at h
  have hd7_pc' : d7.pc = pcAt (base + 208) := hd7_pc
  obtain ⟨f1, r208, hf1_pc, hf1_mem, hrf1⟩ := step_blt_taken_ex (regions := regs1)
    (hfst 208 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) d7 hd7_pc')
    hd7_pc'
    (by rw [hx5_d7v, hx10_d7, bv64_toInt_small (a := 130) (by decide), bv64_toInt_small (a := s_eff) (by omega)]; omega)
    (dp_pcAt_br base hb40 (by decide) (by decide))
  obtain ⟨f2, r217, hf2_pc, hwf2, hff2, hrf2⟩ := step_sd_buf_ex (regions := regs1)
    (hfst 217 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) f1 hf1_pc)
    hf1_pc (dp_ctrl_buf hw hkp hp _ (hfr_ok 1 (by decide)).1 (hfr_ok 1 (by decide)).2 true) (i := 0) (by decide)
    (by rw [hrf1 .x4, hx4_d7, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (off := 8) (by decide)).trans (congrArg (BitVec.ofNat 64) ?_); rw [show W6_FRAME_WORDS = 16 from rfl]; omega)
  have hf2_pc' : f2.pc = pcAt (base + 218) := hf2_pc.trans (congrArg pcAt (by omega))
  obtain ⟨f3, r218, hf3_pc, hf3_mem, hx9_f3, hrf3⟩ := step_sub_ex (regions := regs1)
    (hfst 218 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) f2 hf2_pc')
    hf2_pc' (by decide)
  have hf3_pc' : f3.pc = pcAt (base + 219) := hf3_pc.trans (congrArg pcAt (by omega))
  obtain ⟨f4, r219, hf4_pc, hwf4, hff4, hrf4⟩ := step_sd_buf_ex (regions := regs1)
    (hfst 219 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) f3 hf3_pc')
    hf3_pc' (dp_ctrl_buf hw hkp hp _ (hfr_ok 4 (by decide)).1 (hfr_ok 4 (by decide)).2 true) (i := 0) (by decide)
    (by rw [hrf3 .x4 (by decide), hrf2 .x4, hrf1 .x4, hx4_d7, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (off := 32) (by decide)).trans (congrArg (BitVec.ofNat 64) ?_); rw [show W6_FRAME_WORDS = 16 from rfl]; omega)
  have hf4_pc' : f4.pc = pcAt (base + 220) := hf4_pc.trans (congrArg pcAt (by omega))
  obtain ⟨f5, r220, hf5_pc, hf5_mem, hrf5⟩ := step_j_ex (regions := regs1)
    (hfst 220 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) f4 hf4_pc')
    hf4_pc' (dp_pcAt_jal base hb40 (by decide) (by decide))
  have hmf5 : ∀ a, a < 2 ^ 64 →
      a ≠ heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 1) * 8) →
      a ≠ heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 4) * 8) →
      rdW f5 a = rdW uPr a := fun a ha h1 h4 => by
    rw [show rdW f5 a = rdW f4 a by unfold rdW MachineState.getMem; rw [hf5_mem],
        hff4 a ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h4),
        show rdW f3 a = rdW f2 a by unfold rdW MachineState.getMem; rw [hf3_mem],
        hff2 a ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h1)]
    unfold rdW MachineState.getMem; rw [hf1_mem, hmd7]
  have hfp_f5 : W6FramePreserved heap1 (sp - 1) uPr f5 :=
    ⟨fun sl hsl => by
      have hsl64 : sl < 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; omega
      have hne : ∀ f, (slotAddress heap1 sl).toNat ≠ heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8) := fun f => by
        have : (slotAddress heap1 sl).toNat = heap1 + 8 * sl := by
          unfold slotAddress; rw [bv64_toNat_eq (hslot_lt sl hsl64)]
        have : W6_BASE_OFF = 297132359760 := rfl; omega
      have h1 := hmf5 _ (slotAddress heap1 sl).isLt (hne 1) (hne 4); unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1,
     fun off hoff hal hcat => by
      have hne : off ≠ W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 1) * 8 ∧ off ≠ W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 4) * 8 := by
        have : W6_STACK_OFF = 512 := rfl; have : W6_FRAME_WORDS = 16 := rfl; have : W6_CE_OFF = 9480 := rfl
        rcases hcat with h1 | ⟨_, h2b⟩ | ⟨h3a, _⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl|rfl|rfl|rfl|rfl <;> simp only [CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE] <;> omega
        · omega
        · have h2 := hstk2 4 (by decide); have : W6_LOGD_OFF = 1280 := rfl; omega
      have h1 := hmf5 _ (hlt64_c off hoff) (by clear * - hne; omega) (by clear * - hne; omega); unfold rdW at h1; exact h1⟩
  have hfp_f5_dp : W14DPPreserved heap1 (sp - 1) uPr f5 := W14DPPreserved.of_framePreserved hfp_f5
  have hreal_f5 : Realizes f5 heap1 vals3 := by
    intro cell hpl; have hhold := hreal_uPr cell hpl
    have hfr : CellHeap64.Frame uPr f5 heap1 cell := fun idx hidx => by
      have hlt : (cell.wordAddress heap1 idx).toNat < heap1 + CellLayout64.scratchBytes := dp_wordAddress_lt hpl hidx (hs.layout_facts hkp hp).2.2.2.2
      have hsb : CellLayout64.scratchBytes = 297132359760 := rfl
      have h1 := hmf5 _ (cell.wordAddress heap1 idx).isLt (by unfold W6_BASE_OFF; omega) (by unfold W6_BASE_OFF; omega)
      unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
    exact ⟨CellHeap64.Frame.valid hfr hhold.1, (CellHeap64.Frame.value hfr hhold.1).trans hhold.2⟩
  refine ⟨f5, (((r208.thenDo r217).thenDo r218).thenDo r219).thenDo r220, hf5_pc,
    (hrf5 .x28).trans ((hrf4 .x28).trans ((hrf3 .x28 (by decide)).trans ((hrf2 .x28).trans ((hrf1 .x28).trans hx28_d7)))),
    (hrf5 .x29).trans ((hrf4 .x29).trans ((hrf3 .x29 (by decide)).trans ((hrf2 .x29).trans ((hrf1 .x29).trans hx29_d7)))),
    (hrf5 .x30).trans ((hrf4 .x30).trans ((hrf3 .x30 (by decide)).trans ((hrf2 .x30).trans (hrf1 .x30)))),
    (hfp_f5.1 2 (by simp)).trans hslot2_uPr,
    (hfp_f5.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hctrlN_uPr,
    (by rw [w6CtrlAddr_eq]; change rdW f5 (heap1 + W6_BASE_OFF + 40) = _; rw [hmf5 _ (hlt64_c 40 (by decide)) (by have : W6_STACK_OFF = 512 := rfl; omega) (by have : W6_STACK_OFF = 512 := rfl; omega)]; rw [w6CtrlAddr_eq] at huPr_sp; exact huPr_sp),
    (by rw [dp_stack_addr_eq]; change rdW f5 _ = _; rw [hmf5 _ (hlt64_c _ (hfr_ok 0 (by decide)).1) (by have : W6_STACK_OFF = 512 := rfl; omega) (by have : W6_STACK_OFF = 512 := rfl; omega)]; rw [dp_stack_addr_eq] at huPr_fr0; exact huPr_fr0),
    (by rw [dp_stack_addr_eq]; change rdW f5 _ = _
        rw [show rdW f5 _ = rdW f4 _ by unfold rdW MachineState.getMem; rw [hf5_mem],
            hff4 _ (hlt64_c _ (hfr_ok 1 (by decide)).1) (by have : W6_STACK_OFF = 512 := rfl; omega),
            show rdW f3 _ = rdW f2 _ by unfold rdW MachineState.getMem; rw [hf3_mem]]
        simpa only [Nat.mul_zero, Nat.add_zero, hrf1 .x10, hx10_d7] using hwf2),
    (by rw [dp_stack_addr_eq]; change rdW f5 _ = _; rw [hmf5 _ (hlt64_c _ (hfr_ok 3 (by decide)).1) (by have : W6_STACK_OFF = 512 := rfl; omega) (by have : W6_STACK_OFF = 512 := rfl; omega)]; rw [dp_stack_addr_eq] at huPr_fr3; exact huPr_fr3),
    (by rw [dp_stack_addr_eq]; change rdW f5 _ = _
        rw [show rdW f5 _ = rdW f4 _ by unfold rdW MachineState.getMem; rw [hf5_mem]]
        have hv := hwf4; rw [Nat.mul_zero, Nat.add_zero, hx9_f3, hrf2 .x10, hrf1 .x10, hx10_d7, hrf2 .x5, hrf1 .x5, hx5_d7v] at hv
        rw [hv]; exact bv64_sub (by omega)),
    (by rw [dp_stack_addr_eq]; change rdW f5 _ = _; rw [hmf5 _ (hlt64_c _ (hfr_ok 8 (by decide)).1) (by have : W6_STACK_OFF = 512 := rfl; omega) (by have : W6_STACK_OFF = 512 := rfl; omega)]; rw [dp_stack_addr_eq] at huPr_fr8; exact huPr_fr8),
    hreal_f5, W6CEValid.mono (by omega) (hfp_f5_dp.ceValid (by omega) hce_uPr), hfp_f5_dp⟩

/-- **Case 4 Recursive Invariants (`9 * 2^17` drop + `(3/4) * 2^925` ceiling):**
Derives `hC_cmp3`, `hC_ub3`, `hceil_blk3 (≤ (3/4) * 2^925)`, and `hceil_out3 (≤ 2^945)` for the
recursive call `ih s_eff`, keeping `DP_B`'s `2^925` / `2^945` invariants untouched. -/
theorem w14_dp_from20_case4_invs {n pos s_len s_eff : Nat} {st0 st3 : Core.State n n} {R0 : ℝ}
    (hse131 : 131 ≤ s_eff) (hse_lt : s_eff < s_len) (hs172 : s_len ≤ 172) (hstop : pos + s_len ≤ n)
    (hbdry0 : TargetBounds.Boundary st0) (hbdry3 : TargetBounds.Boundary st3)
    (_hR0_pos : 0 < R0)
    (hR0_lo : (1 - (2 : ℝ) ^ (-47 : Int)) * (((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s_eff : Rat) : ℝ) *
      (((D st3 ⟨pos + s_eff, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_eff : ℝ))) ≤ R0)
    (hR0_hi_s : R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * (((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s_len : Rat) : ℝ) *
      (((D st3 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ))))
    (hdrop3_9_8 : ∀ a' b', a' ≤ b' → b' < s_len → caBSq st3 pos a' ≤ (9 : ℝ) * (2 : ℝ) ^ (17 : Int) * caBSq st3 pos b')
    (hlast_2R : caBSq st3 pos (s_eff - 1) ≤ 2 * R0)
    (hceil_blk : ∀ t < s_len, caBSq st0 pos t ≤ ((3 : ℝ) / 4) * (2 : ℝ) ^ (925 : Nat))
    (hceil_out : ∀ j < n, (j < pos ∨ pos + s_len ≤ j) → caBSq st0 0 j ≤ (2 : ℝ) ^ (945 : Nat))
    (hC_ub : ((gammaBarRatCE180 s_len : Rat) : ℝ) *
      (((D st0 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ)) ≤
      ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ (172 - s_len) * (2 : ℝ) ^ (903 : Nat))
    (hspan_03 : BlockSubspaceSpan st0.b st3.b pos s_len)
    (hDout_03 : ∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D st3 j = D st0 j) :
    (((gammaBarRatCE180 s_eff : Rat) : ℝ) *
      (((D st3 ⟨pos + s_eff, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_eff : ℝ)) ≤
      ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) *
      (((gammaBarRatCE180 s_len : Rat) : ℝ) *
        (((D st3 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ)))) ∧
    (((gammaBarRatCE180 s_eff : Rat) : ℝ) *
      (((D st3 ⟨pos + s_eff, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_eff : ℝ)) ≤
      ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ (172 - s_eff) * (2 : ℝ) ^ (903 : Nat)) ∧
    (∀ t < s_eff, caBSq st3 pos t ≤ ((3 : ℝ) / 4) * (2 : ℝ) ^ (925 : Nat)) ∧
    (∀ j < n, (j < pos ∨ pos + s_eff ≤ j) → caBSq st3 0 j ≤ (2 : ℝ) ^ (945 : Nat)) := by
  have hratio_ge1 : (1 : ℝ) ≤ (1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int)) := by norm_num
  have h1m : (0 : ℝ) < 1 - (2 : ℝ) ^ (-47 : Int) := by norm_num
  have h4097_pos : (0 : ℝ) < ((4097 : ℝ) / 4096) ^ 2 := by positivity
  have hC_cmp3 : ((gammaBarRatCE180 s_eff : Rat) : ℝ) *
      (((D st3 ⟨pos + s_eff, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_eff : ℝ)) ≤
      ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) *
      (((gammaBarRatCE180 s_len : Rat) : ℝ) *
        (((D st3 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ))) := by
    have h1 : (1 - (2 : ℝ) ^ (-47 : Int)) * (((gammaBarRatCE180 s_eff : Rat) : ℝ) *
        (((D st3 ⟨pos + s_eff, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_eff : ℝ))) ≤
        (1 + (2 : ℝ) ^ (-47 : Int)) * (((gammaBarRatCE180 s_len : Rat) : ℝ) *
        (((D st3 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ))) := by
      have htr := hR0_lo.trans hR0_hi_s
      nlinarith only [htr, h4097_pos]
    rw [div_mul_eq_mul_div, le_div_iff₀' h1m]; linarith only [h1]
  have hC_st3_eq : ((gammaBarRatCE180 s_len : Rat) : ℝ) *
      (((D st3 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ)) =
      ((gammaBarRatCE180 s_len : Rat) : ℝ) *
      (((D st0 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ)) := by
    rw [hDout_03 ⟨pos + s_len, by omega⟩ (Or.inr le_rfl), hDout_03 ⟨pos, by omega⟩ (Or.inl le_rfl)]
  have hC_ub3 : ((gammaBarRatCE180 s_eff : Rat) : ℝ) *
      (((D st3 ⟨pos + s_eff, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_eff : ℝ)) ≤
      ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ (172 - s_eff) * (2 : ℝ) ^ (903 : Nat) := by
    have h1 := hC_cmp3.trans (mul_le_mul_of_nonneg_left (hC_st3_eq.le.trans hC_ub) (by positivity))
    rw [← mul_assoc, ← pow_succ'] at h1
    have hp : ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ (172 - s_len + 1) ≤
        ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ (172 - s_eff) :=
      pow_le_pow_right₀ hratio_ge1 (by omega)
    exact h1.trans (mul_le_mul_of_nonneg_right hp (by positivity))
  have hR0_le : R0 ≤ ((11 : ℝ) / 10) * (2 : ℝ) ^ (903 : Nat) := by
    have h1 : R0 ≤ ((1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2) *
        (((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ (172 - s_len) * (2 : ℝ) ^ (903 : Nat)) := by
      have h0 : R0 ≤ ((1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2) *
          (((gammaBarRatCE180 s_len : Rat) : ℝ) *
            (((D st3 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ))) := by
        linarith only [hR0_hi_s]
      exact h0.trans (mul_le_mul_of_nonneg_left (hC_st3_eq.le.trans hC_ub) (by positivity))
    have hpow46 : ((1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2) *
        ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ (172 - s_len) ≤ (11 : ℝ) / 10 := by
      have hle48 : ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ (172 - s_len) ≤
          ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ (48 : Nat) :=
        pow_le_pow_right₀ hratio_ge1 (by omega)
      have hr_le : ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ≤ 1 + (1 : ℝ) / 1000 := by norm_num
      have h8 : (1 + (1 : ℝ) / 1000) ^ (8 : Nat) ≤ (1009 : ℝ) / 1000 := by norm_num
      have h48 : (1 + (1 : ℝ) / 1000) ^ (48 : Nat) ≤ (106 : ℝ) / 100 := by
        calc (1 + (1 : ℝ) / 1000) ^ (48 : Nat) = ((1 + (1 : ℝ) / 1000) ^ (8 : Nat)) ^ (6 : Nat) := by rw [← pow_mul]
          _ ≤ ((1009 : ℝ) / 1000) ^ (6 : Nat) := pow_le_pow_left₀ (by positivity) h8 6
          _ ≤ (106 : ℝ) / 100 := by norm_num
      have h2 := hle48.trans ((pow_le_pow_left₀ (by positivity) hr_le 48).trans h48)
      have h1p : (1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 ≤ (101 : ℝ) / 100 := by norm_num
      nlinarith only [h1p, h2]
    calc R0 ≤ (((1 + (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2) *
            ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ (172 - s_len)) * (2 : ℝ) ^ (903 : Nat) := by
            rw [mul_assoc]; exact h1
      _ ≤ ((11 : ℝ) / 10) * (2 : ℝ) ^ (903 : Nat) := mul_le_mul_of_nonneg_right hpow46 (by positivity)
  have hceil_blk3 : ∀ t < s_eff, caBSq st3 pos t ≤ ((3 : ℝ) / 4) * (2 : ℝ) ^ (925 : Nat) := fun t ht => by
    have hlast : caBSq st3 pos (s_eff - 1) ≤ ((11 : ℝ) / 5) * (2 : ℝ) ^ (903 : Nat) := by
      calc caBSq st3 pos (s_eff - 1) ≤ 2 * R0 := hlast_2R
        _ ≤ 2 * (((11 : ℝ) / 10) * (2 : ℝ) ^ (903 : Nat)) := mul_le_mul_of_nonneg_left hR0_le (by norm_num)
        _ = ((11 : ℝ) / 5) * (2 : ℝ) ^ (903 : Nat) := by rw [← mul_assoc]; congr 1; norm_num
    have hpow22 : (2 : ℝ) ^ (17 : Int) * (2 : ℝ) ^ (903 : Nat) = (1 : ℝ) / 32 * (2 : ℝ) ^ (925 : Nat) := by
      have h17 : (2 : ℝ) ^ (17 : Int) = (2 : ℝ) ^ (17 : Nat) := by norm_cast
      have h5 : (32 : ℝ) = (2 : ℝ) ^ (5 : Nat) := by norm_num
      have hadd : (2 : ℝ) ^ (925 : Nat) = (2 : ℝ) ^ (5 : Nat) * ((2 : ℝ) ^ (17 : Nat) * (2 : ℝ) ^ (903 : Nat)) := by
        rw [← pow_add, ← pow_add]
      rw [h17, hadd, ← h5]; ring
    have hmul : (9 : ℝ) * (2 : ℝ) ^ (17 : Int) * (((11 : ℝ) / 5) * (2 : ℝ) ^ (903 : Nat)) =
        ((99 : ℝ) / 160) * (2 : ℝ) ^ (925 : Nat) := by
      calc (9 : ℝ) * (2 : ℝ) ^ (17 : Int) * (((11 : ℝ) / 5) * (2 : ℝ) ^ (903 : Nat))
          = (9 : ℝ) * ((11 : ℝ) / 5) * ((2 : ℝ) ^ (17 : Int) * (2 : ℝ) ^ (903 : Nat)) := by ring
        _ = (9 : ℝ) * ((11 : ℝ) / 5) * ((1 : ℝ) / 32 * (2 : ℝ) ^ (925 : Nat)) := by rw [hpow22]
        _ = ((99 : ℝ) / 160) * (2 : ℝ) ^ (925 : Nat) := by ring
    calc caBSq st3 pos t ≤ (9 : ℝ) * (2 : ℝ) ^ (17 : Int) * caBSq st3 pos (s_eff - 1) :=
          hdrop3_9_8 t (s_eff - 1) (by omega) (by omega)
      _ ≤ (9 : ℝ) * (2 : ℝ) ^ (17 : Int) * (((11 : ℝ) / 5) * (2 : ℝ) ^ (903 : Nat)) :=
          mul_le_mul_of_nonneg_left hlast (by positivity)
      _ = ((99 : ℝ) / 160) * (2 : ℝ) ^ (925 : Nat) := hmul
      _ ≤ ((3 : ℝ) / 4) * (2 : ℝ) ^ (925 : Nat) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hceil_out3 : ∀ j < n, (j < pos ∨ pos + s_eff ≤ j) → caBSq st3 0 j ≤ (2 : ℝ) ^ (945 : Nat) := fun j hjn hout => by
    by_cases hmid : pos + s_eff ≤ j ∧ j < pos + s_len
    · have hlast_s : caBSq st3 pos (s_len - 1) ≤ ((3 : ℝ) / 4) * (2 : ℝ) ^ (925 : Nat) := by
        have hspan_bk : BlockSubspaceSpan st3.b st0.b pos s_len hstop :=
          w14_blockSubspaceSpan_symm_of_D hbdry0 hbdry3 hstop hspan_03 (hDout_03 ⟨pos + s_len, by omega⟩ (Or.inr le_rfl))
        have h1 := w14_block_last_gs_le_max_entry hbdry3 hbdry0 (by omega) hstop hspan_03.1
          (fun row hrow => by
            by_cases hrp : row.val < pos
            · refine ⟨fun idx => if idx.val = row.val then 1 else 0, fun col => ?_⟩
              rw [hspan_03.1 row hrp, Finset.sum_eq_single ⟨row.val, hrow⟩]
              · simp
              · intro idx _ hne; have hne' : idx.val ≠ row.val := fun h => hne (Fin.ext h); simp [hne']
              · intro h; exact absurd (Finset.mem_univ _) h
            · exact hspan_03.2 row (by omega) hrow)
          (fun row hrow => by
            by_cases hrp : row.val < pos
            · refine ⟨fun idx => if idx.val = row.val then 1 else 0, fun col => ?_⟩
              rw [hspan_bk.1 row hrp, Finset.sum_eq_single ⟨row.val, hrow⟩]
              · simp
              · intro idx _ hne; have hne' : idx.val ≠ row.val := fun h => hne (Fin.ext h); simp [hne']
              · intro h; exact absurd (Finset.mem_univ _) h
            · exact hspan_bk.2 row (by omega) hrow)
          (by positivity : (0 : ℝ) < ((3 : ℝ) / 4) * (2 : ℝ) ^ (925 : Nat))
          hceil_blk
        simpa only [caBSq, Nat.zero_add, show pos + (s_len - 1) = pos + s_len - 1 by omega] using h1
      have hj_eq : caBSq st3 0 j = caBSq st3 pos (j - pos) := by
        unfold caBSq
        have ha : pos + (j - pos) = j := by omega
        simp only [Nat.zero_add, ha]
      have hpow20 : (2 : ℝ) ^ (17 : Int) * (2 : ℝ) ^ (925 : Nat) = (1 : ℝ) / 8 * (2 : ℝ) ^ (945 : Nat) := by
        have h17 : (2 : ℝ) ^ (17 : Int) = (2 : ℝ) ^ (17 : Nat) := by norm_cast
        have h3 : (8 : ℝ) = (2 : ℝ) ^ (3 : Nat) := by norm_num
        have hadd : (2 : ℝ) ^ (945 : Nat) = (2 : ℝ) ^ (3 : Nat) * ((2 : ℝ) ^ (17 : Nat) * (2 : ℝ) ^ (925 : Nat)) := by
          rw [← pow_add, ← pow_add]
        rw [h17, hadd, ← h3]; ring
      have hmul : (9 : ℝ) * (2 : ℝ) ^ (17 : Int) * (((3 : ℝ) / 4) * (2 : ℝ) ^ (925 : Nat)) =
          ((27 : ℝ) / 32) * (2 : ℝ) ^ (945 : Nat) := by
        calc (9 : ℝ) * (2 : ℝ) ^ (17 : Int) * (((3 : ℝ) / 4) * (2 : ℝ) ^ (925 : Nat))
            = (9 : ℝ) * ((3 : ℝ) / 4) * ((2 : ℝ) ^ (17 : Int) * (2 : ℝ) ^ (925 : Nat)) := by ring
          _ = (9 : ℝ) * ((3 : ℝ) / 4) * ((1 : ℝ) / 8 * (2 : ℝ) ^ (945 : Nat)) := by rw [hpow20]
          _ = ((27 : ℝ) / 32) * (2 : ℝ) ^ (945 : Nat) := by ring
      rw [hj_eq]
      calc caBSq st3 pos (j - pos) ≤ (9 : ℝ) * (2 : ℝ) ^ (17 : Int) * caBSq st3 pos (s_len - 1) :=
            hdrop3_9_8 (j - pos) (s_len - 1) (by omega) (by omega)
        _ ≤ (9 : ℝ) * (2 : ℝ) ^ (17 : Int) * (((3 : ℝ) / 4) * (2 : ℝ) ^ (925 : Nat)) :=
            mul_le_mul_of_nonneg_left hlast_s (by positivity)
        _ = ((27 : ℝ) / 32) * (2 : ℝ) ^ (945 : Nat) := hmul
        _ ≤ 1 * (2 : ℝ) ^ (945 : Nat) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (2 : ℝ) ^ (945 : Nat) := one_mul _
    · have hca_eq : caBSq st3 0 j = caBSq st0 0 j := by
        unfold caBSq
        have hj0 : D st3 ⟨j, by omega⟩ = D st0 ⟨j, by omega⟩ := hDout_03 ⟨j, by omega⟩ (by dsimp only; omega)
        have hj1 : D st3 ⟨j + 1, by omega⟩ = D st0 ⟨j + 1, by omega⟩ := hDout_03 ⟨j + 1, by omega⟩ (by dsimp only; omega)
        simp only [Nat.zero_add, hj0, hj1]
      rw [hca_eq]; exact hceil_out j hjn (by omega)
  exact ⟨hC_cmp3, hC_ub3, hceil_blk3, hceil_out3⟩

/-- **Case 4 Post-Recursion Hermite Bound (`hbd4`):**
Combines `ht_Dout`, `hC_cmp3`, and `ht_ub` from `ih s_eff` into the `s_len`-level bound. -/
theorem w14_dp_from20_case4_hbd4 {n pos s_len s_eff : Nat} {st3 stOut : Core.State n n}
    (hse131 : 131 ≤ s_eff) (hse_lt : s_eff < s_len) (hs172 : s_len ≤ 172) (hstop : pos + s_len ≤ n)
    (hbdry3 : TargetBounds.Boundary st3)
    (ht_Dout : ∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_eff ≤ j.1) → D stOut j = D st3 j)
    (hC_cmp3 : ((gammaBarRatCE180 s_eff : Rat) : ℝ) *
      (((D st3 ⟨pos + s_eff, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_eff : ℝ)) ≤
      ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) *
      (((gammaBarRatCE180 s_len : Rat) : ℝ) *
        (((D st3 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ))))
    (ht_ub : ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) ≤
      enumTopFactor 172 * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s_eff *
      ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s_eff : Rat) : ℝ) *
      (((D stOut ⟨pos + s_eff, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_eff : ℝ))) :
    ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) ≤
      enumTopFactor 172 * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s_len *
      ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s_len : Rat) : ℝ) *
      (((D stOut ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ)) := by
  have hDf3_pos : ∀ q (hqs : q ≤ s_len), (0 : ℝ) < ((D st3 ⟨pos + q, by omega⟩ : Int) : ℝ) := fun q hq => by
    exact_mod_cast (hbdry3.determinant ⟨pos + q, by omega⟩).1
  have hratio_ge1 : (1 : ℝ) ≤ (1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int)) := by norm_num
  have hD_se : D stOut ⟨pos + s_eff, by omega⟩ = D st3 ⟨pos + s_eff, by omega⟩ := ht_Dout ⟨pos + s_eff, by omega⟩ (Or.inr le_rfl)
  have hD_0 : D stOut ⟨pos, by omega⟩ = D st3 ⟨pos, by omega⟩ := ht_Dout ⟨pos, by omega⟩ (Or.inl le_rfl)
  have hD_s : D stOut ⟨pos + s_len, by omega⟩ = D st3 ⟨pos + s_len, by omega⟩ := ht_Dout ⟨pos + s_len, by omega⟩ (Or.inr (by dsimp; omega))
  rw [hD_se, hD_0] at ht_ub; rw [hD_s, hD_0]
  have h1 : ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ) ≤
      enumTopFactor 172 * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s_eff *
      ((4097 : ℝ) / 4096) ^ 2 * (((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) *
        (((gammaBarRatCE180 s_len : Rat) : ℝ) * (((D st3 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ)))) := by
    have hcoeff_nn : (0 : ℝ) ≤ enumTopFactor 172 * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s_eff * ((4097 : ℝ) / 4096) ^ 2 :=
      mul_nonneg (mul_nonneg (enumTopFactor_pos 172).le (by positivity)) (by positivity)
    rw [mul_assoc _ ((gammaBarRatCE180 s_eff : Rat) : ℝ)] at ht_ub
    exact ht_ub.trans (mul_le_mul_of_nonneg_left hC_cmp3 hcoeff_nn)
  have hp : ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ (s_eff + 1) ≤
      ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s_len :=
    pow_le_pow_right₀ hratio_ge1 (by omega)
  have hnn : 0 ≤ ((gammaBarRatCE180 s_len : Rat) : ℝ) *
      (((D st3 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ)) :=
    mul_nonneg (gammaBarRatCE180_pos_real (by omega) (by omega)).le
      (Real.rpow_pos_of_pos (div_pos (hDf3_pos s_len le_rfl) (hDf3_pos 0 (Nat.zero_le _))) _).le
  have h2 : enumTopFactor 172 * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s_eff *
      ((4097 : ℝ) / 4096) ^ 2 * (((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) *
        (((gammaBarRatCE180 s_len : Rat) : ℝ) * (((D st3 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ)))) =
      enumTopFactor 172 * ((4097 : ℝ) / 4096) ^ 2 * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ (s_eff + 1) *
      (((gammaBarRatCE180 s_len : Rat) : ℝ) * (((D st3 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ))) := by
    rw [pow_succ]; ring
  rw [h2] at h1
  have h3 := h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (mul_nonneg (enumTopFactor_pos 172).le (by positivity))) hnn)
  exact h3.trans (le_of_eq (by ring))

/-! === END SPLICE === -/

/-- Dispatch step `205` not-taken (`2 ≤ s_eff`): `d4` (`base + 205`) → `d5` (`base + 206`). -/
private theorem w14_dp_from20_step205_nt_at {maxDim S a b p k s_len s_eff : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hs172 : s_len ≤ 172)
    (hse2 : 2 ≤ s_eff) (hse_le : s_eff ≤ s_len)
    (hslTop : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTopDP) (w14SolveBlockTopDPCode (w14EntryBase cfg1) 130 25))
    (d4 : State)
    (hd4_pc : d4.pc = pcAt (w14EntryBase cfg1 + w14OffTopDP + 205))
    (hx10_d4 : d4.getReg .x10 = BitVec.ofNat 64 s_eff)
    (hx5_d4 : d4.getReg .x5 = signExtend12 (2 : BitVec 12)) :
    let regs1 := w6ExtRegs cfg1 p k S a b
    ∃ d5,
      GuardedRuns regs1 (w6Image cfg1) d4 d5 1 1 ∧
      d5.pc = pcAt (w14EntryBase cfg1 + w14OffTopDP + 206) ∧
      d5.mem = d4.mem ∧
      ∀ r, d5.getReg r = d4.getReg r := by
  intro regs1
  have hf205 : fetch (w6Image cfg1) d4 = some ((w14SolveBlockTopDPCode 0 0 0)[205]'(by rw [w14SolveBlockTopDPCode_length]; decide)) := by
    have h := fetch_of_slice hslTop (k := 205) (by rw [w14SolveBlockTopDPCode_length]; decide) hd4_pc
    rwa [dp_static_idx_eq (w14EntryBase cfg1) 130 25 205 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at h
  obtain ⟨d5, r205, hd5_pc, hd5_mem, hrd5⟩ := step_blt_nt_ex (regions := regs1) hf205 hd4_pc
    (by rw [hx10_d4, hx5_d4, show signExtend12 (2 : BitVec 12) = BitVec.ofNat 64 2 from signExtend12_ofNat_lt (by decide),
            bv64_toInt_small (a := s_eff) (by clear * - hse_le hs172; omega), bv64_toInt_small (a := 2) (by decide)]; clear * - hse2; omega)
  exact ⟨d5, r205, by simpa only [Nat.add_assoc] using hd5_pc, hd5_mem, hrd5⟩

/-- Dispatch steps `206` not-taken (`s_eff < s_len`) + `207` (`x5 := 130`): `d5` (`base + 206`) → `d7` (`base + 208`). -/
private theorem w14_dp_from20_step206_207_at {maxDim S a b p k s_len s_eff : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hs172 : s_len ≤ 172)
    (hse_lt : s_eff < s_len)
    (hslTop : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTopDP) (w14SolveBlockTopDPCode (w14EntryBase cfg1) 130 25))
    (d5 : State)
    (hd5_pc : d5.pc = pcAt (w14EntryBase cfg1 + w14OffTopDP + 206))
    (hx10_d5 : d5.getReg .x10 = BitVec.ofNat 64 s_eff)
    (hx6_d5 : d5.getReg .x6 = BitVec.ofNat 64 s_len) :
    let regs1 := w6ExtRegs cfg1 p k S a b
    ∃ d7,
      GuardedRuns regs1 (w6Image cfg1) d5 d7 2 2 ∧
      d7.pc = pcAt (w14EntryBase cfg1 + w14OffTopDP + 208) ∧
      d7.mem = d5.mem ∧
      d7.getReg .x5 = BitVec.ofNat 64 130 ∧
      ∀ r, r ≠ .x5 → d7.getReg r = d5.getReg r := by
  intro regs1
  have hf206 : fetch (w6Image cfg1) d5 = some ((w14SolveBlockTopDPCode 0 0 0)[206]'(by rw [w14SolveBlockTopDPCode_length]; decide)) := by
    have h := fetch_of_slice hslTop (k := 206) (by rw [w14SolveBlockTopDPCode_length]; decide) hd5_pc
    rwa [dp_static_idx_eq (w14EntryBase cfg1) 130 25 206 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at h
  obtain ⟨d6, r206, hd6_pc, hd6_mem, hrd6⟩ := step_bge_nt_ex (regions := regs1) hf206 hd5_pc
    (by rw [hx10_d5, hx6_d5, bv64_toInt_small (a := s_eff) (by clear * - hse_lt hs172; omega),
            bv64_toInt_small (a := s_len) (by clear * - hs172; omega)]; clear * - hse_lt; omega)
  have hf207 : fetch (w6Image cfg1) d6 = some (.base (.ADDI .x5 .x0 (BitVec.ofNat 12 130))) := by
    have h := fetch_of_slice hslTop (k := 207) (by rw [w14SolveBlockTopDPCode_length]; decide) (by simpa only [Nat.add_assoc] using hd6_pc)
    rwa [dp_slot_207 (w14EntryBase cfg1) 130 25] at h
  obtain ⟨d7, r207, hd7_pc, hd7_mem, hx5_d7, hrd7⟩ := step_li12_ex (regions := regs1) hf207 (by simpa only [Nat.add_assoc] using hd6_pc) (by decide)
  exact ⟨d7, r206.thenDo r207, by simpa only [Nat.add_assoc] using hd7_pc, hd7_mem.trans hd6_mem,
    by rw [hx5_d7, signExtend12_ofNat_lt (by decide)], fun r hr => (hrd7 r hr).trans (hrd6 r)⟩

private theorem w14DP2_cy_case1 {body cap s1 s2 s3 : Nat}
    (h1 : s1 ≤ body - W6_C_PREP - 500000) (h2 : s2 ≤ W6_C_PREP + 30) (h3 : s3 ≤ 20)
    (hb : W6_C_PREP + 500000 ≤ body) : s1 + s2 + s3 ≤ body + cap - 25 := by omega

private theorem w14DP2_cy_case2 {body cap ecap s1 s2 s3 : Nat}
    (h1 : s1 ≤ body - W6_C_PREP - 500000) (h2 : s2 ≤ W6_C_PREP + 30) (h3 : s3 ≤ ecap + W6_C_EUCLID + 3010)
    (hm : ecap + W6_C_EUCLID + 1000000 ≤ cap) (hb : W6_C_PREP + 500000 ≤ body) :
    s1 + s2 + 1 + s3 ≤ body + cap - 25 := by omega

private theorem w14DP2_cy_case34 {body cap rcap s1 s2 s3 extra : Nat}
    (h1 : s1 ≤ body - W6_C_PREP - 500000) (h2 : s2 ≤ W6_C_PREP + 30) (h3 : s3 ≤ rcap + extra)
    (hex : extra ≤ 100) (hm : rcap ≤ cap) (hb : W6_C_PREP + 500000 ≤ body) :
    s1 + s2 + 3 + s3 ≤ body + cap - 25 := by omega

private theorem w14DP2_cy_case4 {body cap rcap s1 s2 s3 : Nat}
    (h1 : s1 ≤ body - W6_C_PREP - 500000) (h2 : s2 ≤ W6_C_PREP + 30) (h3 : s3 ≤ rcap - 25)
    (hm : rcap ≤ cap) (hb : W6_C_PREP + 500000 ≤ body) :
    s1 + s2 + 3 + 5 + s3 ≤ body + cap - 25 := by omega

/-- Strong induction on `131 ≤ s_len ≤ 172` certifying `base + 20 .. base + 223 → retPC`! -/
theorem w14_dp_from20_at {maxDim S a b p k n pos s_len sp : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hb0 : cfg1.b0 = 45) (hb1 : cfg1.b1 = 90) (hb2 : cfg1.b2 = 114) (htIn : cfg1.tInner = 25)
    (hbeta_ge : 172 ≤ cfg1.beta) (hbeta172 : cfg1.beta ≤ 172) (hbeta45 : 45 ≤ cfg1.beta)
    (hn : n ≤ 1024) (hs131 : 131 ≤ s_len) (hs172 : s_len ≤ 172) (hstop : pos + s_len ≤ n)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2)
    (hslTramp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTramp) w14TrampCode)
    (hslNest : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffEntryLoop) (w14NestedHandlerCode (w14EntryBase cfg1)))
    (hslUnpkR : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffUnpackRows) w14UnpackBlockRowsCode)
    (hslPackR : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffPackRows) w14PackBlockRowsCode)
    (hslSvp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualSvp) (w14DualSvpModeBCode (w14EntryBase cfg1)))
    (hslHkz : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualHkz) (w14DualHkzCode (w14EntryBase cfg1)))
    (hslTop : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTopDP) (w14SolveBlockTopDPCode (w14EntryBase cfg1) 130 25))
    (hslLib : W14LibSlices (w6Image cfg1) (w14EntryBase cfg1 + w14OffLib))
    (hslEucl : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffEuclid) Compressor.Adapters.dualEuclidCode)
    (st_floor : Core.State n n) (s_orig : Nat) (hstop_orig : pos + s_orig ≤ n)
    (hbdry_floor : TargetBounds.Boundary st_floor)
    (hfloor_orig : ∀ t < s_orig, ((2 : ℝ) ^ (223 : Nat))⁻¹ ≤ caBSq st_floor pos t)
    (hs_orig : s_len ≤ s_orig)
    (st0 : Core.State n n) (vals0 : Heap) (s0 : State) (retPC : Word)
    (hspan_floor : BlockSubspaceSpan st_floor.b st0.b pos s_orig)
    (hceil_blk : ∀ t < s_len, caBSq st0 pos t ≤ ((3 : ℝ) / 4) * (2 : ℝ) ^ (925 : Nat))
    (hceil_out : ∀ j < n, (j < pos ∨ pos + s_len ≤ j) → caBSq st0 0 j ≤ (2 : ℝ) ^ (945 : Nat))
    (hC_ub : ((gammaBarRatCE180 s_len : Rat) : ℝ) *
      (((D st0 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ)) ≤
      ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ (172 - s_len) * (2 : ℝ) ^ (903 : Nat))
    (hpc : s0.pc = pcAt (w14EntryBase cfg1 + w14OffTopDP + 20))
    (hx28 : s0.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx29 : s0.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hslot2 : s0.getMem (slotAddress (w6Heap cfg1 p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN : s0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hsp_m : s0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hfr_pos : s0.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 0) = BitVec.ofNat 64 pos)
    (hfr_s : s0.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 1) = BitVec.ofNat 64 s_len)
    (hfr_b2 : s0.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 3) = BitVec.ofNat 64 130)
    (hfr_m : s0.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 4) = BitVec.ofNat 64 (s_len - 130))
    (hfr_ret : s0.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 8) = retPC)
    (hret_even : retPC &&& ~~~1#64 = retPC)
    (hreal : Realizes s0 (w6Heap cfg1 p k a b) vals0)
    (hview : Controller64.NativeView (project vals0) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants vals0)
    (hred0 : PrefixSizeReduced st0.b pos)
    (hce : W6CEValid s0 (w6Heap cfg1 p k a b) cfg1.beta)
    (hx30 : s0.getReg .x30 = BitVec.ofNat 64 n) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    ∃ t stp cy valsOut stOut,
      Cps (w6Image cfg1) (some regs1) s0 t stp cy ∧
      t.pc = retPC ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      t.getReg .x30 = s0.getReg .x30 ∧
      Realizes t heap1 valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      PrefixSizeReduced stOut.b (pos + 2) ∧
      (∀ bound (hb1' : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan st0.b stOut.b pos (bound - pos)) ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stOut j = D st0 j) ∧
      ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) ≤
        enumTopFactor 172 * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s_len *
        ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s_len : Rat) : ℝ) *
        (((D stOut ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ)) ∧
      t.getMem (w6CtrlAddr heap1 CTRL_SP) = BitVec.ofNat 64 (sp - 1) ∧
      W14DPPreserved heap1 (sp - 1) s0 t ∧
      stp ≤ w14C_TOP s_len - 25 ∧ cy ≤ w14C_TOP s_len - 25 := by
  induction s_len using Nat.strong_induction_on generalizing st0 vals0 s0 with
  | ind s_len ih =>
    intro heap1 regs1
    -- Prologue Part A (`20..183`): LLL + Stage A + D+P loop + `9 * 2^17` drop bound
    obtain ⟨uP, st13, cy13, vals3, st3, c13, huP_pc, huP_28, huP_29, huP_30, hreal3, hview3, hbdry3, hconst3,
      hred3, hspan_03, hgd_03, hlat_03, hDout_03, hDP_inv, hdrop3_9_8, huP_sp, huP_fr, hfp_toP, hst13, hcy13⟩ :=
      w14_dp_from20_to183_at hw hkp hp hb0 hb1 hb2 htIn hbeta_ge hbeta172 hbeta45 hn hs131 hs172 hstop hsp1 hsp2
        hslTramp hslNest hslUnpkR hslPackR hslSvp hslHkz hslTop hslLib hslEucl
        st_floor s_orig hstop_orig hbdry_floor hfloor_orig hs_orig st0 vals0 s0
        hspan_floor hceil_blk hceil_out hpc hx28 hx29 hslot2 hctrlN hsp_m hfr_pos hfr_s hfr_b2 hfr_m
        hreal hview hbdry hconst hred0 hce hx30
    -- Prologue Part B (`183..205`): FP128 prep + load `s_eff`/`s_len` into `d4`
    obtain ⟨uPr, d4, stP2, cyP2, R0, s_eff, cP2, hd4_pc, hmd4, hx10_d4, hx6_d4, hx5_d4, hx4_d4, hx2_d4,
      hx28_d4, hx29_d4, hx30_d4', hse1, ⟨hse_le, hR0_pos, hR0_lo, hR0_all, hlast_2R, hB_uPr, hM_uPr,
      hreal_uPr, hfp_P_Pr, huPr_sp, huPr_pos, huPr_se, huPr_top, huPr_fr0, _, huPr_fr3, huPr_fr8, hstP2, hcyP2⟩⟩ :=
      w14_dp_from20_prep_at hw hkp hp hn hs131 hs172 hstop hsp1 hsp2 hslTop st3 vals3 uP retPC
        huP_pc huP_28 huP_29 huP_sp
        ((huP_fr 0 (by decide) (by decide) (by decide)).trans hfr_pos)
        ((huP_fr 1 (by decide) (by decide) (by decide)).trans hfr_s)
        ((huP_fr 3 (by decide) (by decide) (by decide)).trans hfr_b2)
        ((huP_fr 8 (by decide) (by decide) (by decide)).trans hfr_ret)
        hreal3 hview3 hbdry3 hred3 (W6CEValid.mono (by clear * - hs172 hbeta_ge; omega) (hfp_toP.ceValid (by clear * - hbeta172; omega) hce)) hdrop3_9_8
    have cToD4 := c13.trans cP2
    have hfp_uPr : W14DPPreserved heap1 (sp - 1) s0 uPr := hfp_toP.trans hfp_P_Pr
    have hx30_d4 : d4.getReg .x30 = s0.getReg .x30 := hx30_d4'.trans huP_30
    have hslot2_uPr : uPr.getMem (slotAddress heap1 2) = BitVec.ofNat 64 n := (hfp_uPr.1 2 (by simp)).trans hslot2
    have hctrlN_uPr : uPr.getMem (w6CtrlAddr heap1 CTRL_N) = BitVec.ofNat 64 n :=
      (hfp_uPr.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hctrlN
    have hce_uPr : W6CEValid uPr heap1 cfg1.beta := hfp_uPr.ceValid (by clear * - hbeta172; omega) hce
    have hbody_tot : W6_C_PREP + 500000 ≤ w14DP_body s_len := by unfold w14DP_body; dsimp only; clear * -; omega
    have hrec := w14C_TOP_gt130 hs131
    -- Case 1: `s_eff < 2` (`s_eff = 1`)
    by_cases hse_lt2 : s_eff < 2
    · obtain ⟨t, st1, cy1, c1, ht_pc, ht_28, ht_29, ht_30, ht_real, hbd1, ht_sp, ht_fp, hst1, hcy1⟩ :=
        w14_dp_from20_case1_at hw hkp hp hs131 hs172 hstop hsp1 hsp2 hse1 hse_lt2 hslTop
          st3 vals3 uPr d4 retPC R0 hd4_pc hmd4 hx10_d4 hx5_d4 hx28_d4 hx29_d4
          huPr_sp huPr_fr8 hret_even hreal_uPr hbdry3 hR0_lo (hR0_all s_len (by clear * - hs131; omega) le_rfl)
      exact ⟨t, _, _, vals3, st3, cToD4.trans c1, ht_pc, ht_28, ht_29, ht_30.trans hx30_d4,
        ht_real, hview3, hbdry3, hconst3, hred3.mono (by clear * - hs131; omega), hspan_03, hgd_03, hlat_03, hDout_03,
        hbd1, ht_sp, hfp_uPr.trans ht_fp,
        by rw [hrec]; exact w14DP2_cy_case1 hst13 hstP2 hst1 hbody_tot,
        by rw [hrec]; exact w14DP2_cy_case1 hcy13 hcyP2 hcy1 hbody_tot⟩
    -- Otherwise `2 ≤ s_eff`: step `205` (not taken) → `d5`
    have hse2 : 2 ≤ s_eff := by clear * - hse_lt2; omega
    obtain ⟨d5, r205, hd5_pc, hd5_mem, hrd5⟩ :=
      w14_dp_from20_step205_nt_at hw hs172 hse2 hse_le hslTop d4 hd4_pc hx10_d4 hx5_d4
    have hmd5 : d5.mem = uPr.mem := hd5_mem.trans hmd4
    have hx30_d5 : d5.getReg .x30 = s0.getReg .x30 := (hrd5 .x30).trans hx30_d4
    -- Case 2: `s_len ≤ s_eff` (`s_eff = s_len`)
    by_cases hse_ge : s_len ≤ s_eff
    · have hse_eq : s_eff = s_len := by clear * - hse_le hse_ge; omega
      have hR0_lo_s : (1 - (2 : ℝ) ^ (-47 : Int)) * ((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s_len : Rat) : ℝ) *
          (((D st3 ⟨pos + s_len, by clear * - hstop; omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by clear * - hstop; omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ)) ≤ R0 := by
        simpa only [hse_eq] using hR0_lo
      have hlast_s : caBSq st3 pos (s_len - 1) ≤ 2 * R0 := by
        simpa only [hse_eq] using hlast_2R hse2
      obtain ⟨t, stE, cyE, valsOut, stOut, cE, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
        ht_red, ht_span, ht_det, ht_lat, ht_Dout, hbd2, ht_sp, ht_fp, hstE, hcyE⟩ :=
        w14_dp_from20_case2_at hw hkp hp hn hs131 hs172 hstop hsp1 hsp2 hslTop
          st3 vals3 uPr d5 retPC R0 hd5_pc hmd5
          (by rw [hrd5 .x10, hx10_d4, hse_eq]) ((hrd5 .x6).trans hx6_d4)
          ((hrd5 .x4).trans hx4_d4) ((hrd5 .x28).trans hx28_d4) ((hrd5 .x29).trans hx29_d4)
          hslot2_uPr hctrlN_uPr huPr_pos (by rw [huPr_se, hse_eq]) huPr_top huPr_sp huPr_fr8 hret_even
          hreal_uPr hview3 hbdry3 hconst3 hred3 hDP_inv hdrop3_9_8 hR0_pos hR0_lo_s hR0_all
          hlast_s (fun r hr => hB_uPr r (by clear * - hr hse_eq; omega))
          (fun i' j' hij hj => hM_uPr i' j' hij (by clear * - hj hse_eq; omega))
      have hmax : w14DPTopEnumCap s_len + W6_C_EUCLID + 1000000 ≤
          max (w14DPTopEnumCap s_len + W6_C_EUCLID + 1000000) (w14C_TOP (s_len - 1)) := le_max_left _ _
      exact ⟨t, _, _, valsOut, stOut, (cToD4.trans (guardedRuns_to_cps r205)).trans cE,
        ht_pc, ht_28, ht_29, ht_30.trans hx30_d5, ht_real, ht_view, ht_bdry, ht_const, ht_red,
        fun bound hb1' hb2' => (hspan_03 bound hb1' hb2').trans (ht_span bound hb1' hb2'),
        ht_det.trans hgd_03, fun v => (ht_lat v).trans (hlat_03 v),
        fun j hj => (ht_Dout j hj).trans (hDout_03 j hj), hbd2, ht_sp, hfp_uPr.trans ht_fp,
        by rw [hrec]; exact w14DP2_cy_case2 hst13 hstP2 hstE hmax hbody_tot,
        by rw [hrec]; exact w14DP2_cy_case2 hcy13 hcyP2 hcyE hmax hbody_tot⟩
    -- Otherwise `2 ≤ s_eff < s_len`: steps `206` (not taken) + `207` → `d7`
    have hse_lt : s_eff < s_len := by clear * - hse_le hse_ge; omega
    obtain ⟨d7, r206_7, hd7_pc, hd7_mem, hx5_d7v, hrd7⟩ :=
      w14_dp_from20_step206_207_at hw hs172 hse_lt hslTop d5 hd5_pc ((hrd5 .x10).trans hx10_d4) ((hrd5 .x6).trans hx6_d4)
    have hmd7 : d7.mem = uPr.mem := hd7_mem.trans hmd5
    have hx10_d7 : d7.getReg .x10 = BitVec.ofNat 64 s_eff := (hrd7 .x10 (by decide)).trans ((hrd5 .x10).trans hx10_d4)
    have hx4_d7 : d7.getReg .x4 = w6StackAddr heap1 (sp - 1) 0 := (hrd7 .x4 (by decide)).trans ((hrd5 .x4).trans hx4_d4)
    have hx2_d7 : d7.getReg .x2 = BitVec.ofNat 64 (sp - 1) := (hrd7 .x2 (by decide)).trans ((hrd5 .x2).trans hx2_d4)
    have hx28_d7 : d7.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) := (hrd7 .x28 (by decide)).trans ((hrd5 .x28).trans hx28_d4)
    have hx29_d7 : d7.getReg .x29 = BitVec.ofNat 64 heap1 := (hrd7 .x29 (by decide)).trans ((hrd5 .x29).trans hx29_d4)
    have hx30_d7 : d7.getReg .x30 = s0.getReg .x30 := (hrd7 .x30 (by decide)).trans hx30_d5
    have cToD7 := cToD4.trans (guardedRuns_to_cps (r205.thenDo r206_7))
    have hR0_lo_r : (1 - (2 : ℝ) ^ (-47 : Int)) * (((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s_eff : Rat) : ℝ) *
        (((D st3 ⟨pos + s_eff, by clear * - hse_le hstop; omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by clear * - hstop; omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_eff : ℝ))) ≤ R0 := by
      simpa only [mul_assoc] using hR0_lo
    have hR0_hi_r : R0 ≤ (1 + (2 : ℝ) ^ (-47 : Int)) * (((4097 : ℝ) / 4096) ^ 2 * ((gammaBarRatCE180 s_len : Rat) : ℝ) *
        (((D st3 ⟨pos + s_len, by clear * - hstop; omega⟩ : Int) : ℝ) / ((D st3 ⟨pos, by clear * - hstop; omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ))) := by
      simpa only [mul_assoc] using hR0_all s_len (by clear * - hs131; omega) le_rfl
    -- Case 3: `2 ≤ s_eff ≤ 130`
    by_cases hse130 : s_eff ≤ 130
    · obtain ⟨t, stC, cyC, valsOut, stOut, cC, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
        ht_red, ht_span, ht_det, ht_lat, ht_Dout, hbd3, ht_sp, ht_fp, hstC, hcyC⟩ :=
        w14_dp_from20_case3_at hw hkp hp hb0 hb1 hb2 htIn hn hs131 hs172 hstop hsp1 hsp2 hslTop
          hse2 hse130 hse_lt st3 vals3 uPr d7 retPC R0 hd7_pc hmd7 hx10_d7 hx5_d7v hx4_d7 hx2_d7 hx28_d7 hx29_d7
          hslot2_uPr hctrlN_uPr huPr_sp huPr_fr0 huPr_fr8 hret_even hreal_uPr hview3 hbdry3 hconst3 hred3
          (W6CEValid.mono (by clear * - hs172 hbeta_ge; omega) hce_uPr) hR0_pos hR0_lo_r hR0_hi_r
      have hch_le : w6C_Inner s_eff ≤ w14C_TOP (s_len - 1) := by
        rw [← w14C_TOP_le130 hse130]; exact w14C_TOP_mono (by clear * - hse_lt; omega)
      have hmax : w14C_TOP (s_len - 1) ≤ max (w14DPTopEnumCap s_len + W6_C_EUCLID + 1000000) (w14C_TOP (s_len - 1)) := le_max_right _ _
      exact ⟨t, _, _, valsOut, stOut, cToD7.trans cC, ht_pc, ht_28, ht_29, ht_30.trans hx30_d7,
        ht_real, ht_view, ht_bdry, ht_const, ht_red,
        fun bound hb1' hb2' => (hspan_03 bound hb1' hb2').trans (ht_span bound (by clear * - hse_le hb1'; omega) hb2'),
        ht_det.trans hgd_03, fun v => (ht_lat v).trans (hlat_03 v),
        fun j hj => (ht_Dout j (by clear * - hse_le hj; rcases hj with h|h <;> omega)).trans (hDout_03 j hj),
        hbd3, ht_sp, hfp_uPr.trans ht_fp,
        by rw [hrec]; exact w14DP2_cy_case34 hst13 hstP2 hstC (by decide) (hch_le.trans hmax) hbody_tot,
        by rw [hrec]; exact w14DP2_cy_case34 hcy13 hcyP2 hcyC (by decide) (hch_le.trans hmax) hbody_tot⟩
    -- Case 4: `131 ≤ s_eff < s_len` → shrink & recurse via `ih s_eff`!
    have hse131 : 131 ≤ s_eff := by clear * - hse130; omega
    obtain ⟨f5, rF, hf5_pc, hf5_28, hf5_29, hf5_30, hf5_slot2, hf5_N, hf5_sp, hf5_fr0, hf5_fr1, hf5_fr3, hf5_fr4, hf5_fr8,
      hreal_f5, hce_f5, hfp_f5⟩ :=
      w14_dp_from20_case4_step_at hw hkp hp hn hs131 hs172 hstop hsp1 hsp2 hslTop hse131 hse_lt
        vals3 uPr d7 retPC hd7_pc hmd7 hx10_d7 hx5_d7v hx4_d7 hx28_d7 hx29_d7
        hslot2_uPr hctrlN_uPr huPr_sp huPr_fr0 huPr_fr3 huPr_fr8 hreal_uPr (W6CEValid.mono (by clear * - hs172 hbeta_ge; omega) hce_uPr)
    have hspan_s : BlockSubspaceSpan st0.b st3.b pos s_len := by
      simpa only [Nat.add_sub_cancel_left] using hspan_03 (pos + s_len) le_rfl hstop
    obtain ⟨hC_cmp3, hC_ub3, hceil_blk3, hceil_out3⟩ :=
      w14_dp_from20_case4_invs hse131 hse_lt hs172 hstop hbdry hbdry3 hR0_pos hR0_lo_r hR0_hi_r
        hdrop3_9_8 (hlast_2R hse2) hceil_blk hceil_out hC_ub hspan_s hDout_03
    have hspan_floor3 : BlockSubspaceSpan st_floor.b st3.b pos s_orig :=
      hspan_floor.trans (by simpa only [Nat.add_sub_cancel_left] using hspan_03 (pos + s_orig) (by clear * - hs_orig; omega) hstop_orig)
    have hf5_30_s0 : f5.getReg .x30 = s0.getReg .x30 := hf5_30.trans hx30_d7
    obtain ⟨t, stR, cyR, valsOut, stOut, cR, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
      ht_red, ht_span, ht_det, ht_lat, ht_Dout, ht_ub, ht_sp, ht_fp, hstR, hcyR⟩ :=
      ih s_eff hse_lt hse131 (by clear * - hse_le hs172; omega) (by clear * - hse_le hstop; omega) (by clear * - hse_le hs_orig; omega) st3 vals3 f5
        hspan_floor3 hceil_blk3 hceil_out3 hC_ub3 hf5_pc hf5_28 hf5_29 hf5_slot2 hf5_N hf5_sp
        hf5_fr0 hf5_fr1 hf5_fr3 hf5_fr4 hf5_fr8 hreal_f5 hview3 hbdry3 hconst3 (hred3.mono (by clear * - hse_le; omega))
        (hfp_f5.ceValid (by clear * - hbeta172; omega) hce_uPr) (hf5_30_s0.trans hx30)
    have hbd4 := w14_dp_from20_case4_hbd4 hse131 hse_lt hs172 hstop hbdry3 ht_Dout hC_cmp3 ht_ub
    have hrec_le : w14C_TOP s_eff ≤ w14C_TOP (s_len - 1) := w14C_TOP_mono (by clear * - hse_lt; omega)
    have hmax : w14C_TOP (s_len - 1) ≤ max (w14DPTopEnumCap s_len + W6_C_EUCLID + 1000000) (w14C_TOP (s_len - 1)) := le_max_right _ _
    exact ⟨t, _, _, valsOut, stOut, (cToD7.trans (guardedRuns_to_cps rF)).trans cR,
      ht_pc, ht_28, ht_29, ht_30.trans hf5_30_s0, ht_real, ht_view, ht_bdry, ht_const, ht_red,
      fun bound hb1' hb2' => (hspan_03 bound hb1' hb2').trans (ht_span bound (by clear * - hse_le hb1'; omega) hb2'),
      ht_det.trans hgd_03, fun v => (ht_lat v).trans (hlat_03 v),
      fun j hj => (ht_Dout j (by clear * - hse_le hj; rcases hj with h|h <;> omega)).trans (hDout_03 j hj),
      hbd4, ht_sp, (hfp_uPr.trans hfp_f5).trans ht_fp,
      by rw [hrec]; exact w14DP2_cy_case4 hst13 hstP2 hstR (hrec_le.trans hmax) hbody_tot,
      by rw [hrec]; exact w14DP2_cy_case4 hcy13 hcyP2 hcyR (hrec_le.trans hmax) hbody_tot⟩

/-! ## Section 3: Master Entry `w14_solve_block_top_dp_spec` (`base + 0`, `sp = 0 → sp = 0`, `2 ≤ s_len ≤ 172`) -/

private theorem check_gammaBarCENum180_le_128 :
    (List.range' 2 171).all (fun s => decide (gammaBarCENum180 s ≤ 12800000)) = true := by decide

private theorem gammaBarRatCE180_le_128 {s : Nat} (h1 : 2 ≤ s) (h2 : s ≤ 172) :
    ((gammaBarRatCE180 s : Rat) : ℝ) ≤ (2 : ℝ) ^ (7 : Nat) := by
  have hle : gammaBarCENum180 s ≤ 12800000 := by
    have hmem : s ∈ List.range' 2 171 := List.mem_range'.mpr ⟨s - 2, by omega, by omega⟩
    exact of_decide_eq_true (List.all_eq_true.mp check_gammaBarCENum180_le_128 s hmem)
  have hq : gammaBarRatCE180 s ≤ 128 := by
    unfold gammaBarRatCE180
    rw [div_le_iff₀ (by norm_num : (0 : Rat) < 100000)]
    exact_mod_cast hle
  exact_mod_cast hq

private theorem w14_geom_mean_le_896 {n pos s_len : Nat} {st : Core.State n n}
    (hbdry : TargetBounds.Boundary st) (hs1 : 1 ≤ s_len) (hstop : pos + s_len ≤ n)
    (hceil : ∀ j < n, caBSq st 0 j ≤ (2 : ℝ) ^ (896 : Nat)) :
    (((D st ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ)) ≤
      (2 : ℝ) ^ (896 : Nat) := by
  have hDpos : ∀ q (hqs : q ≤ s_len), (0 : ℝ) < ((D st ⟨pos + q, by omega⟩ : Int) : ℝ) := fun q hq => by
    exact_mod_cast (hbdry.determinant ⟨pos + q, by omega⟩).1
  have hprod : ((D st ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st ⟨pos, by omega⟩ : Int) : ℝ) ≤ ((2 : ℝ) ^ (896 : Nat)) ^ s_len := by
    have hstep : ∀ q (hqs : q ≤ s_len), ((D st ⟨pos + q, by omega⟩ : Int) : ℝ) / ((D st ⟨pos, by omega⟩ : Int) : ℝ) ≤ ((2 : ℝ) ^ (896 : Nat)) ^ q := by
      intro q; induction q with
      | zero =>
        intro _
        have h0 : ((D st ⟨pos, by omega⟩ : Int) : ℝ) ≠ 0 := by simpa only [Nat.add_zero] using (hDpos 0 (Nat.zero_le _)).ne'
        simp only [Nat.add_zero, pow_zero, div_self h0, le_refl]
      | succ q' ih =>
        intro hq
        have h1 := ih (by omega)
        have h2 : ((D st ⟨pos + q' + 1, by omega⟩ : Int) : ℝ) / ((D st ⟨pos + q', by omega⟩ : Int) : ℝ) ≤ (2 : ℝ) ^ (896 : Nat) := by
          have hc := hceil (pos + q') (by omega)
          unfold caBSq at hc; rw [dif_pos (by omega)] at hc; simpa only [Nat.zero_add] using hc
        have hidx : D st ⟨pos + q' + 1, by omega⟩ = D st ⟨pos + (q' + 1), by omega⟩ :=
          congrArg (D st) (Fin.ext (show pos + q' + 1 = pos + (q' + 1) by omega))
        have hmul := mul_le_mul h1 h2 (div_nonneg (by rw [hidx]; exact (hDpos (q' + 1) (by omega)).le) (hDpos q' (by omega)).le) (by positivity)
        rw [← pow_succ] at hmul
        have hcancel : (((D st ⟨pos + q', by omega⟩ : Int) : ℝ) / ((D st ⟨pos, by omega⟩ : Int) : ℝ)) *
            (((D st ⟨pos + q' + 1, by omega⟩ : Int) : ℝ) / ((D st ⟨pos + q', by omega⟩ : Int) : ℝ)) =
            ((D st ⟨pos + (q' + 1), by omega⟩ : Int) : ℝ) / ((D st ⟨pos, by omega⟩ : Int) : ℝ) := by
          rw [hidx, mul_comm, div_mul_div_cancel₀ (hDpos q' (by omega)).ne']
        rwa [hcancel] at hmul
    exact hstep s_len le_rfl
  have hsR : (0 : ℝ) < (s_len : ℝ) := by exact_mod_cast (by omega : 0 < s_len)
  have hpow := Real.rpow_le_rpow (div_nonneg (hDpos s_len le_rfl).le (hDpos 0 (Nat.zero_le _)).le) hprod (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (s_len : ℝ))
  have hrhs : (((2 : ℝ) ^ (896 : Nat)) ^ s_len) ^ ((1 : ℝ) / (s_len : ℝ)) = (2 : ℝ) ^ (896 : Nat) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (896 : Nat)),
        mul_one_div_cancel hsR.ne', Real.rpow_one]
  rwa [hrhs] at hpow

theorem w14DP1_TOP_ge25 {s : Nat} (hs : 131 ≤ s) : 25 ≤ w14C_TOP s := by
  have h1 : 1000000 ≤ w14DP_body s := by unfold w14DP_body; exact Nat.le_add_left _ _
  rw [w14C_TOP_gt130 hs]
  exact (Nat.le_trans (by decide) h1).trans (Nat.le_add_right _ _)

/-- **Master Wave-14 Option-2 `DP-Pr` Top Block Solver (`w14SolveBlockTopDPCode`, `base + 0 → retPC`, `sp = 0 → sp = 0`):**
For ANY `2 ≤ s_len ≤ 172` and globally `99/100`-LLL-bounded state `st0` (`2^{-223} ≤ b^*_j^2 ≤ 2^{896}`):
- If `s_len ≤ 130`: tail-calls `w6_child_l3` (`LBL_fn_solve_block`, `isTop = false`) in `≤ w6C_Inner s_len + 4 ≤ w14C_TOP s_len + 10` cycles.
- If `131 ≤ s_len ≤ 172`: pushes frame `sp = 0`, executes `w14_dp_from20_at` (`Stage A 25 tours + D+P loop + FP128 prep + 4-way dispatch`),
  pops frame back to `sp = 0`, and proves the EXACT `EPS_TOP_172 = 73650` Hermite log bound required by `W14OuterSched` / `W14HermiteDim1024`,
  in `≤ w14C_TOP s_len + 10` steps and cycles! -/
theorem w14_solve_block_top_dp_spec {maxDim S a b p k n pos s_len : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hb0 : cfg1.b0 = 45) (hb1 : cfg1.b1 = 90) (hb2 : cfg1.b2 = 114) (htIn : cfg1.tInner = 25)
    (hbeta45 : 45 ≤ cfg1.beta) (hbeta_ge : 172 ≤ cfg1.beta) (hbeta172 : cfg1.beta ≤ 172)
    (hn : n ≤ 1024) (hs2 : 2 ≤ s_len) (hs172 : s_len ≤ 172) (hstop : pos + s_len ≤ n)
    (hslTramp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTramp) w14TrampCode)
    (hslNest : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffEntryLoop) (w14NestedHandlerCode (w14EntryBase cfg1)))
    (hslUnpkR : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffUnpackRows) w14UnpackBlockRowsCode)
    (hslPackR : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffPackRows) w14PackBlockRowsCode)
    (hslSvp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualSvp) (w14DualSvpModeBCode (w14EntryBase cfg1)))
    (hslHkz : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualHkz) (w14DualHkzCode (w14EntryBase cfg1)))
    (hslTop : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTopDP) (w14SolveBlockTopDPCode (w14EntryBase cfg1) 130 25))
    (hslLib : W14LibSlices (w6Image cfg1) (w14EntryBase cfg1 + w14OffLib))
    (hslEucl : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffEuclid) Compressor.Adapters.dualEuclidCode)
    (st0 : Core.State n n) (vals0 : Heap) (s0 : State) (retPC : Word)
    (hceil0 : ∀ j < n, caBSq st0 0 j ≤ (2 : ℝ) ^ (896 : Nat))
    (hfloor0 : ∀ t < s_len, ((2 : ℝ) ^ (223 : Nat))⁻¹ ≤ caBSq st0 pos t)
    (hpc : s0.pc = pcAt (w14EntryBase cfg1 + w14OffTopDP))
    (hret : s0.getReg .x1 = retPC) (hret_even : retPC &&& ~~~1#64 = retPC)
    (hx28 : s0.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx29 : s0.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hslot2 : s0.getMem (slotAddress (w6Heap cfg1 p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN : s0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hsp0 : s0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_SP) = 0#64)
    (hctrlPos : s0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_CUR_POS) = BitVec.ofNat 64 pos)
    (hctrlS : s0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_CUR_S) = BitVec.ofNat 64 s_len)
    (hctrlTop : s0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_CUR_IS_TOP) = 0#64)
    (hreal : Realizes s0 (w6Heap cfg1 p k a b) vals0)
    (hview : Controller64.NativeView (project vals0) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants vals0)
    (hred0 : PrefixSizeReduced st0.b pos)
    (hce : W6CEValid s0 (w6Heap cfg1 p k a b) cfg1.beta)
    (hx30 : s0.getReg .x30 = BitVec.ofNat 64 n) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    ∃ t stp cy valsOut stOut,
      Cps (w6Image cfg1) (some regs1) s0 t stp cy ∧
      t.pc = retPC ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      t.getReg .x30 = s0.getReg .x30 ∧
      Realizes t heap1 valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      PrefixSizeReduced stOut.b (pos + 2) ∧
      (∀ bound (hb1' : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan st0.b stOut.b pos (bound - pos)) ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stOut j = D st0 j) ∧
      Real.log (((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ)) ≤
        ((lnGbCENat180 s_len + EPS_TOP_172 : Nat) : ℝ) / (D24 : ℝ) +
        Real.log (((D stOut ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ)) / (s_len : ℝ) ∧
      t.getMem (w6CtrlAddr heap1 CTRL_SP) = 0#64 ∧
      W14DPPreserved heap1 0 s0 t ∧
      stp ≤ w14C_TOP s_len + 10 ∧ cy ≤ w14C_TOP s_len + 10 := by
  intro heap1 regs1
  let base := w14EntryBase cfg1 + w14OffTopDP
  have hs := hw.hs1
  have hb40 : base < 2 ^ 40 := by have := hs.entry_lt_2p20; unfold base w14OffTopDP; omega
  have hlt64_c : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → heap1 + W6_BASE_OFF + off < 2 ^ 64 := fun off hoff => by
    have h1 := hw.w14_space_lt hkp hp
    have h2 : W6_BASE_OFF + off < w14TotalScratchBytes := by
      unfold w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF CA_BASE_OFF W6_BASE_OFF CA_GUARD_BYTES; omega
    have h3 : heap1 = w6Heap cfg1 p k a b := rfl
    omega
  have hfr_ok : ∀ f < 16, W6_STACK_OFF + (0 * W6_FRAME_WORDS + f) * 8 + 8 ≤ W6_EXTRA_BYTES ∧
      (W6_STACK_OFF + (0 * W6_FRAME_WORDS + f) * 8) % 8 = 0 := fun f hf =>
    dp_stack_off_ok (sp1 := 0) (field := f) (by decide) hf
  have hfst : ∀ idx (hidx : idx < 225) (h1 : idx ≠ 1) (h13 : idx ≠ 13) (h29 : idx ≠ 29) (h44 : idx ≠ 44)
      (h66 : idx ≠ 66) (h76 : idx ≠ 76) (h100 : idx ≠ 100) (h134 : idx ≠ 134) (h148 : idx ≠ 148)
      (h160 : idx ≠ 160) (h171 : idx ≠ 171) (h181 : idx ≠ 181) (h195 : idx ≠ 195) (h207 : idx ≠ 207)
      (h216 : idx ≠ 216) (h221 : idx ≠ 221) (h223 : idx ≠ 223) (h224 : idx ≠ 224) (st : State),
      st.pc = pcAt (base + idx) →
      fetch (w6Image cfg1) st = some ((w14SolveBlockTopDPCode 0 0 0)[idx]'(by rw [w14SolveBlockTopDPCode_length]; omega)) := by
    intro idx hidx h1 h13 h29 h44 h66 h76 h100 h134 h148 h160 h171 h181 h195 h207 h216 h221 h223 h224 st hst
    have h := fetch_of_slice hslTop (k := idx) (by rw [w14SolveBlockTopDPCode_length]; omega) hst
    rwa [dp_static_idx_eq (w14EntryBase cfg1) 130 25 idx hidx h1 h13 h29 h44 h66 h76 h100 h134 h148 h160 h171 h181 h195 h207 h216 h221 h223 h224] at h
  -- Steps `0..1`: `x6 := CTRL_CUR_S = s_len`, `x5 := 130`!
  obtain ⟨a1, r0, ha1_pc, ha1_mem, hx6_a1, hra1⟩ := step_ld_buf_ex (regions := regs1)
    (hfst 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s0 (by simpa only [Nat.add_zero] using hpc))
    (by simpa only [Nat.add_zero] using hpc) (dp_ctrl_buf hw hkp hp 72 (by decide) (by decide) false) (i := 0) (by decide)
    (by rw [hx28, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
  have hf1 : fetch (w6Image cfg1) a1 = some (.base (.ADDI .x5 .x0 (BitVec.ofNat 12 130))) := by
    have h := fetch_of_slice hslTop (k := 1) (by rw [w14SolveBlockTopDPCode_length]; decide) (by simpa only [Nat.zero_add] using ha1_pc)
    rwa [dp_slot_1 (w14EntryBase cfg1) 130 25] at h
  obtain ⟨a2, r1, ha2_pc, ha2_mem, hx5_a2, hra2⟩ := step_li12_ex (regions := regs1) hf1 (by simpa only [Nat.zero_add] using ha1_pc) (by decide)
  have hx6_a2 : a2.getReg .x6 = BitVec.ofNat 64 s_len := by
    rw [hra2 .x6 (by decide), hx6_a1, Nat.mul_zero, Nat.add_zero]; unfold rdW; exact hctrlS
  have hx5_a2v : a2.getReg .x5 = BitVec.ofNat 64 130 := by rw [hx5_a2]; decide
  have hma2 : a2.mem = s0.mem := ha2_mem.trans ha1_mem
  by_cases hs130 : s_len ≤ 130
  · -- Branch A (`s_len ≤ 130`): `2 → 224 → LBL_fn_solve_block` (`w6_child_l3`, `sp = 0`, `isTop = false`)!
    obtain ⟨b1, r2, hb1_pc, hb1_mem, hrb1⟩ := step_bge_taken_ex (regions := regs1)
      (hfst 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) a2 (by simpa only [Nat.add_assoc, base] using ha2_pc))
      (by simpa only [Nat.add_assoc, base] using ha2_pc)
      (by rw [hx5_a2v, hx6_a2, bv64_toInt_small (a := 130) (by decide), bv64_toInt_small (a := s_len) (by omega)]; omega)
      (dp_pcAt_br base hb40 (by decide) (by decide))
    have hf224 : fetch (w6Image cfg1) b1 = some (w14JalAbs .x0 (w14EntryBase cfg1 + 3640) LBL_fn_solve_block) := by
      have h := fetch_of_slice hslTop (k := 224) (by rw [w14SolveBlockTopDPCode_length]; decide) hb1_pc
      rwa [dp_slot_224 (w14EntryBase cfg1) 130 25] at h
    have hb1_pc' : b1.pc = pcAt (w14EntryBase cfg1 + 3640) := by
      rw [show base + 224 = w14EntryBase cfg1 + 3640 by unfold base w14OffTopDP; omega] at hb1_pc; exact hb1_pc
    obtain ⟨b2, r224, hb2_pc, hb2_mem, hrb2⟩ := step_j_ex (regions := regs1) hf224 hb1_pc'
      (w14JalAbs_target (w14EntryBase cfg1 + 3640) LBL_fn_solve_block (by have := hs.entry_lt_2p20; omega) (by unfold LBL_fn_solve_block; decide))
    have hmb2 : b2.mem = s0.mem := hb2_mem.trans (hb1_mem.trans hma2)
    have hChild0 : W6ChildSpec cfg1 maxDim S a b p k n 0 130 w6C_Inner :=
      w6_child_l3 hs hkp hp hb0 hb1 hb2 htIn hn (by decide)
    obtain ⟨t, stC, cyC, valsOut, stOut, cC, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
      ht_red, ht_span, ht_det, ht_lat, ht_Dout, ht_svp, ht_sp, ht_slots, ht_ext, hstC, hcyC⟩ :=
      hChild0.call pos s_len hs2 hs130 hstop st0 vals0 b2 retPC hb2_pc
        ((hrb2 .x1).trans ((hrb1 .x1).trans ((hra2 .x1 (by decide)).trans ((hra1 .x1 (by decide)).trans hret)))) hret_even
        ((hrb2 .x28).trans ((hrb1 .x28).trans ((hra2 .x28 (by decide)).trans ((hra1 .x28 (by decide)).trans hx28))))
        ((hrb2 .x29).trans ((hrb1 .x29).trans ((hra2 .x29 (by decide)).trans ((hra1 .x29 (by decide)).trans hx29))))
        (by unfold MachineState.getMem; rw [hmb2]; exact hslot2)
        (by unfold MachineState.getMem; rw [hmb2]; exact hctrlN)
        (by unfold MachineState.getMem; rw [hmb2]; exact hsp0)
        (by unfold MachineState.getMem; rw [hmb2]; exact hctrlPos)
        (by unfold MachineState.getMem; rw [hmb2]; exact hctrlS)
        (by unfold MachineState.getMem; rw [hmb2]; exact hctrlTop)
        (realizes_of_memory hreal hmb2) hview hbdry hconst hred0
        (W6CEValid.mono (a := 130) (b := cfg1.beta) (by omega) (fun r hr1 hr2 => by unfold MachineState.getMem; rw [hmb2]; exact hce r hr1 hr2))
    -- Convert `W6ApproxSVP stOut pos s_len` → `Real.log (b_sq_out 0) ≤ (lnGbCENat180 s_len + EPS_TOP_172)/D24 + log(D_s/D_0)/s_len`!
    have hlog_bd : Real.log (((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ)) ≤
        ((lnGbCENat180 s_len + EPS_TOP_172 : Nat) : ℝ) / (D24 : ℝ) +
        Real.log (((D stOut ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ)) / (s_len : ℝ) := by
      let Dfun : Nat → ℝ := fun q => if hq : q ≤ s_len then ((D stOut ⟨pos + q, by omega⟩ : Int) : ℝ) else 1
      let μfun : Nat → Nat → ℝ := fun j i => if hj : j < s_len then if hi : i < s_len then
        ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs stOut.b) ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ : Rat) : ℝ) else 0 else 0
      have hDo_pos : ∀ q (hqs : q ≤ s_len), (0 : ℝ) < ((D stOut ⟨pos + q, by omega⟩ : Int) : ℝ) := fun q hq => by
        exact_mod_cast (ht_bdry.determinant ⟨pos + q, by omega⟩).1
      obtain ⟨v0, hv0_nz, hv0_le⟩ := w6_hermite_short_exists (s := s_len) (D := Dfun) (μ := μfun) hs2 (by omega)
        (fun q hq => by dsimp only [Dfun]; rw [dif_pos hq]; exact hDo_pos q hq)
        (fun i hi => by dsimp only [μfun]; rw [dif_pos hi, dif_pos hi, Hex.GramSchmidt.Int.coeffs_diag, Rat.cast_one])
      have hsvp_v := ht_svp hstop (fun u => v0 u.1) (by obtain ⟨l, hl, hne⟩ := hv0_nz; exact ⟨⟨l, hl⟩, hne⟩)
      have hproj_eq : (projectedNormSq stOut.b pos (pos + s_len) (fun u => v0 u.1) : ℝ) =
          ∑ i ∈ Finset.Ico 0 s_len, (Dfun (i + 1) / Dfun i) *
            ((v0 i : ℝ) + ∑ l ∈ Finset.Ico (i + 1) s_len, μfun l i * (v0 l : ℝ)) ^ 2 := by
        have hm := enumTruePartial_mul_eq_projectedNormSq (st0 := stOut) (pos := pos) (s_eff := s_len)
          ht_bdry (by omega) hstop (by norm_num : (0 : ℝ) < 1) v0
        rw [← hm]; unfold enumTruePartial enumTrueResidual; rw [one_mul]
        apply Finset.sum_congr rfl; intro i hi; rw [Finset.mem_Ico] at hi
        dsimp only [Dfun, μfun]; simp only [dif_pos (by omega : pos + i + 1 ≤ n), dif_pos (by omega : i + 1 ≤ s_len), dif_pos (by omega : i ≤ s_len), div_one, show pos + (i + 1) = pos + i + 1 by omega]
        congr 2; congr 1; apply Finset.sum_congr rfl; intro l hl; rw [Finset.mem_Ico] at hl
        simp only [dif_pos (by omega : pos + l < n), dif_pos (by omega : pos + i < n), dif_pos hl.2, dif_pos hi.2]
      rw [hproj_eq] at hsvp_v
      have hgb : gammaBarRatCE160 s_len = gammaBarRatCE180 s_len := by
        unfold gammaBarRatCE180 gammaBarRatCE160 gammaBarCENum180; rw [if_pos (by omega)]
      have hmul : ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) ≤
          (1 + (1 : ℝ) / 16384) * ((gammaBarRatCE180 s_len : Rat) : ℝ) *
          (((D stOut ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ)) := by
        have h1 := hsvp_v.trans (mul_le_mul_of_nonneg_left hv0_le (by norm_num))
        (try rw [hgb] at h1); dsimp only [Dfun] at h1
        simp only [dif_pos le_rfl, dif_pos (Nat.zero_le _), Nat.add_zero] at h1; linarith only [h1]
      have h16384 : (1 + (1 : ℝ) / 16384) ≤ Real.exp ((EPS_TOP_172 : ℝ) / (D24 : ℝ)) := by
        have h1 : (1 + (1 : ℝ) / 16384) ≤ 1 + (EPS_TOP_172 : ℝ) / (D24 : ℝ) := by unfold EPS_TOP_172 D24; norm_num
        exact h1.trans (by linarith only [Real.add_one_le_exp ((EPS_TOP_172 : ℝ) / (D24 : ℝ))])
      have hgb_exp : ((gammaBarRatCE180 s_len : Rat) : ℝ) ≤ Real.exp ((lnGbCENat180 s_len : ℝ) / (D24 : ℝ)) :=
        gammaBarRatCE180_le_exp_lnGbCENat180 hs2 (by omega)
      have hDr_pos : 0 < ((D stOut ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) :=
        div_pos (hDo_pos s_len le_rfl) (hDo_pos 0 (Nat.zero_le _))
      have hcomb : ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) ≤
          Real.exp (((lnGbCENat180 s_len + EPS_TOP_172 : Nat) : ℝ) / (D24 : ℝ) +
            Real.log (((D stOut ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ)) / (s_len : ℝ)) := by
        rw [Real.exp_add, Nat.cast_add, add_div, Real.exp_add, w14_exp_log_div_eq_rpow hDr_pos]
        · have hprod := mul_le_mul h16384 hgb_exp (gammaBarRatCE180_pos_real (by omega) (by omega)).le (Real.exp_pos _).le
          rw [mul_comm (Real.exp ((EPS_TOP_172 : ℝ) / (D24 : ℝ)))] at hprod
          exact hmul.trans (mul_le_mul_of_nonneg_right hprod (Real.rpow_pos_of_pos hDr_pos _).le)
      have hlhs_pos : 0 < ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) :=
        div_pos (hDo_pos 1 (by omega)) (hDo_pos 0 (Nat.zero_le _))
      have := Real.log_le_log hlhs_pos hcomb
      rwa [Real.log_exp] at this
    have hcy_eq : w14C_TOP s_len = w6C_Inner s_len := w14C_TOP_le130 hs130
    refine ⟨t, _, _, valsOut, stOut, (guardedRuns_to_cps (((r0.thenDo r1).thenDo r2).thenDo r224)).trans cC,
      ht_pc, ht_28, ht_29, ht_30.trans ((hrb2 .x30).trans ((hrb1 .x30).trans ((hra2 .x30 (by decide)).trans (hra1 .x30 (by decide))))),
      ht_real, ht_view, ht_bdry, ht_const, ht_red, ht_span, ht_det, ht_lat, ht_Dout, hlog_bd, ht_sp,
      ⟨fun sl hsl => (ht_slots sl hsl).trans (by unfold MachineState.getMem; rw [hmb2]),
       fun off hoff hal hcat => (ht_ext off hoff hal (by
         rcases hcat with h | ⟨h1, h2⟩ | h
         · exact Or.inl h
         · exact Or.inr (Or.inl ⟨by have : W6_STACK_OFF = 512 := rfl; omega, h2⟩)
         · exact Or.inr (Or.inr h))).trans (by unfold MachineState.getMem; rw [hmb2])⟩,
      by rw [hcy_eq]; omega, by rw [hcy_eq]; omega⟩
  · -- Branch B (`131 ≤ s_len ≤ 172`): push frame `sp = 0` (`2..19 → 20`), run `w14_dp_from20_at`!
    push_neg at hs130
    obtain ⟨b1, r2, hb1_pc, hb1_mem, hrb1⟩ := step_bge_nt_ex (regions := regs1)
      (hfst 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) a2 (by simpa only [Nat.add_assoc, base] using ha2_pc))
      (by simpa only [Nat.add_assoc, base] using ha2_pc)
      (by rw [hx5_a2v, hx6_a2, bv64_toInt_small (a := 130) (by decide), bv64_toInt_small (a := s_len) (by omega)]; omega)
    obtain ⟨b2, r3, hb2_pc, hb2_mem, hx2_b2, hrb2⟩ := step_ld_buf_ex (regions := regs1)
      (hfst 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b1 (by simpa only [Nat.add_assoc, base] using hb1_pc))
      (by simpa only [Nat.add_assoc, base] using hb1_pc) (dp_ctrl_buf hw hkp hp 40 (by decide) (by decide) false) (i := 0) (by decide)
      (by rw [hrb1 .x28, hra2 .x28 (by decide), hra1 .x28 (by decide), hx28, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
    obtain ⟨b3, r4, hb3_pc, hb3_mem, hx3_b3, hrb3⟩ := step_slli_ex (regions := regs1)
      (hfst 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b2 (by simpa only [Nat.add_assoc, base] using hb2_pc))
      (by simpa only [Nat.add_assoc, base] using hb2_pc) (by decide)
    obtain ⟨b4, r5, hb4_pc, hb4_mem, hx4_b4, hrb4⟩ := step_li12_ex (regions := regs1)
      (hfst 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b3 (by simpa only [Nat.add_assoc, base] using hb3_pc))
      (by simpa only [Nat.add_assoc, base] using hb3_pc) (by decide)
    obtain ⟨b5, r6, hb5_pc, hb5_mem, hx4_b5, hrb5⟩ := step_add_ex (regions := regs1)
      (hfst 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b4 (by simpa only [Nat.add_assoc, base] using hb4_pc))
      (by simpa only [Nat.add_assoc, base] using hb4_pc) (by decide)
    obtain ⟨b6, r7, hb6_pc, hb6_mem, hx4_b6, hrb6⟩ := step_add_ex (regions := regs1)
      (hfst 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b5 (by simpa only [Nat.add_assoc, base] using hb5_pc))
      (by simpa only [Nat.add_assoc, base] using hb5_pc) (by decide)
    have hmb6 : b6.mem = s0.mem := hb6_mem.trans (hb5_mem.trans (hb4_mem.trans (hb3_mem.trans (hb2_mem.trans (hb1_mem.trans hma2)))))
    have hx2_val : b2.getReg .x2 = 0#64 := by
      rw [hx2_b2, Nat.mul_zero, Nat.add_zero]; unfold rdW MachineState.getMem; rw [hb1_mem, hma2]
      change s0.getMem (BitVec.ofNat 64 (heap1 + W6_BASE_OFF + 40)) = 0#64
      exact hsp0
    have hx4_val : b6.getReg .x4 = w6StackAddr heap1 0 0 := by
      rw [hx4_b6, hx4_b5, hx4_b4, hrb4 .x28 (by decide), hrb3 .x28 (by decide), hrb2 .x28 (by decide), hrb1 .x28, hra2 .x28 (by decide), hra1 .x28 (by decide), hx28,
          hrb5 .x3 (by decide), hrb4 .x3 (by decide), hx3_b3, hx2_val]
      rw [dp_stack_addr_eq]; simp only [Nat.zero_mul, Nat.zero_add, Nat.mul_zero, Nat.add_zero]
      have h512 : signExtend12 (512 : BitVec 12) = BitVec.ofNat 64 512 := by decide
      rw [h512, show (0#64 <<< (7#6).toNat) = 0#64 by decide, BitVec.add_zero, bv64_add]; rfl
    have hx28_b6 : b6.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) :=
      (hrb6 .x28 (by decide)).trans ((hrb5 .x28 (by decide)).trans ((hrb4 .x28 (by decide)).trans ((hrb3 .x28 (by decide)).trans ((hrb2 .x28 (by decide)).trans ((hrb1 .x28).trans ((hra2 .x28 (by decide)).trans ((hra1 .x28 (by decide)).trans hx28)))))))
    obtain ⟨b7, r8, hb7_pc, hb7_mem, hx5_b7, hrb7⟩ := step_ld_buf_ex (regions := regs1)
      (hfst 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b6 (by simpa only [Nat.add_assoc, base] using hb6_pc))
      (by simpa only [Nat.add_assoc, base] using hb6_pc) (dp_ctrl_buf hw hkp hp 64 (by decide) (by decide) false) (i := 0) (by decide)
      (by rw [hx28_b6, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
    obtain ⟨b8, r9, hb8_pc, hwb8, hfb8, hrb8⟩ := step_sd_buf_ex (regions := regs1)
      (hfst 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b7 (by simpa only [Nat.add_assoc, base] using hb7_pc))
      (by simpa only [Nat.add_assoc, base] using hb7_pc) (dp_ctrl_buf hw hkp hp _ (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2 true) (i := 0) (by decide)
      (by rw [hrb7 .x4 (by decide), hx4_val, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
    obtain ⟨b9, r10, hb9_pc, hwb9, hfb9, hrb9⟩ := step_sd_buf_ex (regions := regs1)
      (hfst 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b8 (by simpa only [Nat.add_assoc, base] using hb8_pc))
      (by simpa only [Nat.add_assoc, base] using hb8_pc) (dp_ctrl_buf hw hkp hp _ (hfr_ok 1 (by decide)).1 (hfr_ok 1 (by decide)).2 true) (i := 0) (by decide)
      (by rw [hrb8 .x4, hrb7 .x4 (by decide), hx4_val, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (by decide)).trans ?_; (try congr 1); (try omega))
    obtain ⟨b10, r11, hb10_pc, hb10_mem, hx7_b10, hrb10⟩ := step_li12_ex (regions := regs1)
      (hfst 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b9 (by simpa only [Nat.add_assoc, base] using hb9_pc))
      (by simpa only [Nat.add_assoc, base] using hb9_pc) (by decide)
    obtain ⟨b11, r12, hb11_pc, hwb11, hfb11, hrb11⟩ := step_sd_buf_ex (regions := regs1)
      (hfst 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b10 (by simpa only [Nat.add_assoc, base] using hb10_pc))
      (by simpa only [Nat.add_assoc, base] using hb10_pc) (dp_ctrl_buf hw hkp hp _ (hfr_ok 2 (by decide)).1 (hfr_ok 2 (by decide)).2 true) (i := 0) (by decide)
      (by rw [hrb10 .x4 (by decide), hrb9 .x4, hrb8 .x4, hrb7 .x4 (by decide), hx4_val, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (by decide)).trans ?_; (try congr 1); (try omega))
    have hf13 : fetch (w6Image cfg1) b11 = some (.base (.ADDI .x8 .x0 (BitVec.ofNat 12 130))) := by
      have h := fetch_of_slice hslTop (k := 13) (by rw [w14SolveBlockTopDPCode_length]; decide) (by simpa only [Nat.add_assoc, base] using hb11_pc)
      rwa [dp_slot_13 (w14EntryBase cfg1) 130 25] at h
    obtain ⟨b12, r13, hb12_pc, hb12_mem, hx8_b12, hrb12⟩ := step_li12_ex (regions := regs1) hf13 (by simpa only [Nat.add_assoc, base] using hb11_pc) (by decide)
    obtain ⟨b13, r14, hb13_pc, hwb13, hfb13, hrb13⟩ := step_sd_buf_ex (regions := regs1)
      (hfst 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b12 (by simpa only [Nat.add_assoc, base] using hb12_pc))
      (by simpa only [Nat.add_assoc, base] using hb12_pc) (dp_ctrl_buf hw hkp hp _ (hfr_ok 3 (by decide)).1 (hfr_ok 3 (by decide)).2 true) (i := 0) (by decide)
      (by rw [hrb12 .x4 (by decide), hrb11 .x4, hrb10 .x4 (by decide), hrb9 .x4, hrb8 .x4, hrb7 .x4 (by decide), hx4_val, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (by decide)).trans ?_; (try congr 1); (try omega))
    obtain ⟨b14, r15, hb14_pc, hb14_mem, hx9_b14, hrb14⟩ := step_sub_ex (regions := regs1)
      (hfst 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b13 (by simpa only [Nat.add_assoc, base] using hb13_pc))
      (by simpa only [Nat.add_assoc, base] using hb13_pc) (by decide)
    obtain ⟨b15, r16, hb15_pc, hwb15, hfb15, hrb15⟩ := step_sd_buf_ex (regions := regs1)
      (hfst 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b14 (by simpa only [Nat.add_assoc, base] using hb14_pc))
      (by simpa only [Nat.add_assoc, base] using hb14_pc) (dp_ctrl_buf hw hkp hp _ (hfr_ok 4 (by decide)).1 (hfr_ok 4 (by decide)).2 true) (i := 0) (by decide)
      (by rw [hrb14 .x4 (by decide), hrb13 .x4, hrb12 .x4 (by decide), hrb11 .x4, hrb10 .x4 (by decide), hrb9 .x4, hrb8 .x4, hrb7 .x4 (by decide), hx4_val, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (by decide)).trans ?_; (try congr 1); (try omega))
    obtain ⟨b16, r17, hb16_pc, hwb16, hfb16, hrb16⟩ := step_sd_buf_ex (regions := regs1)
      (hfst 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b15 (by simpa only [Nat.add_assoc, base] using hb15_pc))
      (by simpa only [Nat.add_assoc, base] using hb15_pc) (dp_ctrl_buf hw hkp hp _ (hfr_ok 8 (by decide)).1 (hfr_ok 8 (by decide)).2 true) (i := 0) (by decide)
      (by rw [hrb15 .x4, hrb14 .x4 (by decide), hrb13 .x4, hrb12 .x4 (by decide), hrb11 .x4, hrb10 .x4 (by decide), hrb9 .x4, hrb8 .x4, hrb7 .x4 (by decide), hx4_val, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (by decide)).trans ?_; (try congr 1); (try omega))
    obtain ⟨b17, r18, hb17_pc, hb17_mem, hx2_b17, hrb17⟩ := step_addi_ex (regions := regs1)
      (hfst 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b16 (by simpa only [Nat.add_assoc, base] using hb16_pc))
      (by simpa only [Nat.add_assoc, base] using hb16_pc) (by decide)
    obtain ⟨b18, r19, hb18_pc, hwb18, hfb18, hrb18⟩ := step_sd_buf_ex (regions := regs1)
      (hfst 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b17 (by simpa only [Nat.add_assoc, base] using hb17_pc))
      (by simpa only [Nat.add_assoc, base] using hb17_pc) (dp_ctrl_buf hw hkp hp 40 (by decide) (by decide) true) (i := 0) (by decide)
      (by rw [hrb17 .x28 (by decide), hrb16 .x28, hrb15 .x28, hrb14 .x28 (by decide), hrb13 .x28, hrb12 .x28 (by decide), hrb11 .x28, hrb10 .x28 (by decide), hrb9 .x28, hrb8 .x28, hrb7 .x28 (by decide), hx28_b6, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
    have hmb18_other : ∀ addr, addr < 2 ^ 64 →
        addr ≠ heap1 + W6_BASE_OFF + 40 →
        (addr < heap1 + W6_BASE_OFF + W6_STACK_OFF ∨ heap1 + W6_BASE_OFF + W6_STACK_OFF + 128 ≤ addr) →
        rdW b18 addr = rdW s0 addr := fun addr ha h40 hst => by
      rw [hfb18 addr ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h40),
          show rdW b17 addr = rdW b16 addr by unfold rdW MachineState.getMem; rw [hb17_mem],
          hfb16 addr ha (by have : W6_STACK_OFF = 512 := rfl; omega),
          hfb15 addr ha (by have : W6_STACK_OFF = 512 := rfl; omega),
          show rdW b14 addr = rdW b13 addr by unfold rdW MachineState.getMem; rw [hb14_mem],
          hfb13 addr ha (by have : W6_STACK_OFF = 512 := rfl; omega),
          show rdW b12 addr = rdW b11 addr by unfold rdW MachineState.getMem; rw [hb12_mem],
          hfb11 addr ha (by have : W6_STACK_OFF = 512 := rfl; omega),
          show rdW b10 addr = rdW b9 addr by unfold rdW MachineState.getMem; rw [hb10_mem],
          hfb9 addr ha (by have : W6_STACK_OFF = 512 := rfl; omega),
          hfb8 addr ha (by have : W6_STACK_OFF = 512 := rfl; omega)]
      unfold rdW MachineState.getMem; rw [hb7_mem, hmb6]
    have hfp_b18 : W14DPPreserved heap1 0 s0 b18 :=
      ⟨fun sl hsl => by
        have hsl64 : sl < 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; omega
        have hsn : (slotAddress heap1 sl).toNat = heap1 + 8 * sl := by
          unfold slotAddress; rw [bv64_toNat_eq (by have h1 := hw.w14_space_lt hkp hp; have h2 := w14TotalScratchBytes_val; have h3 : heap1 = w6Heap cfg1 p k a b := rfl; omega)]
        have h1 := hmb18_other _ (slotAddress heap1 sl).isLt (by have : W6_BASE_OFF = 297132359760 := rfl; omega) (Or.inl (by have : W6_BASE_OFF = 297132359760 := rfl; omega))
        unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1,
       fun off hoff hal hcat => by
        have h1 := hmb18_other _ (hlt64_c off hoff) (by
          rcases hcat with h1 | ⟨_, h2b⟩ | ⟨h3a, _⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl|rfl|rfl|rfl|rfl <;> (try simp only [CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE]) <;> omega
          · have : W6_STACK_OFF = 512 := rfl; omega
          · have : W6_CE_OFF = 9480 := rfl; omega) (by
          rcases hcat with h1 | ⟨_, h2b⟩ | ⟨h3a, _⟩
          · left; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            have : W6_STACK_OFF = 512 := rfl
            rcases h1 with rfl|rfl|rfl|rfl|rfl <;> (try simp only [CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE]) <;> omega
          · left; have : W6_STACK_OFF = 512 := rfl; omega
          · right; have : W6_STACK_OFF = 512 := rfl; have : W6_CE_OFF = 9480 := rfl; omega)
        unfold rdW at h1; exact h1⟩
    have hreal_b18 : Realizes b18 heap1 vals0 := by
      intro cell hpl; have hhold := hreal cell hpl
      have hfr : CellHeap64.Frame s0 b18 heap1 cell := fun idx hidx => by
        have hlt : (cell.wordAddress heap1 idx).toNat < heap1 + CellLayout64.scratchBytes := dp_wordAddress_lt hpl hidx (hs.layout_facts hkp hp).2.2.2.2
        have hsb : CellLayout64.scratchBytes = 297132359760 := (by decide)
        have hbo : W6_BASE_OFF = 297132359760 := rfl
        have hhh : heap1 = w6Heap cfg1 p k a b := rfl
        have hso : W6_STACK_OFF = 512 := rfl
        have h1 := hmb18_other _ (cell.wordAddress heap1 idx).isLt (by omega) (Or.inl (by omega))
        unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
      exact ⟨CellHeap64.Frame.valid hfr hhold.1, (CellHeap64.Frame.value hfr hhold.1).trans hhold.2⟩
    have hC_ub0 : ((gammaBarRatCE180 s_len : Rat) : ℝ) *
        (((D st0 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ)) ≤
        ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ (172 - s_len) * (2 : ℝ) ^ (903 : Nat) := by
      have hgm := w14_geom_mean_le_896 hbdry (by omega) hstop hceil0
      have hgb := gammaBarRatCE180_le_128 hs2 hs172
      have hr1 : (1 : ℝ) ≤ ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ (172 - s_len) :=
        one_le_pow₀ (by norm_num)
      calc ((gammaBarRatCE180 s_len : Rat) : ℝ) *
            (((D st0 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ))
          ≤ (2 : ℝ) ^ (7 : Nat) * (2 : ℝ) ^ (896 : Nat) :=
            mul_le_mul hgb hgm (by positivity) (by positivity)
        _ = 1 * (2 : ℝ) ^ (903 : Nat) := by rw [one_mul, ← pow_add]
        _ ≤ ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ (172 - s_len) * (2 : ℝ) ^ (903 : Nat) :=
            mul_le_mul_of_nonneg_right hr1 (by positivity)
    -- Call `w14_dp_from20_at` (`sp = 1`, `s_orig = s_len`, `st_floor = st0`)!
    obtain ⟨t, stF, cyF, valsOut, stOut, cF, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
      ht_red, ht_span, ht_det, ht_lat, ht_Dout, ht_ub, ht_sp, ht_fp, hstF, hcyF⟩ :=
      w14_dp_from20_at hw hkp hp hb0 hb1 hb2 htIn hbeta_ge hbeta172 hbeta45 hn (by omega) hs172 hstop (sp := 1) (by decide) (by decide)
        hslTramp hslNest hslUnpkR hslPackR hslSvp hslHkz hslTop hslLib hslEucl
        st0 s_len hstop hbdry hfloor0 le_rfl st0 vals0 b18 retPC
        (BlockSubspaceSpan.refl _ _ _ _)
        (fun t ht => by
          have hc := hceil0 (pos + t) (by omega)
          have heq : caBSq st0 pos t = caBSq st0 0 (pos + t) := by unfold caBSq; simp only [Nat.zero_add]
          rw [heq]
          have h29 : (2 : ℝ) ^ (896 : Nat) ≤ ((3 : ℝ) / 4) * (2 : ℝ) ^ (925 : Nat) := by
            rw [show (925 : Nat) = 896 + 29 by decide, pow_add, ← mul_assoc, mul_comm (3 / 4 : ℝ), mul_assoc]
            exact le_mul_of_one_le_right (by positivity) (by norm_num)
          exact hc.trans h29)
        (fun j hjn _ => (hceil0 j hjn).trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide)))
        hC_ub0 (by simpa only [Nat.add_assoc, base] using hb18_pc)
        ((hrb18 .x28).trans ((hrb17 .x28 (by decide)).trans ((hrb16 .x28).trans ((hrb15 .x28).trans ((hrb14 .x28 (by decide)).trans ((hrb13 .x28).trans ((hrb12 .x28 (by decide)).trans ((hrb11 .x28).trans ((hrb10 .x28 (by decide)).trans ((hrb9 .x28).trans ((hrb8 .x28).trans ((hrb7 .x28 (by decide)).trans hx28_b6))))))))))))
        ((hrb18 .x29).trans ((hrb17 .x29 (by decide)).trans ((hrb16 .x29).trans ((hrb15 .x29).trans ((hrb14 .x29 (by decide)).trans ((hrb13 .x29).trans ((hrb12 .x29 (by decide)).trans ((hrb11 .x29).trans ((hrb10 .x29 (by decide)).trans ((hrb9 .x29).trans ((hrb8 .x29).trans ((hrb7 .x29 (by decide)).trans ((hrb6 .x29 (by decide)).trans ((hrb5 .x29 (by decide)).trans ((hrb4 .x29 (by decide)).trans ((hrb3 .x29 (by decide)).trans ((hrb2 .x29 (by decide)).trans ((hrb1 .x29).trans ((hra2 .x29 (by decide)).trans ((hra1 .x29 (by decide)).trans hx29))))))))))))))))))))
        ((hfp_b18.1 2 (by simp)).trans hslot2)
        ((hfp_b18.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hctrlN)
        (by rw [w6CtrlAddr_eq]; change rdW b18 _ = _; rw [show heap1 + W6_BASE_OFF + CTRL_SP * 8 = heap1 + W6_BASE_OFF + 40 + 8 * 0 by unfold CTRL_SP; omega, hwb18, hx2_b17,
            hrb16 .x2, hrb15 .x2, hrb14 .x2 (by decide), hrb13 .x2, hrb12 .x2 (by decide), hrb11 .x2, hrb10 .x2 (by decide), hrb9 .x2, hrb8 .x2, hrb7 .x2 (by decide), hrb6 .x2 (by decide), hrb5 .x2 (by decide), hrb4 .x2 (by decide), hrb3 .x2 (by decide), hx2_val]; decide)
        (by rw [dp_stack_addr_eq]; change rdW b18 _ = _
            rw [hfb18 _ (hlt64_c _ (hfr_ok 0 (by decide)).1) (by have : W6_STACK_OFF = 512 := rfl; omega),
                show rdW b17 _ = rdW b16 _ by unfold rdW MachineState.getMem; rw [hb17_mem],
                hfb16 _ (hlt64_c _ (hfr_ok 0 (by decide)).1) (by have : W6_STACK_OFF = 512 := rfl; omega),
                hfb15 _ (hlt64_c _ (hfr_ok 0 (by decide)).1) (by have : W6_STACK_OFF = 512 := rfl; omega),
                show rdW b14 _ = rdW b13 _ by unfold rdW MachineState.getMem; rw [hb14_mem],
                hfb13 _ (hlt64_c _ (hfr_ok 0 (by decide)).1) (by have : W6_STACK_OFF = 512 := rfl; omega),
                show rdW b12 _ = rdW b11 _ by unfold rdW MachineState.getMem; rw [hb12_mem],
                hfb11 _ (hlt64_c _ (hfr_ok 0 (by decide)).1) (by have : W6_STACK_OFF = 512 := rfl; omega),
                show rdW b10 _ = rdW b9 _ by unfold rdW MachineState.getMem; rw [hb10_mem],
                hfb9 _ (hlt64_c _ (hfr_ok 0 (by decide)).1) (by have : W6_STACK_OFF = 512 := rfl; omega)]
            have hv := hwb8; rw [Nat.mul_zero, Nat.add_zero, hx5_b7, Nat.mul_zero, Nat.add_zero] at hv
            refine hv.trans ?_; unfold rdW MachineState.getMem; rw [hmb6]; exact hctrlPos)
        (by rw [dp_stack_addr_eq]; change rdW b18 _ = _
            rw [hfb18 _ (hlt64_c _ (hfr_ok 1 (by decide)).1) (by have : W6_STACK_OFF = 512 := rfl; omega),
                show rdW b17 _ = rdW b16 _ by unfold rdW MachineState.getMem; rw [hb17_mem],
                hfb16 _ (hlt64_c _ (hfr_ok 1 (by decide)).1) (by have : W6_STACK_OFF = 512 := rfl; omega),
                hfb15 _ (hlt64_c _ (hfr_ok 1 (by decide)).1) (by have : W6_STACK_OFF = 512 := rfl; omega),
                show rdW b14 _ = rdW b13 _ by unfold rdW MachineState.getMem; rw [hb14_mem],
                hfb13 _ (hlt64_c _ (hfr_ok 1 (by decide)).1) (by have : W6_STACK_OFF = 512 := rfl; omega),
                show rdW b12 _ = rdW b11 _ by unfold rdW MachineState.getMem; rw [hb12_mem],
                hfb11 _ (hlt64_c _ (hfr_ok 1 (by decide)).1) (by have : W6_STACK_OFF = 512 := rfl; omega),
                show rdW b10 _ = rdW b9 _ by unfold rdW MachineState.getMem; rw [hb10_mem]]
            have hv := hwb9; rw [Nat.mul_zero, Nat.add_zero, hrb8 .x6, hrb7 .x6 (by decide), hrb6 .x6 (by decide), hrb5 .x6 (by decide), hrb4 .x6 (by decide), hrb3 .x6 (by decide), hrb2 .x6 (by decide), hrb1 .x6, hx6_a2] at hv; exact hv)
        (by rw [dp_stack_addr_eq]; change rdW b18 _ = _
            rw [hfb18 _ (hlt64_c _ (hfr_ok 3 (by decide)).1) (by have : W6_STACK_OFF = 512 := rfl; omega),
                show rdW b17 _ = rdW b16 _ by unfold rdW MachineState.getMem; rw [hb17_mem],
                hfb16 _ (hlt64_c _ (hfr_ok 3 (by decide)).1) (by have : W6_STACK_OFF = 512 := rfl; omega),
                hfb15 _ (hlt64_c _ (hfr_ok 3 (by decide)).1) (by have : W6_STACK_OFF = 512 := rfl; omega),
                show rdW b14 _ = rdW b13 _ by unfold rdW MachineState.getMem; rw [hb14_mem]]
            have hv := hwb13; rw [Nat.mul_zero, Nat.add_zero, hx8_b12] at hv; rw [hv]; decide)
        (by rw [dp_stack_addr_eq]; change rdW b18 _ = _
            rw [hfb18 _ (hlt64_c _ (hfr_ok 4 (by decide)).1) (by have : W6_STACK_OFF = 512 := rfl; omega),
                show rdW b17 _ = rdW b16 _ by unfold rdW MachineState.getMem; rw [hb17_mem],
                hfb16 _ (hlt64_c _ (hfr_ok 4 (by decide)).1) (by have : W6_STACK_OFF = 512 := rfl; omega)]
            have hv := hwb15; rw [Nat.mul_zero, Nat.add_zero, hx9_b14, hrb13 .x6, hrb12 .x6 (by decide), hrb11 .x6, hrb10 .x6 (by decide), hrb9 .x6, hrb8 .x6, hrb7 .x6 (by decide), hrb6 .x6 (by decide), hrb5 .x6 (by decide), hrb4 .x6 (by decide), hrb3 .x6 (by decide), hrb2 .x6 (by decide), hrb1 .x6, hx6_a2, hrb13 .x8, hx8_b12] at hv
            rw [hv]; exact bv64_sub (a := s_len) (b := 130) (by omega))
        (by rw [dp_stack_addr_eq]; change rdW b18 _ = _
            rw [hfb18 _ (hlt64_c _ (hfr_ok 8 (by decide)).1) (by have : W6_STACK_OFF = 512 := rfl; omega),
                show rdW b17 _ = rdW b16 _ by unfold rdW MachineState.getMem; rw [hb17_mem]]
            have hv := hwb16; rw [Nat.mul_zero, Nat.add_zero, hrb15 .x1, hrb14 .x1 (by decide), hrb13 .x1, hrb12 .x1 (by decide), hrb11 .x1, hrb10 .x1 (by decide), hrb9 .x1, hrb8 .x1, hrb7 .x1 (by decide), hrb6 .x1 (by decide), hrb5 .x1 (by decide), hrb4 .x1 (by decide), hrb3 .x1 (by decide), hrb2 .x1 (by decide), hrb1 .x1, hra2 .x1 (by decide), hra1 .x1 (by decide), hret] at hv; exact hv)
        hret_even hreal_b18 hview hbdry hconst hred0 (hfp_b18.ceValid (by omega) hce)
        ((hrb18 .x30).trans ((hrb17 .x30 (by decide)).trans ((hrb16 .x30).trans ((hrb15 .x30).trans ((hrb14 .x30 (by decide)).trans ((hrb13 .x30).trans ((hrb12 .x30 (by decide)).trans ((hrb11 .x30).trans ((hrb10 .x30 (by decide)).trans ((hrb9 .x30).trans ((hrb8 .x30).trans ((hrb7 .x30 (by decide)).trans ((hrb6 .x30 (by decide)).trans ((hrb5 .x30 (by decide)).trans ((hrb4 .x30 (by decide)).trans ((hrb3 .x30 (by decide)).trans ((hrb2 .x30 (by decide)).trans ((hrb1 .x30).trans ((hra2 .x30 (by decide)).trans ((hra1 .x30 (by decide)).trans hx30))))))))))))))))))))
    -- Convert `ht_ub` → `Real.log (b_sq_out 0) ≤ (lnGbCENat180 s_len + EPS_TOP_172)/D24 + log(D_s/D_0)/s_len` via `w14_top_shrink_factor_le_exp`!
    have hlog_bd : Real.log (((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ)) ≤
        ((lnGbCENat180 s_len + EPS_TOP_172 : Nat) : ℝ) / (D24 : ℝ) +
        Real.log (((D stOut ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ)) / (s_len : ℝ) := by
      have hDo_pos : ∀ q (hqs : q ≤ s_len), (0 : ℝ) < ((D stOut ⟨pos + q, by omega⟩ : Int) : ℝ) := fun q hq => by
        exact_mod_cast (ht_bdry.determinant ⟨pos + q, by omega⟩).1
      have hDr_pos : 0 < ((D stOut ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) :=
        div_pos (hDo_pos s_len le_rfl) (hDo_pos 0 (Nat.zero_le _))
      have hfac_le : enumTopFactor 172 * ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s_len *
          ((4097 : ℝ) / 4096) ^ 2 ≤ Real.exp ((EPS_TOP_172 : ℝ) / (D24 : ℝ)) := by
        have hp : ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ s_len ≤
            ((1 + (2 : ℝ) ^ (-47 : Int)) / (1 - (2 : ℝ) ^ (-47 : Int))) ^ (172 : Nat) :=
          pow_le_pow_right₀ (by norm_num) hs172
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by unfold enumTopFactor; positivity)) (by positivity)).trans w14_top_shrink_factor_le_exp
      have hgb_exp : ((gammaBarRatCE180 s_len : Rat) : ℝ) ≤ Real.exp ((lnGbCENat180 s_len : ℝ) / (D24 : ℝ)) :=
        gammaBarRatCE180_le_exp_lnGbCENat180 hs2 (by omega)
      have hcomb : ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) ≤
          Real.exp (((lnGbCENat180 s_len + EPS_TOP_172 : Nat) : ℝ) / (D24 : ℝ) +
            Real.log (((D stOut ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ)) / (s_len : ℝ)) := by
        rw [Real.exp_add, Nat.cast_add, add_div, Real.exp_add, w14_exp_log_div_eq_rpow hDr_pos]
        have hprod := mul_le_mul hfac_le hgb_exp (gammaBarRatCE180_pos_real (by omega) (by omega)).le (Real.exp_pos _).le
        rw [mul_comm (Real.exp ((EPS_TOP_172 : ℝ) / (D24 : ℝ)))] at hprod
        exact ht_ub.trans (mul_le_mul_of_nonneg_right hprod (Real.rpow_pos_of_pos hDr_pos _).le)
      have hlhs_pos : 0 < ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) :=
        div_pos (hDo_pos 1 (by omega)) (hDo_pos 0 (Nat.zero_le _))
      have := Real.log_le_log hlhs_pos hcomb
      rwa [Real.log_exp] at this
    have hge25 : 25 ≤ w14C_TOP s_len := w14DP1_TOP_ge25 (by omega)
    refine ⟨t, _, _, valsOut, stOut,
      (guardedRuns_to_cps (((((((((((((((((((r0.thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14).thenDo r15).thenDo r16).thenDo r17).thenDo r18).thenDo r19)).trans cF,
      ht_pc, ht_28, ht_29, ht_30.trans ((hrb18 .x30).trans ((hrb17 .x30 (by decide)).trans ((hrb16 .x30).trans ((hrb15 .x30).trans ((hrb14 .x30 (by decide)).trans ((hrb13 .x30).trans ((hrb12 .x30 (by decide)).trans ((hrb11 .x30).trans ((hrb10 .x30 (by decide)).trans ((hrb9 .x30).trans ((hrb8 .x30).trans ((hrb7 .x30 (by decide)).trans ((hrb6 .x30 (by decide)).trans ((hrb5 .x30 (by decide)).trans ((hrb4 .x30 (by decide)).trans ((hrb3 .x30 (by decide)).trans ((hrb2 .x30 (by decide)).trans ((hrb1 .x30).trans ((hra2 .x30 (by decide)).trans (hra1 .x30 (by decide))))))))))))))))))))),
      ht_real, ht_view, ht_bdry, ht_const, ht_red, ht_span, ht_det, ht_lat, ht_Dout, hlog_bd, ht_sp,
      hfp_b18.trans ht_fp, by omega, by omega⟩

end HermiteSVP.W14.DualExecDP