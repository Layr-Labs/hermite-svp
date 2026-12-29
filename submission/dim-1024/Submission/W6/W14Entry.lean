import Submission.W6.W14DualExecDP
import Submission.W6.W14HermiteDim1024
import OutputCapacity
import DeterministicCertificate

/-!
# Wave-14 Option-2 Outer Schedule Driver & Master `RiscvPrefixCertificate` (`W14Entry`)

Certifies the complete Wave-14 M2-DFIN169 10-stage (`b_2 = 125`, `m ≤ 47`, `tInner = 25`, `T1 c = 70`,
`W14_EPS_PRE = 1024`, `W ≤ 2^{256}`) outer entry pipeline on `w6Image cfg1`:
1. **Section 0 (`w14_global_lll_bsq_upper_896`, `w14TotalCycles`)**:
   - Proves that ANY globally `99/100`-LLL reduced basis `st` spanning the same lattice as a
     valid `dim ≤ 1024` challenge input (`|basis i j| < 2^{272}`, `rowNorm ≤ 2^{554}`) satisfies
     `∀ j < k, caBSq st 0 j ≤ 2^{896}` (Bound A for `k - 1 - j ≤ 782` via `w14_block_last_gs_le_max_entry`,
     Bound B for `k - j ≥ 784` via `D(k) / D(j) ≤ (2^{554})^k` and `(100/74)^{23} ≤ 2^{10}`).
   - Defines tail-tightened `w14TotalCycles sched k` and proves monotonicity in `k ≤ 1024`.
2. **Section 1 (`w14_stage_at`, `w14_exit_at`)**:
   - Uniformly certifies `w14StageCode entryBase stageOff e` (`32` instrs) for BOTH
     `useDP = false` (`w6_child_l2`, `W14_EPS_PRE = 1024`) and `useDP = true`
     (`w14_solve_block_top_dp_spec`, `W14_EPS_172 = 44000`), handling `k = 1` and `2 ≤ k ≤ 1024`
     and advancing the Gauss–Seidel upper bound by `gsConeStep` (which equals `gsPrimalTourEps`
     when `e.maxPos = 1023`, and gives `gsClosingVal` when `e.maxPos = 1, e.beta = 169`).
   - Certifies `w14ExitCode` (`2` instrs → `pcAt 2990`, `x21 = 0`).
3. **Section 2 (`w14_prefix_certificate`)**:
   - Chains `w6_startup_to_entry_at` → `w6_entry_pre_at` → `w6_ceStoreAll_at` → `w14_tramp_at`
     → `w14_nested_handler_host_at` (`CTRL_NESTED = 0`) → all 10 stages of `w14SchedOpt`
     → `w14_exit_at` → `w6_exit_output_at` → `W14HermiteDim1024.w14_hermite_dim1024_all_k`
     into a complete deterministic `RiscvPrefixCertificate`!

Zero `sorry`, zero `admit`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

namespace HermiteSVP.W14.Entry

open scoped BigOperators
open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll CellLayout64 CellHeap64 CellControl64 CellStaging64 CellPlan64 LLLBounds
open ControlLoop64 hiding pcAt
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.Bkz.Transport
open HermiteSVP.W6.Layout HermiteSVP.W6.Transport HermiteSVP.W6.Program
open HermiteSVP.W6.ExecBase HermiteSVP.W6.CellSafety HermiteSVP.W6.ExecCell
open HermiteSVP.W6.ExecLocal HermiteSVP.W6.ExecPrep
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase HermiteSVP.W8.Poly180 HermiteSVP.W6.BlockMath
open HermiteSVP.W6.CoroutineA HermiteSVP.W6.CoroutineB HermiteSVP.W6.Coroutine HermiteSVP.W6.Entry
open HermiteSVP.W6.ExecEnum HermiteSVP.W14.SdbkzChord
open Compressor.Common
open HermiteSVP.W14.OuterSched HermiteSVP.W14.HermiteDim1024
open HermiteSVP.W14.DualLayout HermiteSVP.W14.DualProgram
open HermiteSVP.W14.DualExecLeaves HermiteSVP.W14.DualExecNested HermiteSVP.W14.DualExecMath
open HermiteSVP.W14.DualExecHkz HermiteSVP.W14.DualExecDPA
open HermiteSVP.W14.DualExecDP

/-! ## Section 0: Pure-Math Global LLL Ceiling (`≤ 2^{896}`) & Monotone Cycle Budget -/

private theorem w14_ctrl_buf {maxDim S a b p k : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (off : Nat) (h1 : off + 8 ≤ W6_EXTRA_BYTES) (h2 : off % 8 = 0) (w : Bool) :
    BufOk (w6ExtRegs cfg1 p k S a b) (w6Image cfg1) (w6Heap cfg1 p k a b + W6_BASE_OFF + off) 1 w := by
  rw [w6ExtRegs_zero cfg1 hw.hoff0]
  have hheap : w6Heap cfg1 p k a b = riscvDimensionOutputBase p k + outputBytes p k a b := by
    unfold w6Heap; rw [hw.hoff0, Nat.add_zero]
  rw [hheap, Nat.add_assoc]
  exact w14_scratch_bufOk (hw.w14_scratch_le hkp hp) (by have : W6_BASE_OFF % 8 = 0 := (by decide); omega)
    (by unfold w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF CA_BASE_OFF W6_BASE_OFF CA_GUARD_BYTES; omega)
    (by rw [← hheap]; exact hw.w14_space_lt hkp hp)

private theorem w14_pc_even (idx : Nat) (hlt : idx < 2 ^ 40) :
    pcAt idx &&& ~~~1#64 = pcAt idx := by
  exact dp_pc_even idx (by omega)

private theorem w14_pcAt_br (base : Nat) (hb : base < 2 ^ 40) {fromIdx toIdx : Nat}
    (hf : fromIdx < 200) (ht : toIdx < 200) :
    pcAt (base + fromIdx) + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  exact pcAt_add_signExtend13_rel (by omega) (by omega)

private theorem w14_pcAt_jal (base : Nat) (hb : base < 2 ^ 40) {fromIdx toIdx : Nat}
    (hf : fromIdx < 200) (ht : toIdx < 200) :
    pcAt (base + fromIdx) + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) :=
  pcAt_add_signExtend21_rel (by omega) (by omega)

private theorem w14_input_bsq_le_554 {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ 1024)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis) :
    let B0 := LLLInputBasis.fromBasis basis
    let st0 := Core.initial B0
    TargetBounds.Boundary st0 ∧
    (∀ i < k, caBSq st0 0 i ≤ (2 : ℝ) ^ (554 : Nat)) ∧
    ((Hex.GramSchmidt.Int.gramDet B0 k le_rfl : Int) : ℝ) ≤ ((2 : ℝ) ^ (554 : Nat)) ^ k := by
  intro B0 st0
  have hbdry0 : TargetBounds.Boundary st0 := TargetBounds.eligible_initial hkp hp basis hinput
  have hbits : riscvDimensionEntryBits p ≤ 272 := by
    have hceil : p ⌈/⌉ BASIS_DIMENSION_DIVISOR ≤ 256 :=
      (ceilDiv_le_iff_le_mul (by decide : 0 < BASIS_DIMENSION_DIVISOR)).mpr (by unfold BASIS_DIMENSION_DIVISOR; omega)
    unfold riscvDimensionEntryBits BASIS_ROUNDING_BITS; omega
  have hrow554 : ∀ i : Fin k, LLLGeometry.rowNorm B0 i ≤ (2 : Int) ^ 554 := fun i => by
    unfold LLLGeometry.rowNorm
    have hterm : ∀ j : Fin k, ((B0.row i)[j]) ^ 2 ≤ ((2 : Int) ^ 272) ^ 2 := fun j => by
      have hnat : ((B0.row i)[j]).natAbs < 2 ^ 272 := by
        rw [LLLInputBasis.entry_fromBasis]
        exact (hinput.2 j i).trans_le (Nat.pow_le_pow_right (by decide) hbits)
      have habs : |(B0.row i)[j]| < (2 : Int) ^ 272 := by
        rw [← Int.natCast_natAbs]; exact_mod_cast hnat
      nlinarith [sq_abs ((B0.row i)[j]), abs_nonneg ((B0.row i)[j])]
    have hsum : ∑ j : Fin k, ((B0.row i)[j]) ^ 2 ≤ ∑ _j : Fin k, ((2 : Int) ^ 272) ^ 2 :=
      Finset.sum_le_sum fun j _ => hterm j
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
    have hk1024 : (k : Int) ≤ 1024 := by exact_mod_cast (hkp.trans hp)
    have hmul : (k : Int) * ((2 : Int) ^ 272) ^ 2 ≤ 1024 * ((2 : Int) ^ 272) ^ 2 :=
      mul_le_mul_of_nonneg_right hk1024 (by positivity)
    exact (hsum.trans hmul).trans (by norm_num)
  have hbsq554 : ∀ i < k, caBSq st0 0 i ≤ (2 : ℝ) ^ (554 : Nat) := fun i hi => by
    have hrat : (LLLGeometry.rowNorm B0 ⟨i, hi⟩ : Rat) ≤ ((2 ^ 554 : Int) : Rat) := by
      exact_mod_cast hrow554 ⟨i, hi⟩
    have horth := (LLLGeometry.orthogonal_norm_le_row B0 ⟨i, hi⟩).trans hrat
    rw [show ((Hex.GramSchmidt.Int.basis B0).row ⟨i, hi⟩).normSq = _ from
      LLLGeometry.state_norm_ratio st0 hbdry0.valid hbdry0.independent ⟨i, hi⟩] at horth
    have hR : (((st0.d.get ⟨i + 1, by omega⟩ : Int) : Rat) / ((st0.d.get ⟨i, by omega⟩ : Int) : Rat) : ℝ) ≤ (2 : ℝ) ^ (554 : Nat) := by
      have hrc := (Rat.cast_le (K := ℝ)).mpr horth
      have h2 : (((2 ^ 554 : Int) : Rat) : ℝ) = (2 : ℝ) ^ (554 : Nat) := by
        rw [Rat.cast_intCast, Int.cast_pow, Int.cast_ofNat]
      rw [h2, Rat.cast_div] at hrc
      exact hrc
    unfold caBSq; rw [dif_pos (by omega)]
    simpa only [Nat.zero_add, D, Rat.cast_div, Rat.cast_intCast] using hR
  have hdet554 : ((Hex.GramSchmidt.Int.gramDet B0 k le_rfl : Int) : ℝ) ≤ ((2 : ℝ) ^ (554 : Nat)) ^ k := by
    have hstep : ∀ q (hq : q ≤ k), ((D st0 ⟨q, by omega⟩ : Int) : ℝ) ≤ ((2 : ℝ) ^ (554 : Nat)) ^ q := by
      intro q; induction q with
      | zero =>
        intro _; rw [gramDet_zero_eq_one hbdry0]; norm_num
      | succ q' ih =>
        intro hq
        have h1 := ih (by omega)
        have h2 := hbsq554 q' (by omega)
        unfold caBSq at h2; rw [dif_pos (by omega)] at h2; simp only [Nat.zero_add] at h2
        have hDp : (0 : ℝ) < ((D st0 ⟨q', by omega⟩ : Int) : ℝ) := by
          exact_mod_cast (hbdry0.determinant ⟨q', by omega⟩).1
        have hmul := (div_le_iff₀ hDp).mp h2
        calc ((D st0 ⟨q' + 1, by omega⟩ : Int) : ℝ)
            ≤ (2 : ℝ) ^ (554 : Nat) * ((D st0 ⟨q', by omega⟩ : Int) : ℝ) := hmul
          _ ≤ (2 : ℝ) ^ (554 : Nat) * ((2 : ℝ) ^ (554 : Nat)) ^ q' := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ((2 : ℝ) ^ (554 : Nat)) ^ (q' + 1) := (pow_succ' ((2 : ℝ) ^ (554 : Nat)) q').symm
    have hDk : D st0 ⟨k, by omega⟩ = (Hex.GramSchmidt.Int.gramDet B0 k le_rfl : Int) := by
      have hd := hbdry0.valid.d_eq k (Nat.lt_succ_self k)
      simp only [D, Int.ofNat_eq_natCast]
      exact_mod_cast hd
    have hfin := hstep k le_rfl
    rwa [hDk] at hfin
  exact ⟨hbdry0, hbsq554, hdet554⟩

theorem w14E_span_cast {k : Nat} {M N : Hex.Matrix Int k k}
    (h : ∀ row : Fin k, ∃ c : Fin k → ℤ, ∀ col : Fin k, (M.row row)[col] = ∑ idx : Fin k, c idx * (N.row idx)[col]) :
    ∀ row : Fin k, ∃ c : Fin (0 + k) → ℤ, ∀ col : Fin k,
      (M.row row)[col] = ∑ j : Fin (0 + k), c j * (N.row ⟨j.val, by omega⟩)[col] := by
  intro row
  obtain ⟨c, hc⟩ := h row
  refine ⟨fun j => c (Fin.cast (Nat.zero_add k) j), fun col => ?_⟩
  rw [hc col]
  exact Fintype.sum_equiv (finCongr (Nat.zero_add k).symm) _ _ (fun i => rfl)

theorem w14E_vecMul_get {k : Nat} (v : _root_.Vector Int k) (M : Hex.Matrix Int k k) (col : Fin k) :
    (v * M)[col] = ∑ idx : Fin k, v[idx] * (M.row idx)[col] := by
  rw [Hex.Matrix.getElem_vecMul, HexMatrixTheory.dotProduct_eq]
  change ∑ j : Fin k, HexMatrixTheory.vectorEquiv (M.col col) j * HexMatrixTheory.vectorEquiv v j = _
  simp only [HexMatrixTheory.vectorEquiv_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Hex.Matrix.getElem_col, Hex.Matrix.getElem_row, mul_comm]

/-- **Exact Global `99/100`-LLL Ceiling (`≤ 2^{896}`) for Any Challenge Input (`k ≤ p ≤ 1024`):**
Combines Bound A (`k - 1 - j ≤ 782`: `2^{554} * (100/74)^{782} ≤ 2^{894} ≤ 2^{896}`) and
Bound B (`t = k - j ≥ 784`: `5*t*(t-1) + 554*23*1024 ≤ 896*23*t`)! -/
theorem w14_global_lll_bsq_upper_896 {p k : Nat} {basis : Basis k} {st : Core.State k k}
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ 1024) (hinput : RiscvDimensionInput p basis)
    (hbdry : TargetBounds.Boundary st) (hlll : Hex.isLLLReduced st.b (99 / 100) (1 / 2))
    (hlat : ∀ v, Hex.Matrix.memLattice st.b v ↔ Hex.Matrix.memLattice (LLLInputBasis.fromBasis basis) v)
    (hdet : Hex.GramSchmidt.Int.gramDet st.b k le_rfl = Hex.GramSchmidt.Int.gramDet (LLLInputBasis.fromBasis basis) k le_rfl) :
    ∀ j < k, caBSq st 0 j ≤ (2 : ℝ) ^ (896 : Nat) := by
  let B0 := LLLInputBasis.fromBasis basis
  obtain ⟨hbdry0, hbsq0, hdet0⟩ := w14_input_bsq_le_554 hk1 hkp hp basis hinput
  have hk1024 : k ≤ 1024 := hkp.trans hp
  have hstep : ∀ u, u + 1 < k → caBSq st 0 u ≤ (100 / 74 : ℝ) * caBSq st 0 (u + 1) := fun u hu => by
    have hlov := isLLLReduced_lovasz hbdry hlll u hu
    have h := w14_lovasz_to_caBSq_ratio (pos := 0) (t := u) hbdry (by omega)
      (isLLLReduced_prefixSizeReduced hlll _) (by simpa only [Nat.zero_add] using hlov)
    simpa only [Nat.sub_zero, Nat.add_sub_cancel] using h
  have hchain : ∀ u d, u + d < k → caBSq st 0 u ≤ ((100 : ℝ) / 74) ^ d * caBSq st 0 (u + d) := by
    intro u d; induction d generalizing u with
    | zero => intro _; rw [pow_zero, one_mul, Nat.add_zero]
    | succ d' ih =>
      intro hud
      have h1 := hstep u (by omega)
      have h2 := ih (u + 1) (by omega)
      have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 100 / 74))
      rw [← mul_assoc, ← pow_succ', show u + 1 + d' = u + (d' + 1) by omega] at h3
      exact h3
  have hq23 : ((100 : ℝ) / 74) ^ 23 ≤ (2 : ℝ) ^ 10 := by norm_num
  have hDpos : ∀ q (hq : q ≤ k), (0 : ℝ) < ((D st ⟨q, by omega⟩ : Int) : ℝ) := fun q hq => by
    exact_mod_cast (hbdry.determinant ⟨q, by omega⟩).1
  have hbpos : ∀ u < k, 0 < caBSq st 0 u := fun u hu => by
    have h1 := hDpos (u + 1) (by omega)
    have h2 := hDpos u (by omega)
    unfold caBSq; rw [dif_pos (by omega)]; simp only [Nat.zero_add]
    simp only [D, Int.cast_natCast] at h1 h2
    exact div_pos h1 h2
  intro j hjk
  by_cases hA : k - 1 - j ≤ 782
  · -- Bound A (`k - 1 - j ≤ 782`): `caBSq st 0 (k - 1) ≤ 2^554` via `w14_block_last_gs_le_max_entry`!
    have hlast_554 : caBSq st 0 (k - 1) ≤ (2 : ℝ) ^ (554 : Nat) := by
      have hmem_to : ∀ row : Fin k, row.val < k →
          ∃ c : Fin k → Int, ∀ col : Fin k, (st.b.row row)[col] = ∑ idx : Fin k, c idx * (B0.row idx)[col] := by
        intro row _
        have hrow_lat : Hex.Matrix.memLattice st.b (st.b.row row) := by
          let er : _root_.Vector Int k := _root_.Vector.ofFn fun i : Fin k => if i = row then 1 else 0
          refine ⟨er, _root_.Vector.ext fun col hcol => ?_⟩
          change (er * st.b)[(⟨col, hcol⟩ : Fin k)] = (st.b.row row)[(⟨col, hcol⟩ : Fin k)]
          rw [w14E_vecMul_get, Finset.sum_eq_single row]
          · simp [er]
          · intro idx _ hne; simp [er, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        obtain ⟨u, hu⟩ := (hlat (st.b.row row)).mp hrow_lat
        refine ⟨fun idx => u[idx], fun col => ?_⟩
        have hc := congrArg (fun w : _root_.Vector Int k => w[col]) hu
        change (u * B0)[col] = (st.b.row row)[col] at hc
        rw [w14E_vecMul_get] at hc
        rw [← hc]
      have hmem_from : ∀ row : Fin k, row.val < k →
          ∃ c : Fin k → Int, ∀ col : Fin k, (B0.row row)[col] = ∑ idx : Fin k, c idx * (st.b.row idx)[col] := by
        intro row _
        have hrow_lat : Hex.Matrix.memLattice B0 (B0.row row) := by
          let er : _root_.Vector Int k := _root_.Vector.ofFn fun i : Fin k => if i = row then 1 else 0
          refine ⟨er, _root_.Vector.ext fun col hcol => ?_⟩
          change (er * B0)[(⟨col, hcol⟩ : Fin k)] = (B0.row row)[(⟨col, hcol⟩ : Fin k)]
          rw [w14E_vecMul_get, Finset.sum_eq_single row]
          · simp [er]
          · intro idx _ hne; simp [er, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        obtain ⟨u, hu⟩ := (hlat (B0.row row)).mpr hrow_lat
        refine ⟨fun idx => u[idx], fun col => ?_⟩
        have hc := congrArg (fun w : _root_.Vector Int k => w[col]) hu
        change (u * st.b)[col] = (B0.row row)[col] at hc
        rw [w14E_vecMul_get] at hc
        rw [← hc]
      have h1 := w14_block_last_gs_le_max_entry (pos := 0) (s := k) hbdry hbdry0 hk1 (by omega)
        (fun row hr => absurd hr (Nat.not_lt_zero _))
        (fun row _ => w14E_span_cast (fun r => hmem_to r r.isLt) row)
        (fun row _ => w14E_span_cast (fun r => hmem_from r r.isLt) row)
        (by positivity : (0 : ℝ) < (2 : ℝ) ^ (554 : Nat)) hbsq0
      simpa only [Nat.zero_add] using h1
    have hpow782 : ((100 : ℝ) / 74) ^ (782 : Nat) ≤ (2 : ℝ) ^ (340 : Nat) := by
      calc ((100 : ℝ) / 74) ^ (782 : Nat) = (((100 : ℝ) / 74) ^ 23) ^ 34 := by rw [← pow_mul]
        _ ≤ ((2 : ℝ) ^ 10) ^ 34 := pow_le_pow_left₀ (by positivity) hq23 34
        _ = (2 : ℝ) ^ (340 : Nat) := by rw [← pow_mul]
    have hc := hchain j (k - 1 - j) (by omega)
    rw [show j + (k - 1 - j) = k - 1 by omega] at hc
    have hpow := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 100 / 74) hA).trans hpow782
    calc caBSq st 0 j ≤ ((100 : ℝ) / 74) ^ (k - 1 - j) * caBSq st 0 (k - 1) := hc
      _ ≤ (2 : ℝ) ^ (340 : Nat) * (2 : ℝ) ^ (554 : Nat) := mul_le_mul hpow hlast_554 (hbpos _ (by omega)).le (by positivity)
      _ = (2 : ℝ) ^ (894 : Nat) := by rw [← pow_add]
      _ ≤ (2 : ℝ) ^ (896 : Nat) := pow_le_pow_right₀ (by norm_num) (by decide)
  · -- Bound B (`t = k - j ≥ 784`): `D(k) / D(j) ≤ (2^554)^k` + `(100/74)^23 ≤ 2^10`!
    let t := k - j
    have ht_def : t = k - j := rfl
    have ht_lo : 784 ≤ t := by omega
    have ht_hi : t ≤ 1024 := by omega
    have hprod_tail : ∀ r (hr : r ≤ t),
        (caBSq st 0 j) ^ r ≤ ((100 : ℝ) / 74) ^ (r * (r - 1) / 2) *
          (((D st ⟨j + r, by omega⟩ : Int) : ℝ) / ((D st ⟨j, by omega⟩ : Int) : ℝ)) := by
      intro r; induction r with
      | zero =>
        intro _
        have h := hDpos j (by omega)
        simp only [D, Int.cast_natCast] at h
        simp [div_self h.ne']
      | succ r' ih =>
        intro hr
        have h1 := ih (by omega)
        have h2 := hchain j r' (by omega)
        have hmul := mul_le_mul h1 h2 (hbpos j hjk).le (by positivity)
        rw [← pow_succ] at hmul
        have hD_cancel : (((D st ⟨j + r', by omega⟩ : Int) : ℝ) / ((D st ⟨j, by omega⟩ : Int) : ℝ)) * caBSq st 0 (j + r') =
            ((D st ⟨j + (r' + 1), by omega⟩ : Int) : ℝ) / ((D st ⟨j, by omega⟩ : Int) : ℝ) := by
          unfold caBSq; rw [dif_pos (by omega)]; simp only [Nat.zero_add]
          have hidx : D st ⟨j + r' + 1, by omega⟩ = D st ⟨j + (r' + 1), by omega⟩ :=
            congrArg (D st) (Fin.ext (by show j + r' + 1 = j + (r' + 1); omega))
          rw [hidx]
          have hne1 := (hDpos (j + r') (by omega)).ne'
          have hne2 := (hDpos j (by omega)).ne'
          field_simp
        have hexp : r' * (r' - 1) / 2 + r' = (r' + 1) * r' / 2 := by
          have hev : 2 ∣ r' * (r' - 1) := by
            rcases Nat.even_or_odd r' with ⟨m, rfl⟩ | ⟨m, rfl⟩
            · exact ⟨m * (m + m - 1), by ring⟩
            · exact ⟨(2 * m + 1) * m, by rw [show 2 * m + 1 - 1 = 2 * m by omega]; ring⟩
          have e2 : (r' + 1) * r' = r' * (r' - 1) + 2 * r' := by
            rcases r' with _ | n
            · simp
            · simp only [Nat.add_sub_cancel]; ring
          rw [e2]; omega
        calc (caBSq st 0 j) ^ (r' + 1)
            ≤ (((100 : ℝ) / 74) ^ (r' * (r' - 1) / 2) * ((100 : ℝ) / 74) ^ r') *
              ((((D st ⟨j + r', by omega⟩ : Int) : ℝ) / ((D st ⟨j, by omega⟩ : Int) : ℝ)) * caBSq st 0 (j + r')) := by
              linarith only [hmul]
          _ = ((100 : ℝ) / 74) ^ ((r' + 1) * r' / 2) *
              (((D st ⟨j + (r' + 1), by omega⟩ : Int) : ℝ) / ((D st ⟨j, by omega⟩ : Int) : ℝ)) := by
              rw [← pow_add, hexp, hD_cancel]
    have hpt := hprod_tail t le_rfl
    have hDj_ge1 : (1 : ℝ) ≤ ((D st ⟨j, by omega⟩ : Int) : ℝ) := by
      have : (1 : Int) ≤ D st ⟨j, by omega⟩ := (hbdry.determinant ⟨j, by omega⟩).1
      exact_mod_cast this
    have hDk_le : ((D st ⟨j + t, by omega⟩ : Int) : ℝ) ≤ ((2 : ℝ) ^ (554 : Nat)) ^ (1024 : Nat) := by
      have hDk_eq : D st ⟨j + t, by omega⟩ = (Hex.GramSchmidt.Int.gramDet B0 k le_rfl : Int) := by
        have hidx : (⟨j + t, by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp [t]; omega)
        rw [hidx, ← hdet]
        simpa only [D, Int.ofNat_eq_natCast] using congrArg Int.ofNat (hbdry.valid.d_eq k (Nat.lt_succ_self k))
      rw [hDk_eq]
      exact hdet0.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ (2 : ℝ) ^ (554 : Nat)) hk1024)
    have hdiv_le : ((D st ⟨j + t, by omega⟩ : Int) : ℝ) / ((D st ⟨j, by omega⟩ : Int) : ℝ) ≤ ((2 : ℝ) ^ (554 : Nat)) ^ (1024 : Nat) :=
      (div_le_self (hDpos (j + t) (by omega)).le hDj_ge1).trans hDk_le
    have ht_le : (caBSq st 0 j) ^ t ≤ ((100 : ℝ) / 74) ^ (t * (t - 1) / 2) * ((2 : ℝ) ^ (554 : Nat)) ^ (1024 : Nat) :=
      hpt.trans (mul_le_mul_of_nonneg_left hdiv_le (by positivity))
    have hpow23 := pow_le_pow_left₀ (pow_nonneg (hbpos j hjk).le t) ht_le 23
    rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul] at hpow23
    have hq_step : ((100 : ℝ) / 74) ^ (t * (t - 1) / 2 * 23) ≤ (2 : ℝ) ^ (5 * t * (t - 1)) := by
      have hcomm : t * (t - 1) / 2 * 23 = 23 * (t * (t - 1) / 2) := Nat.mul_comm _ _
      rw [hcomm]
      have h1 := pow_le_pow_left₀ (by positivity) hq23 (t * (t - 1) / 2)
      rw [← pow_mul, ← pow_mul] at h1
      have h2 : 10 * (t * (t - 1) / 2) ≤ 5 * t * (t - 1) := by
        have e : 5 * t * (t - 1) = 5 * (t * (t - 1)) := Nat.mul_assoc 5 t (t - 1)
        rw [e]; omega
      exact h1.trans (pow_le_pow_right₀ (by norm_num) h2)
    have hquad : 5 * t * (t - 1) + 554 * (1024 * 23) ≤ 896 * (t * 23) := by
      have key : ∀ u : ℤ, 783 ≤ u → u ≤ 1023 → 5 * (u + 1) * u + 554 * (1024 * 23) ≤ 896 * ((u + 1) * 23) :=
        fun u h1 h2 => by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
      obtain ⟨u, hu⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
      have h783 : 783 ≤ u := by omega
      have h1023 : u ≤ 1023 := by omega
      have hk := key (u : ℤ) (by exact_mod_cast h783) (by exact_mod_cast h1023)
      rw [hu, Nat.add_sub_cancel]
      exact_mod_cast hk
    have htot : (caBSq st 0 j) ^ (t * 23) ≤ ((2 : ℝ) ^ (896 : Nat)) ^ (t * 23) := by
      calc (caBSq st 0 j) ^ (t * 23)
          ≤ ((100 : ℝ) / 74) ^ (t * (t - 1) / 2 * 23) * ((2 : ℝ) ^ (554 : Nat)) ^ (1024 * 23) := hpow23
        _ ≤ (2 : ℝ) ^ (5 * t * (t - 1)) * (2 : ℝ) ^ (554 * (1024 * 23)) := by
            rw [← pow_mul]; exact mul_le_mul_of_nonneg_right hq_step (by positivity)
        _ = (2 : ℝ) ^ (5 * t * (t - 1) + 554 * (1024 * 23)) := by rw [← pow_add]
        _ ≤ (2 : ℝ) ^ (896 * (t * 23)) := pow_le_pow_right₀ (by norm_num) hquad
        _ = ((2 : ℝ) ^ (896 : Nat)) ^ (t * 23) := by rw [pow_mul]
    by_contra hgt
    push_neg at hgt
    have hlt := pow_lt_pow_left₀ hgt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (896 : Nat)) (by omega : t * 23 ≠ 0)
    linarith only [htot, hlt]

private theorem w14_top_log_to_blockPot_step {k i L epsP : Nat} {st : Core.State k k}
    (hbdry : TargetBounds.Boundary st) (hk2 : 2 ≤ k) (hL2 : 2 ≤ L) (hiL : i + L ≤ k)
    (hlog : Real.log (((D st ⟨i + 1, by omega⟩ : Int) : ℝ) / ((D st ⟨i, by omega⟩ : Int) : ℝ)) ≤
      ((lnGbCENat180 L + epsP : Nat) : ℝ) / (D24 : ℝ) +
      Real.log (((D st ⟨i + L, by omega⟩ : Int) : ℝ) / ((D st ⟨i, by omega⟩ : Int) : ℝ)) / (L : ℝ)) :
    blockPot st 0 k (by omega) (i + 1) ≤
      ((L - 1 : Nat) : ℝ) / (L : ℝ) * blockPot st 0 k (by omega) i +
      (1 : ℝ) / (L : ℝ) * blockPot st 0 k (by omega) (i + L) +
      ((lnGbCENat180 L + epsP : Nat) : ℝ) / (D24 : ℝ) := by
  have hD_pos : ∀ (q : Nat) (hq : q ≤ k), (0 : ℝ) < ((D st ⟨q, by omega⟩ : Int) : ℝ) := fun q hq =>
    by exact_mod_cast (hbdry.determinant ⟨q, by omega⟩).1
  have hlog_rel : ∀ (a b : Nat) (ha : a ≤ k) (hb : b ≤ k),
      Real.log (((D st ⟨a, by omega⟩ : Int) : ℝ) / ((D st ⟨b, by omega⟩ : Int) : ℝ)) =
      Real.log (((D st ⟨a, by omega⟩ : Int) : ℝ) / ((D st ⟨0, by omega⟩ : Int) : ℝ)) -
      Real.log (((D st ⟨b, by omega⟩ : Int) : ℝ) / ((D st ⟨0, by omega⟩ : Int) : ℝ)) := fun a b ha hb => by
    rw [← Real.log_div (div_pos (hD_pos a ha) (hD_pos 0 (Nat.zero_le _))).ne'
      (div_pos (hD_pos b hb) (hD_pos 0 (Nat.zero_le _))).ne']
    congr 1; rw [div_div_div_cancel_right₀ (hD_pos 0 (Nat.zero_le _)).ne']
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLm1 : ((L - 1 : Nat) : ℝ) / (L : ℝ) = 1 - (1 : ℝ) / (L : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp [hL_pos.ne']
  have h1 := hlog_rel (i + 1) i (by omega) (by omega)
  have h2 := hlog_rel (i + L) i hiL (by omega)
  rw [h1, h2] at hlog
  unfold blockPot
  rw [dif_pos (by omega), dif_pos (by omega), dif_pos hiL]
  simp only [Nat.zero_add]
  set A := Real.log (((D st ⟨k, by omega⟩ : Int) : ℝ) / ((D st ⟨0, by omega⟩ : Int) : ℝ))
  have hlin : ((L - 1 : Nat) : ℝ) / (L : ℝ) * ((i : ℝ) / (k : ℝ)) +
      (1 : ℝ) / (L : ℝ) * (((i + L : Nat) : ℝ) / (k : ℝ)) = (((i + 1 : Nat) : ℝ) / (k : ℝ)) := by
    rw [hLm1]; push_cast; field_simp [hL_pos.ne', hk_pos.ne']; ring
  have hA : ((L - 1 : Nat) : ℝ) / (L : ℝ) * (((i : ℝ) / (k : ℝ)) * A) +
      (1 : ℝ) / (L : ℝ) * ((((i + L : Nat) : ℝ) / (k : ℝ)) * A) = (((i + 1 : Nat) : ℝ) / (k : ℝ)) * A := by
    calc _ = (((L - 1 : Nat) : ℝ) / (L : ℝ) * ((i : ℝ) / (k : ℝ)) +
          (1 : ℝ) / (L : ℝ) * (((i + L : Nat) : ℝ) / (k : ℝ))) * A := by ring
      _ = _ := by rw [hlin]
  rw [hLm1] at hA ⊢
  have hdiv : Real.log (((D st ⟨i + L, by omega⟩ : Int) : ℝ) / ((D st ⟨0, by omega⟩ : Int) : ℝ)) / (L : ℝ) =
      (1 : ℝ) / (L : ℝ) * Real.log (((D st ⟨i + L, by omega⟩ : Int) : ℝ) / ((D st ⟨0, by omega⟩ : Int) : ℝ)) := by ring
  have hdiv2 : (Real.log (((D st ⟨i + L, by omega⟩ : Int) : ℝ) / ((D st ⟨0, by omega⟩ : Int) : ℝ)) -
      Real.log (((D st ⟨i, by omega⟩ : Int) : ℝ) / ((D st ⟨0, by omega⟩ : Int) : ℝ))) / (L : ℝ) =
      (1 : ℝ) / (L : ℝ) * (Real.log (((D st ⟨i + L, by omega⟩ : Int) : ℝ) / ((D st ⟨0, by omega⟩ : Int) : ℝ)) -
      Real.log (((D st ⟨i, by omega⟩ : Int) : ℝ) / ((D st ⟨0, by omega⟩ : Int) : ℝ))) := by ring
  rw [hdiv2] at hlog
  linarith only [hlog, hA]

/-- Exact cycle budget for one position `pos` (`L = min e.beta (k - pos)`) of `e`. -/
def w14StagePosCycles (k : Nat) (e : W14SchedEntry) (pos : Nat) : Nat :=
  (if e.useDP then w14C_TOP (min e.beta (k - pos)) else w6C_Inner e.beta) + W6_C_HEXLLL + 1000000

/-- Exact sum of `w14StagePosCycles k e` over `rem` positions starting at `pos`. -/
def w14StageRemCycles (k : Nat) (e : W14SchedEntry) : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, pos => w14StagePosCycles k e pos + w14StageRemCycles k e rem (pos + 1)

/-- Fast-evaluating exact cycle budget for one tour of a single `W14SchedEntry` at dimension `k`:
factors out the constant prefix `pos < min lim (k - e.beta)` (evaluating `w14C_TOP e.beta` once)
and sums the exact shrinking tail `min e.beta (k - pos)`! -/
def w14StageOneTourCycles (k : Nat) (e : W14SchedEntry) : Nat :=
  let lim := min e.maxPos (k - 1)
  if e.useDP then
    let flat := min lim (k - e.beta)
    flat * (w14C_TOP e.beta + W6_C_HEXLLL + 1000000) +
      w14StageRemCycles k e (lim - flat) flat
  else
    lim * (w6C_Inner e.beta + W6_C_HEXLLL + 1000000)

/-- Exact cycle budget for a single `W14SchedEntry` at dimension `k`. -/
def w14StageCycles (k : Nat) (e : W14SchedEntry) : Nat :=
  e.tours * (w14StageOneTourCycles k e + 50) + 20

/-- Exact cycle budget for a list of stages at dimension `k`. -/
def w14StagesCycles (k : Nat) (sched : List W14SchedEntry) : Nat :=
  (sched.map (w14StageCycles k)).sum

/-- Total Wave-14 cycle budget at dimension `k` (includes startup + HexLLL + output + all stages). -/
def w14TotalCycles (sched : List W14SchedEntry) (k : Nat) : Nat :=
  w14StagesCycles k sched + 10000000000000000000000000000000

private theorem w14StageRemCycles_add (k : Nat) (e : W14SchedEntry) (a b pos : Nat) :
    w14StageRemCycles k e (a + b) pos =
      w14StageRemCycles k e a pos + w14StageRemCycles k e b (pos + a) := by
  induction a generalizing pos with
  | zero => simp [w14StageRemCycles]
  | succ a' ih =>
    rw [Nat.succ_add, w14StageRemCycles, w14StageRemCycles, ih (pos + 1), ← Nat.add_assoc,
      show pos + 1 + a' = pos + (a' + 1) by omega]

private theorem w14StageRemCycles_const (k : Nat) (e : W14SchedEntry) (c : Nat) :
    ∀ rem pos, (∀ i < rem, w14StagePosCycles k e (pos + i) = c) →
      w14StageRemCycles k e rem pos = rem * c := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [w14StageRemCycles]
  | succ r ih =>
    intro pos hc
    rw [w14StageRemCycles, show pos = pos + 0 from rfl, hc 0 (Nat.zero_lt_succ r),
      ih (pos + 1) (fun i hi => by rw [show pos + 1 + i = pos + (i + 1) by omega]; exact hc (i + 1) (by omega)),
      Nat.succ_mul, Nat.add_comm]

private theorem w14StageRemCycles_eq_oneTour (k : Nat) (e : W14SchedEntry) :
    w14StageRemCycles k e (min e.maxPos (k - 1)) 0 = w14StageOneTourCycles k e := by
  unfold w14StageOneTourCycles
  set lim := min e.maxPos (k - 1)
  cases hdp : e.useDP with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact w14StageRemCycles_const k e _ lim 0 (fun _ _ => by unfold w14StagePosCycles; simp [hdp])
  | true =>
    simp only [↓reduceIte]
    set flat := min lim (k - e.beta)
    have hsplit : lim = flat + (lim - flat) := by omega
    conv_lhs => rw [hsplit]
    rw [w14StageRemCycles_add, Nat.zero_add, w14StageRemCycles_const k e (w14C_TOP e.beta + W6_C_HEXLLL + 1000000) flat 0 (fun i hi => by
      unfold w14StagePosCycles
      have hmin : min e.beta (k - i) = e.beta := by omega
      simp [hdp, hmin])]

private theorem w14StagePosCycles_mono_k {k₁ k₂ : Nat} (h : k₁ ≤ k₂) (e : W14SchedEntry) (pos : Nat) :
    w14StagePosCycles k₁ e pos ≤ w14StagePosCycles k₂ e pos := by
  unfold w14StagePosCycles
  cases hdp : e.useDP with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    exact Nat.add_le_add_right (Nat.add_le_add_right (w14C_TOP_mono (by omega)) _) _

private theorem w14StageRemCycles_mono_rem (k : Nat) (e : W14SchedEntry) :
    ∀ {r₁ r₂ pos}, r₁ ≤ r₂ → w14StageRemCycles k e r₁ pos ≤ w14StageRemCycles k e r₂ pos := by
  intro r₁
  induction r₁ with
  | zero => intro _ _ _; exact Nat.zero_le _
  | succ r₁' ih =>
    intro r₂ pos hr
    cases r₂ with
    | zero => omega
    | succ r₂' =>
      exact Nat.add_le_add_left (ih (by omega)) _

private theorem w14StageRemCycles_mono_k {k₁ k₂ : Nat} (h : k₁ ≤ k₂) (e : W14SchedEntry) :
    ∀ rem pos, w14StageRemCycles k₁ e rem pos ≤ w14StageRemCycles k₂ e rem pos := by
  intro rem
  induction rem with
  | zero => intro _; exact le_rfl
  | succ r ih =>
    intro pos
    exact Nat.add_le_add (w14StagePosCycles_mono_k h e pos) (ih (pos + 1))

theorem w14E_stageCycles_mono {k₁ k₂ : Nat} (h : k₁ ≤ k₂) (e : W14SchedEntry) :
    w14StageCycles k₁ e ≤ w14StageCycles k₂ e := by
  unfold w14StageCycles
  have h1 : w14StageOneTourCycles k₁ e ≤ w14StageOneTourCycles k₂ e := by
    rw [← w14StageRemCycles_eq_oneTour, ← w14StageRemCycles_eq_oneTour]
    exact (w14StageRemCycles_mono_rem k₁ e (by omega)).trans (w14StageRemCycles_mono_k h e _ 0)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right h1 _)) _

theorem w14E_stagesCycles_mono {k₁ k₂ : Nat} (h : k₁ ≤ k₂) (sched : List W14SchedEntry) :
    w14StagesCycles k₁ sched ≤ w14StagesCycles k₂ sched := by
  unfold w14StagesCycles
  induction sched with
  | nil => simp only [List.map_nil, List.sum_nil, Nat.le_refl]
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (w14E_stageCycles_mono h e) ih

theorem w14TotalCycles_mono_k {sched : List W14SchedEntry} {k₁ k₂ : Nat} (h : k₁ ≤ k₂) :
    w14TotalCycles sched k₁ ≤ w14TotalCycles sched k₂ := by
  have := w14E_stagesCycles_mono h sched
  unfold w14TotalCycles
  omega

private theorem w14_hexExact_le : 12 * CellOuter64.nativeBudget + 16 ≤ W6_C_HEXLLL :=
  Nat.le_of_ble_eq_true (by decide)

private theorem w14_coreExact_le : 12 * CellRiscv64.coreBudget + 500000 ≤ 10000000000000000000000000000000 :=
  Nat.le_of_ble_eq_true (by decide)

private theorem w14_outputLimbs_mono_p {p₁ p₂ a b : Nat} (hp : p₁ ≤ p₂) :
    outputLimbs p₁ a b ≤ outputLimbs p₂ a b := by
  unfold outputLimbs
  apply (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).mpr
  have hbits : riscvDimensionEntryBits p₁ ≤ riscvDimensionEntryBits p₂ := by
    unfold riscvDimensionEntryBits
    have hq : p₁ ⌈/⌉ BASIS_DIMENSION_DIVISOR ≤ p₂ ⌈/⌉ BASIS_DIMENSION_DIVISOR :=
      (ceilDiv_le_iff_le_mul (by decide : 0 < BASIS_DIMENSION_DIVISOR)).mpr
        (hp.trans ((gc_mul_ceilDiv (by decide : 0 < BASIS_DIMENSION_DIVISOR)).le_u_l p₂))
    omega
  exact (by omega : _ ≤ riscvDimensionEntryBits p₂ + OUTPUT_DIMENSION_BITS + ((a ⌈/⌉ b).log2 + 1) + SIGN_BIT_COUNT).trans
    ((gc_mul_ceilDiv (by decide : 0 < WORD_BITS)).le_u_l _)

/-! ## Section 1: Uniform Stage Execution (`w14_stage_at`) & Exit (`w14_exit_at`) -/

private theorem w14_approxSVP_to_log {k pos s_len : Nat} {stOut : Core.State k k}
    (hbdry : TargetBounds.Boundary stOut) (hs2 : 2 ≤ s_len) (hs125 : s_len ≤ 125) (hstop : pos + s_len ≤ k)
    (hsvp : W6ApproxSVP stOut pos s_len) :
    Real.log (((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ)) ≤
      ((lnGbCENat180 s_len + W14_EPS_PRE : Nat) : ℝ) / (D24 : ℝ) +
      Real.log (((D stOut ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ)) / (s_len : ℝ) := by
  let Dfun : Nat → ℝ := fun q => if hq : q ≤ s_len then ((D stOut ⟨pos + q, by omega⟩ : Int) : ℝ) else 1
  let μfun : Nat → Nat → ℝ := fun j i => if hj : j < s_len then if hi : i < s_len then
    ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs stOut.b) ⟨pos + j, by omega⟩ ⟨pos + i, by omega⟩ : Rat) : ℝ) else 0 else 0
  have hDo_pos : ∀ q (hq : q ≤ s_len), (0 : ℝ) < ((D stOut ⟨pos + q, by omega⟩ : Int) : ℝ) := fun q hq => by
    exact_mod_cast (hbdry.determinant ⟨pos + q, by omega⟩).1
  obtain ⟨v0, hv0_nz, hv0_le⟩ := w6_hermite_short_exists (s := s_len) (D := Dfun) (μ := μfun) hs2 (by omega)
    (fun q hq => by dsimp only [Dfun]; rw [dif_pos hq]; exact hDo_pos q hq)
    (fun i hi => by dsimp only [μfun]; rw [dif_pos hi, dif_pos hi, Hex.GramSchmidt.Int.coeffs_diag, Rat.cast_one])
  have hsvp_v := hsvp hstop (fun u => v0 u.1) (by obtain ⟨l, hl, hne⟩ := hv0_nz; exact ⟨⟨l, hl⟩, hne⟩)
  have hproj_eq : (projectedNormSq stOut.b pos (pos + s_len) (fun u => v0 u.1) : ℝ) =
      ∑ i ∈ Finset.Ico 0 s_len, (Dfun (i + 1) / Dfun i) *
        ((v0 i : ℝ) + ∑ l ∈ Finset.Ico (i + 1) s_len, μfun l i * (v0 l : ℝ)) ^ 2 := by
    have hm := enumTruePartial_mul_eq_projectedNormSq (st0 := stOut) (pos := pos) (s_eff := s_len)
      hbdry (by omega) hstop (by norm_num : (0 : ℝ) < 1) v0
    dsimp only at hm; rw [one_mul] at hm; rw [← hm]; unfold enumTruePartial enumTrueResidual
    apply Finset.sum_congr rfl; intro i hi; rw [Finset.mem_Ico] at hi
    dsimp only [Dfun, μfun]; simp only [dif_pos (by omega : pos + i + 1 ≤ k), dif_pos (by omega : i + 1 ≤ s_len), dif_pos (by omega : i ≤ s_len), div_one, show pos + (i + 1) = pos + i + 1 by omega]
    congr 2; congr 1; apply Finset.sum_congr rfl; intro l hl; rw [Finset.mem_Ico] at hl
    simp only [dif_pos (by omega : pos + l < k), dif_pos (by omega : pos + i < k), dif_pos hl.2, dif_pos hi.2]
  rw [hproj_eq] at hsvp_v
  have hgb : gammaBarRatCE160 s_len = gammaBarRatCE180 s_len := by
    unfold gammaBarRatCE180 gammaBarRatCE160 gammaBarCENum180; rw [if_pos (by omega)]
  have hmul : ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) ≤
      (1 + (1 : ℝ) / 16384) * ((gammaBarRatCE180 s_len : Rat) : ℝ) *
      (((D stOut ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ)) := by
    have h1 := hsvp_v.trans (mul_le_mul_of_nonneg_left hv0_le (by norm_num))
    try rw [hgb] at h1
    dsimp only [Dfun] at h1
    simp only [dif_pos le_rfl, dif_pos (Nat.zero_le _), Nat.add_zero] at h1; linarith only [h1]
  have h16384 : (1 + (1 : ℝ) / 16384) ≤ Real.exp ((W14_EPS_PRE : ℝ) / (D24 : ℝ)) := by
    have h1 : (1 + (1 : ℝ) / 16384) ≤ 1 + (W14_EPS_PRE : ℝ) / (D24 : ℝ) := by unfold W14_EPS_PRE D24; norm_num
    exact h1.trans (by have := Real.add_one_le_exp ((W14_EPS_PRE : ℝ) / (D24 : ℝ)); linarith only [this])
  have hgb_exp : ((gammaBarRatCE180 s_len : Rat) : ℝ) ≤ Real.exp ((lnGbCENat180 s_len : ℝ) / (D24 : ℝ)) :=
    gammaBarRatCE180_le_exp_lnGbCENat180 hs2 (by omega)
  have hDr_pos : 0 < ((D stOut ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) :=
    div_pos (hDo_pos s_len le_rfl) (hDo_pos 0 (Nat.zero_le _))
  have hcomb : ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) ≤
      Real.exp (((lnGbCENat180 s_len + W14_EPS_PRE : Nat) : ℝ) / (D24 : ℝ) +
        Real.log (((D stOut ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ)) / (s_len : ℝ)) := by
    have hrp : Real.exp (Real.log (((D stOut ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ)) / (s_len : ℝ)) =
        (((D stOut ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ)) ^ ((1 : ℝ) / (s_len : ℝ)) := by
      rw [Real.rpow_def_of_pos hDr_pos]; congr 1; ring
    rw [Real.exp_add, Nat.cast_add, add_div, Real.exp_add, hrp]
    have hprod := mul_le_mul h16384 hgb_exp (gammaBarRatCE180_pos_real (by omega) (by omega)).le (Real.exp_pos _).le
    rw [mul_comm (Real.exp ((W14_EPS_PRE : ℝ) / (D24 : ℝ)))] at hprod
    exact hmul.trans (mul_le_mul_of_nonneg_right hprod (Real.rpow_pos_of_pos hDr_pos _).le)
  have hlhs_pos : 0 < ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) :=
    div_pos (hDo_pos 1 (by omega)) (hDo_pos 0 (Nat.zero_le _))
  have := Real.log_le_log hlhs_pos hcomb
  rwa [Real.log_exp] at this

private theorem w14_stage_pos_loop_at {maxDim S a b p k stageOff : Nat} {cfg1 : W6Config}
    (e : W14SchedEntry) (basis : Basis k)
    (hw : W14SpaceOk maxDim cfg1 S a b) (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hinput : RiscvDimensionInput p basis)
    (hb0 : cfg1.b0 = 52) (hb1 : cfg1.b1 = 96) (hb2_eq : cfg1.b2 = 125) (htIn : cfg1.tInner = 25)
    (hbeta52 : 52 ≤ cfg1.beta) (hbeta_ge : 172 ≤ cfg1.beta) (hbeta172 : cfg1.beta ≤ 172)
    (he_b2 : 2 ≤ e.beta) (he_bmax : e.beta ≤ if e.useDP then 172 else 125)
    (he_maxPos : e.maxPos ≤ 1024) (hstage_lt : w14EntryBase cfg1 + stageOff + 64 < 2 ^ 18)
    (hslStage : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + stageOff) (w14StageCode (w14EntryBase cfg1) stageOff e))
    (hslTramp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTramp) w14TrampCode)
    (hslNest : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffEntryLoop) (w14NestedHandlerCode (w14EntryBase cfg1)))
    (hslUnpkR : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffUnpackRows) w14UnpackBlockRowsCode)
    (hslPackR : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffPackRows) w14PackBlockRowsCode)
    (hslSvp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualSvp) (w14DualSvpModeBCode (w14EntryBase cfg1)))
    (hslHkz : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualHkz) (w14DualHkzCode (w14EntryBase cfg1)))
    (hslTop : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTopDP) (w14SolveBlockTopDPCode (w14EntryBase cfg1) 125 25))
    (hslLib : W14LibSlices (w6Image cfg1) (w14EntryBase cfg1 + w14OffLib))
    (hslEucl : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffEuclid) Compressor.Adapters.dualEuclidCode)
    (st0 : Core.State k k) (vals0 : Heap) (s0 : State)
    (hpc : s0.pc = pcAt (w14EntryBase cfg1 + stageOff + 5))
    (hx28 : s0.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx29 : s0.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hx30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hslot2 : s0.getMem (slotAddress (w6Heap cfg1 p k a b) 2) = BitVec.ofNat 64 k)
    (hctrlN : s0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_N) = BitVec.ofNat 64 k)
    (hctrlSP : s0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_SP) = 0#64)
    (hctrlI : s0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_OUTER_I) = 0#64)
    (hreal : Realizes s0 (w6Heap cfg1 p k a b) vals0)
    (hview : Controller64.NativeView (project vals0) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hlll : Hex.isLLLReduced st0.b (99 / 100) (1 / 2))
    (hconst : CellLovasz64.Constants vals0)
    (hdet0 : Hex.GramSchmidt.Int.gramDet st0.b k le_rfl = Hex.GramSchmidt.Int.gramDet (LLLInputBasis.fromBasis basis) k le_rfl)
    (hlat0 : ∀ v, Hex.Matrix.memLattice st0.b v ↔ Hex.Matrix.memLattice (LLLInputBasis.fromBasis basis) v)
    (hce : W6CEValid s0 (w6Heap cfg1 p k a b) cfg1.beta)
    (pPrev : Nat) (hcausal : k ≤ pPrev ∨ e.maxPos + e.beta ≤ pPrev + 1)
    (S_in : List Nat)
    (hpot_in : 2 ≤ k → ∀ r ≤ min k pPrev, blockPot st0 0 k (by omega) r ≤ (S_in.getD r 0 : ℝ) / (D24 : ℝ)) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    let epsP := if e.useDP then W14_EPS_172 else W14_EPS_PRE
    ∃ t stp cy valsOut stOut,
      Cps (w6Image cfg1) (some regs1) s0 t stp cy ∧
      t.pc = pcAt (w14EntryBase cfg1 + stageOff + 28) ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      t.getReg .x30 = BitVec.ofNat 64 k ∧
      Realizes t heap1 valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      Hex.isLLLReduced stOut.b (99 / 100) (1 / 2) ∧
      CellLovasz64.Constants valsOut ∧
      Hex.GramSchmidt.Int.gramDet stOut.b k le_rfl = Hex.GramSchmidt.Int.gramDet (LLLInputBasis.fromBasis basis) k le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice (LLLInputBasis.fromBasis basis) v) ∧
      (2 ≤ k → ∀ r ≤ coneValidTop k e.maxPos,
        blockPot stOut 0 k (by omega) r ≤ ((gsConeStep k e.maxPos e.beta epsP S_in).getD r 0 : ℝ) / (D24 : ℝ)) ∧
      t.getMem (w6CtrlAddr heap1 CTRL_SP) = 0#64 ∧
      t.getMem (w6CtrlAddr heap1 CTRL_OUTER_T) = s0.getMem (w6CtrlAddr heap1 CTRL_OUTER_T) ∧
      t.getMem (w6CtrlAddr heap1 CTRL_N) = BitVec.ofNat 64 k ∧
      W6CEValid t heap1 cfg1.beta ∧
      (∀ sl ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress heap1 sl) = s0.getMem (slotAddress heap1 sl)) ∧
      stp ≤ w14StageOneTourCycles k e + 20 ∧
      cy ≤ w14StageOneTourCycles k e + 20 := by
  intro heap1 regs1 epsP
  let base := w14EntryBase cfg1 + stageOff
  let lim := min e.maxPos (k - 1)
  have hs := hw.hs1
  have hp1024 : p ≤ 1024 := hp.trans hs.maxDim_le
  have hk1024 : k ≤ 1024 := hkp.trans hp1024
  have hsp_lt := (hs.layout_facts hkp hp).2.2.2.1
  have hlt64_c : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → heap1 + W6_BASE_OFF + off < 2 ^ 64 := fun off hoff => by
    have h1 := hw.w14_space_lt hkp hp
    have h2 : W6_BASE_OFF + off < w14TotalScratchBytes := by
      unfold w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF CA_BASE_OFF W6_BASE_OFF CA_GUARD_BYTES; omega
    have h3 : heap1 = w6Heap cfg1 p k a b := rfl
    omega
  let gStart : Nat → ℝ := fun r => if hr : r ≤ k then blockPot st0 0 k (by omega) r else 0
  have hgStart_k : gStart k = 0 := by dsimp only [gStart]; rw [dif_pos le_rfl]; exact blockPot_s (by omega) (by omega)
  have hgStart_le : 2 ≤ k → ∀ r ≤ min k pPrev, gStart r ≤ (S_in.getD r 0 : ℝ) / (D24 : ℝ) := fun hk2 r hr => by
    dsimp only [gStart]; rw [dif_pos (by omega)]; exact hpot_in hk2 r hr
  -- Induction on remaining positions `rem = lim - pos`:
  have hloop : ∀ (rem pos : Nat), pos + rem = lim →
      ∀ (stC : Core.State k k) (valsC : Heap) (sC : State) (g' : Nat → ℝ),
        sC.pc = pcAt (base + 5) →
        sC.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) →
        sC.getReg .x29 = BitVec.ofNat 64 heap1 →
        sC.getReg .x30 = BitVec.ofNat 64 k →
        sC.getMem (slotAddress heap1 2) = BitVec.ofNat 64 k →
        sC.getMem (w6CtrlAddr heap1 CTRL_N) = BitVec.ofNat 64 k →
        sC.getMem (w6CtrlAddr heap1 CTRL_SP) = 0#64 →
        sC.getMem (w6CtrlAddr heap1 CTRL_OUTER_I) = BitVec.ofNat 64 pos →
        Realizes sC heap1 valsC →
        Controller64.NativeView (project valsC) stC →
        TargetBounds.Boundary stC →
        Hex.isLLLReduced stC.b (99 / 100) (1 / 2) →
        CellLovasz64.Constants valsC →
        Hex.GramSchmidt.Int.gramDet stC.b k le_rfl = Hex.GramSchmidt.Int.gramDet (LLLInputBasis.fromBasis basis) k le_rfl →
        (∀ v, Hex.Matrix.memLattice stC.b v ↔ Hex.Matrix.memLattice (LLLInputBasis.fromBasis basis) v) →
        W6CEValid sC heap1 cfg1.beta →
        g' 0 = 0 → g' k = 0 →
        (∀ r ≤ pos, blockPot stC 0 k (by omega) r ≤ g' r) →
        (∀ r, min (pos + e.beta) k ≤ r → r ≤ k → blockPot stC 0 k (by omega) r ≤ gStart r) →
        (2 ≤ k → ∀ j < pos,
          let L := min e.beta (k - j)
          g' (j + 1) ≤ ((L - 1 : Nat) : ℝ) / (L : ℝ) * g' j + (1 : ℝ) / (L : ℝ) * gStart (j + L) +
            ((lnGbCENat180 L + epsP : Nat) : ℝ) / (D24 : ℝ)) →
        ∃ t stp cy valsOut stOut,
          Cps (w6Image cfg1) (some regs1) sC t stp cy ∧
          t.pc = pcAt (base + 28) ∧
          t.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
          t.getReg .x29 = BitVec.ofNat 64 heap1 ∧
          t.getReg .x30 = BitVec.ofNat 64 k ∧
          Realizes t heap1 valsOut ∧
          Controller64.NativeView (project valsOut) stOut ∧
          TargetBounds.Boundary stOut ∧
          Hex.isLLLReduced stOut.b (99 / 100) (1 / 2) ∧
          CellLovasz64.Constants valsOut ∧
          Hex.GramSchmidt.Int.gramDet stOut.b k le_rfl = Hex.GramSchmidt.Int.gramDet (LLLInputBasis.fromBasis basis) k le_rfl ∧
          (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice (LLLInputBasis.fromBasis basis) v) ∧
          (2 ≤ k → ∀ r ≤ coneValidTop k e.maxPos,
            blockPot stOut 0 k (by omega) r ≤ ((gsConeStep k e.maxPos e.beta epsP S_in).getD r 0 : ℝ) / (D24 : ℝ)) ∧
          t.getMem (w6CtrlAddr heap1 CTRL_SP) = 0#64 ∧
          t.getMem (w6CtrlAddr heap1 CTRL_OUTER_T) = sC.getMem (w6CtrlAddr heap1 CTRL_OUTER_T) ∧
          t.getMem (w6CtrlAddr heap1 CTRL_N) = BitVec.ofNat 64 k ∧
          W6CEValid t heap1 cfg1.beta ∧
          (∀ sl ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress heap1 sl) = sC.getMem (slotAddress heap1 sl)) ∧
          stp ≤ w14StageRemCycles k e rem pos + 20 ∧
          cy ≤ w14StageRemCycles k e rem pos + 20 := by
    intro rem
    induction rem with
    | zero =>
      intro pos hpos stC valsC sC g' hpcC h28C h29C h30C hsl2C hNC hSPC hIC hrlC hvwC hbdC hlllC hcoC hdetC hlatC hceC hg0 hgk hpref htail hsteps
      -- Steps `5..11 → 28`: compute `lim = min (k - 1) e.maxPos`, branch `pos ≥ lim` to `base + 28`!
      obtain ⟨a1, r5, ha1_pc, ha1_mem, hx2_a1, hra1⟩ := step_ld_buf_ex (regions := regs1)
        (fetch_of_slice hslStage (k := 5) (by rw [w14StageCode_length]; decide) hpcC) hpcC (w14_ctrl_buf hw hkp hp 32 (by decide) (by decide) false) (i := 0) (by decide)
        (by rw [h28C, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
      obtain ⟨a2, r6, ha2_pc, ha2_mem, hx3_a2, hra2⟩ := step_ld_buf_ex (regions := regs1)
        (fetch_of_slice hslStage (k := 6) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using ha1_pc)) (by simpa only [Nat.add_assoc, base] using ha1_pc)
        (w14_ctrl_buf hw hkp hp 48 (by decide) (by decide) false) (i := 0) (by decide)
        (by rw [hra1 .x28 (by decide), h28C, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
      obtain ⟨a3, r7, ha3_pc, ha3_mem, hx4_a3, hra3⟩ := step_addi_ex (regions := regs1)
        (fetch_of_slice hslStage (k := 7) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using ha2_pc)) (by simpa only [Nat.add_assoc, base] using ha2_pc) (by decide)
      obtain ⟨a4, r8, ha4_pc, ha4_mem, hx7_a4, hra4⟩ := step_li12_ex (regions := regs1)
        (fetch_of_slice hslStage (k := 8) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using ha3_pc)) (by simpa only [Nat.add_assoc, base] using ha3_pc) (by decide)
      have hx2_val : a4.getReg .x2 = BitVec.ofNat 64 pos := by
        rw [hra4 .x2 (by decide), hra3 .x2 (by decide), hra2 .x2 (by decide), hx2_a1, Nat.mul_zero, Nat.add_zero]
        unfold rdW; exact hIC
      have hx3_val : a2.getReg .x3 = BitVec.ofNat 64 k := by
        rw [hx3_a2, Nat.mul_zero, Nat.add_zero]; unfold rdW MachineState.getMem; rw [ha1_mem]
        change sC.getMem (BitVec.ofNat 64 (heap1 + W6_BASE_OFF + 48)) = _; exact hNC
      have hx4_val : a4.getReg .x4 = BitVec.ofNat 64 (k - 1) := by
        rw [hra4 .x4 (by decide), hx4_a3, hx3_val, show signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofInt 64 (-1) by decide]
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
        change (k + (2 ^ 64 - 1)) % 2 ^ 64 = k - 1; omega
      have hx7_val : a4.getReg .x7 = BitVec.ofNat 64 e.maxPos := by
        rw [hx7_a4, signExtend12_ofNat_small (by omega)]
      -- `9..10 → 11`: `x4 := min (k - 1) e.maxPos = lim`!
      have hmin : ∃ a5 stM, GuardedRunsLe regs1 (w6Image cfg1) a4 a5 stM stM ∧ stM ≤ 2 ∧
          a5.pc = pcAt (base + 11) ∧ a5.mem = a4.mem ∧ a5.getReg .x4 = BitVec.ofNat 64 lim ∧
          (∀ r, r ≠ .x4 → a5.getReg r = a4.getReg r) := by
        by_cases hlt : k - 1 < e.maxPos
        · obtain ⟨a5, r9, hp5, hm5, hr5⟩ := step_blt_taken_ex (regions := regs1)
            (fetch_of_slice hslStage (k := 9) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using ha4_pc)) (by simpa only [Nat.add_assoc, base] using ha4_pc)
            (by rw [hx4_val, hx7_val, bv64_toInt_small (by omega), bv64_toInt_small (by omega)]; omega)
            (w14_pcAt_br base (by omega) (by decide) (by decide))
          exact ⟨a5, 1, GuardedRunsLe.of_exact r9, by omega, hp5, hm5,
            by rw [hr5 .x4, hx4_val]; congr 1; unfold lim; omega, fun r _ => hr5 r⟩
        · obtain ⟨a5a, r9, hp5a, hm5a, hr5a⟩ := step_blt_nt_ex (regions := regs1)
            (fetch_of_slice hslStage (k := 9) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using ha4_pc)) (by simpa only [Nat.add_assoc, base] using ha4_pc)
            (by rw [hx4_val, hx7_val, bv64_toInt_small (by omega), bv64_toInt_small (by omega)]; omega)
          obtain ⟨a5, r10, hp5, hm5, hx4_5, hr5⟩ := step_mv_ex (regions := regs1)
            (fetch_of_slice hslStage (k := 10) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using hp5a)) (by simpa only [Nat.add_assoc, base] using hp5a) (by decide)
          exact ⟨a5, 2, GuardedRunsLe.of_exact (r9.thenDo r10), le_rfl, by simpa only [Nat.add_assoc, base] using hp5, hm5.trans hm5a,
            by rw [hx4_5, hr5a .x7, hx7_val]; congr 1; unfold lim; omega, fun r hr => (hr5 r hr).trans (hr5a r)⟩
      obtain ⟨a5, stM, rMin, hstM, ha5_pc, ha5_mem, hx4_a5, hra5⟩ := hmin
      obtain ⟨a6, r11, ha6_pc, ha6_mem, hra6⟩ := step_bge_taken_ex (regions := regs1)
        (fetch_of_slice hslStage (k := 11) (by rw [w14StageCode_length]; decide) ha5_pc) ha5_pc
        (by rw [hra5 .x2 (by decide), hx2_val, hx4_a5, bv64_toInt_small (by omega), bv64_toInt_small (by omega)]; omega)
        (w14_pcAt_br base (by omega) (by decide) (by decide))
      have hma6 : a6.mem = sC.mem := ha6_mem.trans (ha5_mem.trans (ha4_mem.trans (ha3_mem.trans (ha2_mem.trans ha1_mem))))
      have hkeep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → a6.getReg r = sC.getReg r := fun r hr => by
        have hne : r ≠ .x2 ∧ r ≠ .x3 ∧ r ≠ .x4 ∧ r ≠ .x7 := by rcases hr with rfl|rfl|rfl <;> decide
        exact (hra6 r).trans ((hra5 r hne.2.2.1).trans ((hra4 r hne.2.2.2).trans ((hra3 r hne.2.2.1).trans ((hra2 r hne.2.1).trans (hra1 r hne.1)))))
      have hpot_out : 2 ≤ k → ∀ r ≤ coneValidTop k e.maxPos,
          blockPot stC 0 k (by omega) r ≤ ((gsConeStep k e.maxPos e.beta epsP S_in).getD r 0 : ℝ) / (D24 : ℝ) := fun hk2 r hr => by
        have hgs := gsConeStep_sound (k := k) (p := e.maxPos) (β := e.beta) (epsP := epsP) (pPrev := pPrev)
          hk2 he_b2 hcausal (hgStart_le hk2) hgStart_k hg0 hgk (fun i hi => hsteps hk2 i (by unfold lim at hpos; omega)) r hr
        by_cases hrk : r = k
        · rw [hrk, blockPot_s (st := stC) (pos := 0) (s := k) (by omega) (by omega)]; positivity
        · have hrpos : r ≤ pos := by unfold coneValidTop at hr; unfold lim at hpos; split_ifs at hr <;> omega
          exact (hpref r hrpos).trans hgs
      have rTot := ((GuardedRunsLe.of_exact (((r5.thenDo r6).thenDo r7).thenDo r8)).thenDo rMin).thenDo (GuardedRunsLe.of_exact r11)
      obtain ⟨stT, cyT, cT, hstT, hcyT⟩ := guardedRunsLe_to_cps rTot
      refine ⟨a6, stT, cyT, valsC, stC, cT, ha6_pc,
        (hkeep .x28 (by simp)).trans h28C, (hkeep .x29 (by simp)).trans h29C, (hkeep .x30 (by simp)).trans h30C,
        realizes_of_memory hrlC hma6, hvwC, hbdC, hlllC, hcoC, hdetC, hlatC, hpot_out,
        by unfold MachineState.getMem; rw [hma6]; exact hSPC,
        by unfold MachineState.getMem; rw [hma6],
        by unfold MachineState.getMem; rw [hma6]; exact hNC,
        fun r hr1 hr2 => by unfold MachineState.getMem; rw [hma6]; exact hceC r hr1 hr2,
        fun sl _ => by unfold MachineState.getMem; rw [hma6],
        by dsimp only [w14StageRemCycles]; clear * - hstT hstM; omega, by dsimp only [w14StageRemCycles]; clear * - hcyT hstM; omega⟩
    | succ rem' ih =>
      intro pos hpos stC valsC sC g' hpcC h28C h29C h30C hsl2C hNC hSPC hIC hrlC hvwC hbdC hlllC hcoC hdetC hlatC hceC hg0 hgk hpref htail hsteps
      have hpos_lt : pos < lim := by omega
      have hk2 : 2 ≤ k := by unfold lim at hpos_lt; omega
      let L := min e.beta (k - pos)
      have hL2 : 2 ≤ L := by dsimp only [L]; unfold lim at hpos_lt; omega
      have hLb : L ≤ e.beta := Nat.min_le_left _ _
      have hiL : pos + L ≤ k := by dsimp only [L]; omega
      -- Steps `5..19`: compute `lim`, `pos < lim`, `L = min e.beta (k - pos)`, store `CTRL_CUR_{POS,S,IS_TOP}`!
      obtain ⟨a1, r5, ha1_pc, ha1_mem, hx2_a1, hra1⟩ := step_ld_buf_ex (regions := regs1)
        (fetch_of_slice hslStage (k := 5) (by rw [w14StageCode_length]; decide) hpcC) hpcC (w14_ctrl_buf hw hkp hp 32 (by decide) (by decide) false) (i := 0) (by decide)
        (by rw [h28C, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
      obtain ⟨a2, r6, ha2_pc, ha2_mem, hx3_a2, hra2⟩ := step_ld_buf_ex (regions := regs1)
        (fetch_of_slice hslStage (k := 6) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using ha1_pc)) (by simpa only [Nat.add_assoc, base] using ha1_pc)
        (w14_ctrl_buf hw hkp hp 48 (by decide) (by decide) false) (i := 0) (by decide)
        (by rw [hra1 .x28 (by decide), h28C, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
      obtain ⟨a3, r7, ha3_pc, ha3_mem, hx4_a3, hra3⟩ := step_addi_ex (regions := regs1)
        (fetch_of_slice hslStage (k := 7) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using ha2_pc)) (by simpa only [Nat.add_assoc, base] using ha2_pc) (by decide)
      obtain ⟨a4, r8, ha4_pc, ha4_mem, hx7_a4, hra4⟩ := step_li12_ex (regions := regs1)
        (fetch_of_slice hslStage (k := 8) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using ha3_pc)) (by simpa only [Nat.add_assoc, base] using ha3_pc) (by decide)
      have hx2_a4 : a4.getReg .x2 = BitVec.ofNat 64 pos := by
        rw [hra4 .x2 (by decide), hra3 .x2 (by decide), hra2 .x2 (by decide), hx2_a1, Nat.mul_zero, Nat.add_zero]
        unfold rdW; exact hIC
      have hx3_a4 : a4.getReg .x3 = BitVec.ofNat 64 k := by
        rw [hra4 .x3 (by decide), hra3 .x3 (by decide), hx3_a2, Nat.mul_zero, Nat.add_zero]
        unfold rdW MachineState.getMem; rw [ha1_mem]
        change sC.getMem (BitVec.ofNat 64 (heap1 + W6_BASE_OFF + 48)) = _; exact hNC
      have hx4_a4 : a4.getReg .x4 = BitVec.ofNat 64 (k - 1) := by
        rw [hra4 .x4 (by decide), hx4_a3, show a2.getReg .x3 = BitVec.ofNat 64 k by
          rw [hx3_a2, Nat.mul_zero, Nat.add_zero]; unfold rdW MachineState.getMem; rw [ha1_mem]
          change sC.getMem (BitVec.ofNat 64 (heap1 + W6_BASE_OFF + 48)) = _; exact hNC,
          show signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofInt 64 (-1) by decide]
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
        change (k + (2 ^ 64 - 1)) % 2 ^ 64 = k - 1; omega
      have hx7_a4v : a4.getReg .x7 = BitVec.ofNat 64 e.maxPos := by
        rw [hx7_a4, signExtend12_ofNat_small (by omega)]
      have hmin1 : ∃ a5 stM1, GuardedRunsLe regs1 (w6Image cfg1) a4 a5 stM1 stM1 ∧ stM1 ≤ 2 ∧
          a5.pc = pcAt (base + 11) ∧ a5.mem = a4.mem ∧ a5.getReg .x4 = BitVec.ofNat 64 lim ∧
          (∀ r, r ≠ .x4 → a5.getReg r = a4.getReg r) := by
        by_cases hlt : k - 1 < e.maxPos
        · obtain ⟨a5, r9, hp5, hm5, hr5⟩ := step_blt_taken_ex (regions := regs1)
            (fetch_of_slice hslStage (k := 9) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using ha4_pc)) (by simpa only [Nat.add_assoc, base] using ha4_pc)
            (by rw [hx4_a4, hx7_a4v, bv64_toInt_small (by omega), bv64_toInt_small (by omega)]; omega)
            (w14_pcAt_br base (by omega) (by decide) (by decide))
          exact ⟨a5, 1, GuardedRunsLe.of_exact r9, by omega, hp5, hm5,
            by rw [hr5 .x4, hx4_a4]; congr 1; unfold lim; omega, fun r _ => hr5 r⟩
        · obtain ⟨a5a, r9, hp5a, hm5a, hr5a⟩ := step_blt_nt_ex (regions := regs1)
            (fetch_of_slice hslStage (k := 9) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using ha4_pc)) (by simpa only [Nat.add_assoc, base] using ha4_pc)
            (by rw [hx4_a4, hx7_a4v, bv64_toInt_small (by omega), bv64_toInt_small (by omega)]; omega)
          obtain ⟨a5, r10, hp5, hm5, hx4_5, hr5⟩ := step_mv_ex (regions := regs1)
            (fetch_of_slice hslStage (k := 10) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using hp5a)) (by simpa only [Nat.add_assoc, base] using hp5a) (by decide)
          exact ⟨a5, 2, GuardedRunsLe.of_exact (r9.thenDo r10), le_rfl, by simpa only [Nat.add_assoc, base] using hp5, hm5.trans hm5a,
            by rw [hx4_5, hr5a .x7, hx7_a4v]; congr 1; unfold lim; omega, fun r hr => (hr5 r hr).trans (hr5a r)⟩
      obtain ⟨a5, stM1, rMin1, hstM1, ha5_pc, ha5_mem, hx4_a5, hra5⟩ := hmin1
      obtain ⟨a6, r11, ha6_pc, ha6_mem, hra6⟩ := step_bge_nt_ex (regions := regs1)
        (fetch_of_slice hslStage (k := 11) (by rw [w14StageCode_length]; decide) ha5_pc) ha5_pc
        (by rw [hra5 .x2 (by decide), hx2_a4, hx4_a5, bv64_toInt_small (by omega), bv64_toInt_small (by omega)]; omega)
      obtain ⟨a7, r12, ha7_pc, ha7_mem, hx5_a7, hra7⟩ := step_sub_ex (regions := regs1)
        (fetch_of_slice hslStage (k := 12) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using ha6_pc)) (by simpa only [Nat.add_assoc, base] using ha6_pc) (by decide)
      obtain ⟨a8, r13, ha8_pc, ha8_mem, hx6_a8, hra8⟩ := step_li12_ex (regions := regs1)
        (fetch_of_slice hslStage (k := 13) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using ha7_pc)) (by simpa only [Nat.add_assoc, base] using ha7_pc) (by decide)
      have hx5_a8 : a8.getReg .x5 = BitVec.ofNat 64 (k - pos) := by
        rw [hra8 .x5 (by decide), hx5_a7, hra6 .x3, hra5 .x3 (by decide), hx3_a4, hra6 .x2, hra5 .x2 (by decide), hx2_a4]
        exact bv64_sub (by omega)
      have hx6_a8v : a8.getReg .x6 = BitVec.ofNat 64 e.beta := by
        have h172 : e.beta ≤ 172 := by split_ifs at he_bmax <;> omega
        rw [hx6_a8, signExtend12_ofNat_small (by omega)]
      have hmin2 : ∃ a9 stM2, GuardedRunsLe regs1 (w6Image cfg1) a8 a9 stM2 stM2 ∧ stM2 ≤ 2 ∧
          a9.pc = pcAt (base + 16) ∧ a9.mem = a8.mem ∧ a9.getReg .x5 = BitVec.ofNat 64 L ∧
          (∀ r, r ≠ .x5 → a9.getReg r = a8.getReg r) := by
        have h172 : e.beta ≤ 172 := by split_ifs at he_bmax <;> omega
        by_cases hlt : k - pos < e.beta
        · obtain ⟨a9, r14, hp9, hm9, hr9⟩ := step_blt_taken_ex (regions := regs1)
            (fetch_of_slice hslStage (k := 14) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using ha8_pc)) (by simpa only [Nat.add_assoc, base] using ha8_pc)
            (by rw [hx5_a8, hx6_a8v, bv64_toInt_small (by omega), bv64_toInt_small (by omega)]; omega)
            (w14_pcAt_br base (by omega) (by decide) (by decide))
          exact ⟨a9, 1, GuardedRunsLe.of_exact r14, by omega, hp9, hm9,
            by rw [hr9 .x5, hx5_a8]; congr 1; dsimp only [L]; omega, fun r _ => hr9 r⟩
        · obtain ⟨a9a, r14, hp9a, hm9a, hr9a⟩ := step_blt_nt_ex (regions := regs1)
            (fetch_of_slice hslStage (k := 14) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using ha8_pc)) (by simpa only [Nat.add_assoc, base] using ha8_pc)
            (by rw [hx5_a8, hx6_a8v, bv64_toInt_small (by omega), bv64_toInt_small (by omega)]; omega)
          obtain ⟨a9, r15, hp9, hm9, hx5_9, hr9⟩ := step_mv_ex (regions := regs1)
            (fetch_of_slice hslStage (k := 15) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using hp9a)) (by simpa only [Nat.add_assoc, base] using hp9a) (by decide)
          exact ⟨a9, 2, GuardedRunsLe.of_exact (r14.thenDo r15), le_rfl, by simpa only [Nat.add_assoc, base] using hp9, hm9.trans hm9a,
            by rw [hx5_9, hr9a .x6, hx6_a8v]; congr 1; dsimp only [L]; omega, fun r hr => (hr9 r hr).trans (hr9a r)⟩
      obtain ⟨a9, stM2, rMin2, hstM2, ha9_pc, ha9_mem, hx5_a9, hra9⟩ := hmin2
      have ha9_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → a9.getReg r = sC.getReg r := fun r hr => by
        have hne : r ≠ .x2 ∧ r ≠ .x3 ∧ r ≠ .x4 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 := by rcases hr with rfl|rfl|rfl <;> decide
        exact (hra9 r hne.2.2.2.1).trans ((hra8 r hne.2.2.2.2.1).trans ((hra7 r hne.2.2.2.1).trans ((hra6 r).trans ((hra5 r hne.2.2.1).trans ((hra4 r hne.2.2.2.2.2).trans ((hra3 r hne.2.2.1).trans ((hra2 r hne.2.1).trans (hra1 r hne.1))))))))
      have hx28_a9 : a9.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) := (ha9_keep .x28 (by simp)).trans h28C
      have hma9 : a9.mem = sC.mem := ha9_mem.trans (ha8_mem.trans (ha7_mem.trans (ha6_mem.trans (ha5_mem.trans (ha4_mem.trans (ha3_mem.trans (ha2_mem.trans ha1_mem)))))))
      obtain ⟨a10, r16, ha10_pc, hwa10, hfa10, hra10⟩ := step_sd_buf_ex (regions := regs1)
        (fetch_of_slice hslStage (k := 16) (by rw [w14StageCode_length]; decide) ha9_pc) ha9_pc
        (w14_ctrl_buf hw hkp hp 64 (by decide) (by decide) true) (i := 0) (by decide)
        (by rw [hx28_a9, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
      obtain ⟨a11, r17, ha11_pc, hwa11, hfa11, hra11⟩ := step_sd_buf_ex (regions := regs1)
        (fetch_of_slice hslStage (k := 17) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using ha10_pc)) (by simpa only [Nat.add_assoc, base] using ha10_pc)
        (w14_ctrl_buf hw hkp hp 72 (by decide) (by decide) true) (i := 0) (by decide)
        (by rw [hra10 .x28, hx28_a9, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
      obtain ⟨a12, r18, ha12_pc, ha12_mem, hx6_a12, hra12⟩ := step_li12_ex (regions := regs1)
        (fetch_of_slice hslStage (k := 18) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using ha11_pc)) (by simpa only [Nat.add_assoc, base] using ha11_pc) (by decide)
      obtain ⟨a13, r19, ha13_pc, hwa13, hfa13, hra13⟩ := step_sd_buf_ex (regions := regs1)
        (fetch_of_slice hslStage (k := 19) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using ha12_pc)) (by simpa only [Nat.add_assoc, base] using ha12_pc)
        (w14_ctrl_buf hw hkp hp 88 (by decide) (by decide) true) (i := 0) (by decide)
        (by rw [hra12 .x28 (by decide), hra11 .x28, hra10 .x28, hx28_a9, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
      have hma13_other : ∀ addr, addr < 2 ^ 64 →
          addr ≠ heap1 + W6_BASE_OFF + 64 → addr ≠ heap1 + W6_BASE_OFF + 72 → addr ≠ heap1 + W6_BASE_OFF + 88 →
          rdW a13 addr = rdW sC addr := fun addr ha h64 h72 h88 => by
        rw [hfa13 addr ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h88),
            show rdW a12 addr = rdW a11 addr by unfold rdW MachineState.getMem; rw [ha12_mem],
            hfa11 addr ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h72),
            hfa10 addr ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h64)]
        unfold rdW MachineState.getMem; rw [hma9]
      -- Step `20`: `JAL x1, (if e.useDP then entryBase + w14OffTopDP else LBL_fn_solve_block)` + run solver!
      have hsolve : ∃ vA stA cyA valsA stA_s,
          Cps (w6Image cfg1) (some regs1) a13 vA stA cyA ∧
          vA.pc = pcAt (base + 21) ∧
          vA.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
          vA.getReg .x29 = BitVec.ofNat 64 heap1 ∧
          vA.getReg .x30 = BitVec.ofNat 64 k ∧
          Realizes vA heap1 valsA ∧
          Controller64.NativeView (project valsA) stA_s ∧
          TargetBounds.Boundary stA_s ∧
          CellLovasz64.Constants valsA ∧
          Hex.GramSchmidt.Int.gramDet stA_s.b k le_rfl = Hex.GramSchmidt.Int.gramDet stC.b k le_rfl ∧
          (∀ v, Hex.Matrix.memLattice stA_s.b v ↔ Hex.Matrix.memLattice stC.b v) ∧
          (∀ j : Fin (k + 1), (j.1 ≤ pos ∨ pos + L ≤ j.1) → D stA_s j = D stC j) ∧
          Real.log (((D stA_s ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stA_s ⟨pos, by omega⟩ : Int) : ℝ)) ≤
            ((lnGbCENat180 L + epsP : Nat) : ℝ) / (D24 : ℝ) +
            Real.log (((D stA_s ⟨pos + L, by omega⟩ : Int) : ℝ) / ((D stA_s ⟨pos, by omega⟩ : Int) : ℝ)) / (L : ℝ) ∧
          vA.getMem (w6CtrlAddr heap1 CTRL_SP) = 0#64 ∧
          W14DPPreserved heap1 0 a13 vA ∧
          stA ≤ (if e.useDP then w14C_TOP L else w6C_Inner e.beta) + 11 ∧
          cyA ≤ (if e.useDP then w14C_TOP L else w6C_Inner e.beta) + 11 := by
        have hfp_a13_real : Realizes a13 heap1 valsC := by
          intro cell hpl; have hhold := hrlC cell hpl
          have hfr : CellHeap64.Frame sC a13 heap1 cell := fun idx hidx => by
            have hlt : (cell.wordAddress heap1 idx).toNat < heap1 + W6_BASE_OFF := by
              have hsc := (hs.layout_facts hkp hp).2.2.2.2
              have hhi := dp_wordAddress_lt (heap := heap1) hpl hidx hsc
              unfold W6_BASE_OFF; omega
            have h1 := hma13_other _ (cell.wordAddress heap1 idx).isLt (by omega) (by omega) (by omega)
            unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
          exact ⟨CellHeap64.Frame.valid hfr hhold.1, (CellHeap64.Frame.value hfr hhold.1).trans hhold.2⟩
        have ha13_s2 : a13.getMem (slotAddress heap1 2) = BitVec.ofNat 64 k := by
          have hsn : (slotAddress heap1 2).toNat = heap1 + 16 := by
            unfold slotAddress; rw [bv64_toNat_eq (by have h1 := hw.w14_space_lt hkp hp; have h2 := w14TotalScratchBytes_val; have h3 : heap1 = w6Heap cfg1 p k a b := rfl; clear * - h1 h2 h3; omega)]
          have h1 := hma13_other _ (slotAddress heap1 2).isLt (by have hb : CellLayout64.scratchBytes = 297132359760 := (by decide); unfold W6_BASE_OFF; omega) (by have hb : CellLayout64.scratchBytes = 297132359760 := (by decide); unfold W6_BASE_OFF; omega) (by have hb : CellLayout64.scratchBytes = 297132359760 := (by decide); unfold W6_BASE_OFF; omega)
          unfold rdW at h1; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h1; exact h1.trans hsl2C
        have ha13_N : a13.getMem (w6CtrlAddr heap1 CTRL_N) = BitVec.ofNat 64 k := by
          rw [w6CtrlAddr_eq]; show rdW a13 (heap1 + W6_BASE_OFF + 48) = _; rw [hma13_other _ (hlt64_c 48 (by decide)) (by omega) (by omega) (by omega)]; exact hNC
        have ha13_SP : a13.getMem (w6CtrlAddr heap1 CTRL_SP) = 0#64 := by
          rw [w6CtrlAddr_eq]; show rdW a13 (heap1 + W6_BASE_OFF + 40) = _; rw [hma13_other _ (hlt64_c 40 (by decide)) (by omega) (by omega) (by omega)]; exact hSPC
        have ha13_pos : a13.getMem (w6CtrlAddr heap1 CTRL_CUR_POS) = BitVec.ofNat 64 pos := by
          rw [w6CtrlAddr_eq]; show rdW a13 (heap1 + W6_BASE_OFF + 64) = _
          rw [hfa13 _ (hlt64_c 64 (by decide)) (by omega), show rdW a12 _ = rdW a11 _ by unfold rdW MachineState.getMem; rw [ha12_mem],
              hfa11 _ (hlt64_c 64 (by decide)) (by omega)]
          have hv := hwa10; rw [Nat.mul_zero, Nat.add_zero, hra9 .x2 (by decide), hra8 .x2 (by decide), hra7 .x2 (by decide), hra6 .x2, hra5 .x2 (by decide), hx2_a4] at hv; exact hv
        have ha13_s : a13.getMem (w6CtrlAddr heap1 CTRL_CUR_S) = BitVec.ofNat 64 L := by
          rw [w6CtrlAddr_eq]; show rdW a13 (heap1 + W6_BASE_OFF + 72) = _
          rw [hfa13 _ (hlt64_c 72 (by decide)) (by omega), show rdW a12 _ = rdW a11 _ by unfold rdW MachineState.getMem; rw [ha12_mem]]
          have hv := hwa11; rw [Nat.mul_zero, Nat.add_zero, hra10 .x5, hx5_a9] at hv; exact hv
        have ha13_top : a13.getMem (w6CtrlAddr heap1 CTRL_CUR_IS_TOP) = 0#64 := by
          rw [w6CtrlAddr_eq]; show rdW a13 (heap1 + W6_BASE_OFF + 88) = _
          have hv := hwa13; rw [Nat.mul_zero, Nat.add_zero, hx6_a12] at hv; rw [hv]; decide
        have ha13_ce : W6CEValid a13 heap1 cfg1.beta := fun r hr1 hr2 => by
          have hok : W6_CE_OFF + r * 8 + 8 ≤ W6_EXTRA_BYTES := by have : W6_CE_OFF = 9480 := rfl; have := w6_extra_bytes_val; omega
          change rdW a13 _ = _
          rw [hma13_other _ (hlt64_c _ hok) (by have : W6_CE_OFF = 9480 := rfl; omega) (by have : W6_CE_OFF = 9480 := rfl; omega) (by have : W6_CE_OFF = 9480 := rfl; omega)]
          exact hceC r hr1 hr2
        have hx28_a13 : a13.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) :=
          (hra13 .x28).trans ((hra12 .x28 (by decide)).trans ((hra11 .x28).trans ((hra10 .x28).trans hx28_a9)))
        have hx29_a13 : a13.getReg .x29 = BitVec.ofNat 64 heap1 :=
          (hra13 .x29).trans ((hra12 .x29 (by decide)).trans ((hra11 .x29).trans ((hra10 .x29).trans ((ha9_keep .x29 (by simp)).trans h29C))))
        have hx30_a13 : a13.getReg .x30 = BitVec.ofNat 64 k :=
          (hra13 .x30).trans ((hra12 .x30 (by decide)).trans ((hra11 .x30).trans ((hra10 .x30).trans ((ha9_keep .x30 (by simp)).trans h30C))))
        cases hdp : e.useDP with
        | false =>
          have he_b125 : e.beta ≤ 125 := by rw [hdp] at he_bmax; exact he_bmax
          have hf20 := fetch_of_slice hslStage (k := 20) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using ha13_pc)
          simp only [w14StageCode, hdp, Bool.false_eq_true, ↓reduceIte] at hf20
          obtain ⟨a14, r20, ha14_pc, ha14_mem, hx1_a14, hra14⟩ := step_jal_ex (regions := regs1) hf20
            (by simpa only [Nat.add_assoc, base] using ha13_pc)
            (w14JalAbs_target (base + 20) LBL_fn_solve_block (by omega) (by unfold LBL_fn_solve_block; decide)) (by decide)
          have hChild0 : W6ChildSpec cfg1 maxDim S a b p k k 0 125 w6C_Inner :=
            w6_child_l2 hs hkp hp hb0 hb1 hb2_eq htIn hk1024 (by decide)
          obtain ⟨vA, stC', cyC', valsA, stA_s, cS, hvA_pc, hvA_28, hvA_29, hvA_30, hvA_real, hvA_view, hvA_bdry, hvA_const,
            _, _, hvA_det, hvA_lat, hvA_Dout, hvA_svp, hvA_sp, hvA_slots, hvA_ext, hstC', hcyC'⟩ :=
            hChild0.call pos L hL2 (by omega) hiL stC valsC a14 (pcAt (base + 21)) ha14_pc
              (by first | (rw [hx1_a14]; done) | (rw [hx1_a14]; congr 1; omega)) (w14_pc_even (base + 21) (by omega))
              ((hra14 .x28 (by decide)).trans hx28_a13) ((hra14 .x29 (by decide)).trans hx29_a13)
              (by unfold MachineState.getMem; rw [ha14_mem]; exact ha13_s2)
              (by unfold MachineState.getMem; rw [ha14_mem]; exact ha13_N)
              (by unfold MachineState.getMem; rw [ha14_mem]; exact ha13_SP)
              (by unfold MachineState.getMem; rw [ha14_mem]; exact ha13_pos)
              (by unfold MachineState.getMem; rw [ha14_mem]; exact ha13_s)
              (by unfold MachineState.getMem; rw [ha14_mem]; exact ha13_top)
              (realizes_of_memory hfp_a13_real ha14_mem) hvwC hbdC hcoC (isLLLReduced_prefixSizeReduced hlllC pos)
              (W6CEValid.mono (b := cfg1.beta) (by omega) (fun r hr1 hr2 => by unfold MachineState.getMem; rw [ha14_mem]; exact ha13_ce r hr1 hr2))
          have hcy_mono : w6C_Inner L ≤ w6C_Inner e.beta := w6C_Inner_mono hLb he_b125
          refine ⟨vA, _, _, valsA, stA_s, (guardedRuns_to_cps r20).trans cS, hvA_pc, hvA_28, hvA_29,
            hvA_30.trans ((hra14 .x30 (by decide)).trans hx30_a13), hvA_real, hvA_view, hvA_bdry, hvA_const,
            hvA_det, hvA_lat, hvA_Dout,
            by dsimp only [epsP]; rw [hdp]; exact w14_approxSVP_to_log hvA_bdry hL2 (by omega) hiL hvA_svp,
            hvA_sp, ⟨fun sl hsl => (hvA_slots sl hsl).trans (by unfold MachineState.getMem; rw [ha14_mem]),
                     fun off hoff hal hcat => (hvA_ext off hoff hal (by
                       rcases hcat with h1 | ⟨h2a, h2b⟩ | h3
                       · exact Or.inl h1
                       · exact Or.inr (Or.inl ⟨by have : W6_STACK_OFF = 512 := rfl; omega, h2b⟩)
                       · exact Or.inr (Or.inr h3))).trans (by unfold MachineState.getMem; rw [ha14_mem])⟩,
            by first | (simp only [Bool.false_eq_true, ↓reduceIte]; omega) | (simp only [↓reduceIte]; omega), by first | (simp only [Bool.false_eq_true, ↓reduceIte]; omega) | (simp only [↓reduceIte]; omega)⟩
        | true =>
          have he_b172 : e.beta ≤ 172 := by rw [hdp] at he_bmax; exact he_bmax
          have hf20 := fetch_of_slice hslStage (k := 20) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using ha13_pc)
          simp only [w14StageCode, hdp, ↓reduceIte] at hf20
          obtain ⟨a14, r20, ha14_pc, ha14_mem, hx1_a14, hra14⟩ := step_jal_ex (regions := regs1) hf20
            (by simpa only [Nat.add_assoc, base] using ha13_pc)
            (w14JalAbs_target (base + 20) (w14EntryBase cfg1 + w14OffTopDP) (by omega) (by have := hs.entry_lt_2p20; unfold w14OffTopDP; omega)) (by decide)
          have hceilC := w14_global_lll_bsq_upper_896 hk1 hkp hp1024 hinput hbdC hlllC hlatC hdetC
          have hfloorC : ∀ t < L, ((2 : ℝ) ^ (223 : Nat))⁻¹ ≤ caBSq stC pos t := fun t ht => by
            have h1 := w14_global_lll_bsq_lower_223 hbdC hk1024 (fun u hu => by
              have hlov := isLLLReduced_lovasz hbdC hlllC u hu
              have h := w14_lovasz_to_caBSq_ratio (pos := 0) (t := u) hbdC (by omega)
                (isLLLReduced_prefixSizeReduced hlllC _) (by simpa only [Nat.zero_add] using hlov)
              simpa only [Nat.sub_zero, Nat.add_sub_cancel] using h) (pos + t) (by omega)
            unfold caBSq at h1 ⊢; rw [dif_pos (by omega)] at h1; rw [dif_pos (by omega)]; simpa only [Nat.zero_add] using h1
          obtain ⟨vA, stC', cyC', valsA, stA_s, cS, hvA_pc, hvA_28, hvA_29, hvA_30, hvA_real, hvA_view, hvA_bdry, hvA_const,
            _, _, hvA_det, hvA_lat, hvA_Dout, hvA_log, hvA_sp, hvA_fp, hstC', hcyC'⟩ :=
            w14_solve_block_top_dp_spec hw hkp hp hb0 hb1 hb2_eq htIn hbeta52 hbeta_ge hbeta172 hk1024 hL2 (by omega) hiL
              hslTramp hslNest hslUnpkR hslPackR hslSvp hslHkz hslTop hslLib hslEucl stC valsC a14 (pcAt (base + 21))
              hceilC hfloorC ha14_pc (by first | (rw [hx1_a14]; done) | (rw [hx1_a14]; congr 1; omega)) (w14_pc_even (base + 21) (by omega))
              ((hra14 .x28 (by decide)).trans hx28_a13) ((hra14 .x29 (by decide)).trans hx29_a13)
              (by unfold MachineState.getMem; rw [ha14_mem]; exact ha13_s2)
              (by unfold MachineState.getMem; rw [ha14_mem]; exact ha13_N)
              (by unfold MachineState.getMem; rw [ha14_mem]; exact ha13_SP)
              (by unfold MachineState.getMem; rw [ha14_mem]; exact ha13_pos)
              (by unfold MachineState.getMem; rw [ha14_mem]; exact ha13_s)
              (by unfold MachineState.getMem; rw [ha14_mem]; exact ha13_top)
              (realizes_of_memory hfp_a13_real ha14_mem) hvwC hbdC hcoC (isLLLReduced_prefixSizeReduced hlllC pos)
              (fun r hr1 hr2 => by unfold MachineState.getMem; rw [ha14_mem]; exact ha13_ce r hr1 hr2)
              ((hra14 .x30 (by decide)).trans hx30_a13)
          refine ⟨vA, _, _, valsA, stA_s, (guardedRuns_to_cps r20).trans cS, hvA_pc, hvA_28, hvA_29,
            hvA_30.trans ((hra14 .x30 (by decide)).trans hx30_a13), hvA_real, hvA_view, hvA_bdry, hvA_const,
            hvA_det, hvA_lat, hvA_Dout,
            by dsimp only [epsP]; rw [hdp]; exact hvA_log,
            hvA_sp, ⟨fun sl hsl => (hvA_fp.1 sl hsl).trans (by unfold MachineState.getMem; rw [ha14_mem]),
                     fun off hoff hal hcat => (hvA_fp.2 off hoff hal hcat).trans (by unfold MachineState.getMem; rw [ha14_mem])⟩,
            by first | (simp only [Bool.false_eq_true, ↓reduceIte]; omega) | (simp only [↓reduceIte]; omega), by first | (simp only [Bool.false_eq_true, ↓reduceIte]; omega) | (simp only [↓reduceIte]; omega)⟩
      obtain ⟨vA, stA, cyA, valsA, stA_s, cA, hvA_pc, hvA_28, hvA_29, hvA_30, hvA_real, hvA_view, hvA_bdry, hvA_const,
        hvA_det, hvA_lat, hvA_Dout, hvA_log, hvA_sp, hfpA, hstA, hcyA⟩ := hsolve
      -- Step `21`: `JAL x1, LBL_fn_call_hexlll` + `w6_call_hexlll_at`!
      have hf21 := fetch_of_slice hslStage (k := 21) (by rw [w14StageCode_length]; decide) hvA_pc
      obtain ⟨vH0, r21, hvH0_pc, hvH0_mem, hx1_vH0, hrvH0⟩ := step_jal_ex (regions := regs1) hf21 hvA_pc
        (w14JalAbs_target (base + 21) LBL_fn_call_hexlll (by omega) (by unfold LBL_fn_call_hexlll; decide)) (by decide)
      have hvA_s2 : vA.getMem (slotAddress heap1 2) = BitVec.ofNat 64 k := by
        rw [hfpA.1 2 (by simp)]
        have hsn : (slotAddress heap1 2).toNat = heap1 + 16 := by
          unfold slotAddress; rw [bv64_toNat_eq (by have h1 := hw.w14_space_lt hkp hp; have h2 := w14TotalScratchBytes_val; have h3 : heap1 = w6Heap cfg1 p k a b := rfl; clear * - h1 h2 h3; omega)]
        have h1 := hma13_other _ (slotAddress heap1 2).isLt (by have hb : CellLayout64.scratchBytes = 297132359760 := (by decide); unfold W6_BASE_OFF; omega) (by have hb : CellLayout64.scratchBytes = 297132359760 := (by decide); unfold W6_BASE_OFF; omega) (by have hb : CellLayout64.scratchBytes = 297132359760 := (by decide); unfold W6_BASE_OFF; omega)
        unfold rdW at h1; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h1; exact h1.trans hsl2C
      have hvA_N : vA.getMem (w6CtrlAddr heap1 CTRL_N) = BitVec.ofNat 64 k := by
        rw [w6CtrlAddr_eq, hfpA.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))]
        show rdW a13 (heap1 + W6_BASE_OFF + 48) = _; rw [hma13_other _ (hlt64_c 48 (by decide)) (by omega) (by omega) (by omega)]; exact hNC
      have hvA_T : vA.getMem (w6CtrlAddr heap1 CTRL_OUTER_T) = sC.getMem (w6CtrlAddr heap1 CTRL_OUTER_T) := by
        rw [w6CtrlAddr_eq, hfpA.2 (CTRL_OUTER_T * 8) (by decide) (by decide) (Or.inl (by simp))]
        show rdW a13 (heap1 + W6_BASE_OFF + 24) = _; rw [hma13_other _ (hlt64_c 24 (by decide)) (by omega) (by omega) (by omega)]; rfl
      have hvA_I : vA.getMem (w6CtrlAddr heap1 CTRL_OUTER_I) = BitVec.ofNat 64 pos := by
        rw [w6CtrlAddr_eq, hfpA.2 (CTRL_OUTER_I * 8) (by decide) (by decide) (Or.inl (by simp))]
        show rdW a13 (heap1 + W6_BASE_OFF + 32) = _; rw [hma13_other _ (hlt64_c 32 (by decide)) (by omega) (by omega) (by omega)]; exact hIC
      have hvA_ce : W6CEValid vA heap1 cfg1.beta := fun r hr1 hr2 => by
        have hok : W6_CE_OFF + r * 8 + 8 ≤ W6_EXTRA_BYTES := by have : W6_CE_OFF = 9480 := rfl; have := w6_extra_bytes_val; omega
        rw [show w6CEAddr heap1 r = w6Addr heap1 (W6_CE_OFF + r * 8) from rfl]
        rw [hfpA.2 (W6_CE_OFF + r * 8) hok (by have : W6_CE_OFF = 9480 := rfl; omega)
          (Or.inr (Or.inr ⟨le_add_right le_rfl, by have : W6_CE_OFF = 9480 := rfl; have : W6_B_OFF = 10928 := rfl; omega⟩))]
        change rdW a13 _ = _
        rw [hma13_other _ (hlt64_c _ hok) (by have : W6_CE_OFF = 9480 := rfl; omega) (by have : W6_CE_OFF = 9480 := rfl; omega) (by have : W6_CE_OFF = 9480 := rfl; omega)]
        exact hceC r hr1 hr2
      obtain ⟨vB, stH, cyH, valsB, stB, cH, hvB_pc, hvB_28, hvB_29, hvB_30, hvB_real, hvB_view, hvB_bdry, hvB_lll,
        hvB_const, hvB_mono, hvB_det, hvB_lat, hvB_slots, hvB_ext, hstH, hcyH⟩ :=
        w6_call_hexlll_at hs hkp hp k valsA stA_s vH0 (pcAt (base + 22)) hvH0_pc
          (by first | (rw [hx1_vH0]; done) | (rw [hx1_vH0]; congr 1; omega)) (w14_pc_even (base + 22) (by omega))
          ((hrvH0 .x28 (by decide)).trans hvA_28) ((hrvH0 .x29 (by decide)).trans hvA_29) hk1 hk1024
          (by unfold MachineState.getMem; rw [hvH0_mem]; exact hvA_s2)
          (by unfold MachineState.getMem; rw [hvH0_mem]; exact hvA_N)
          (realizes_of_memory hvA_real hvH0_mem) hvA_view hvA_bdry hvA_const
      -- Steps `22..25`: `CTRL_OUTER_I := pos + 1`, jump back to `base + 5`!
      have hvB_I : vB.getMem (w6CtrlAddr heap1 CTRL_OUTER_I) = BitVec.ofNat 64 pos := by
        rw [w6CtrlAddr_eq, hvB_ext (CTRL_OUTER_I * 8) (by decide) (by decide) (by intro c hc; simp at hc; rcases hc with rfl|rfl|rfl <;> decide)]
        unfold MachineState.getMem; rw [hvH0_mem]; exact hvA_I
      obtain ⟨w1, r22, hw1_pc, hw1_mem, hx2_w1, hrw1⟩ := step_ld_buf_ex (regions := regs1)
        (fetch_of_slice hslStage (k := 22) (by rw [w14StageCode_length]; decide) hvB_pc) hvB_pc
        (w14_ctrl_buf hw hkp hp 32 (by decide) (by decide) false) (i := 0) (by decide)
        (by rw [hvB_28, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
      obtain ⟨w2, r23, hw2_pc, hw2_mem, hx2_w2, hrw2⟩ := step_addi_ex (regions := regs1)
        (fetch_of_slice hslStage (k := 23) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using hw1_pc)) (by simpa only [Nat.add_assoc, base] using hw1_pc) (by decide)
      obtain ⟨w3, r24, hw3_pc, hww3, hfw3, hrw3⟩ := step_sd_buf_ex (regions := regs1)
        (fetch_of_slice hslStage (k := 24) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using hw2_pc)) (by simpa only [Nat.add_assoc, base] using hw2_pc)
        (w14_ctrl_buf hw hkp hp 32 (by decide) (by decide) true) (i := 0) (by decide)
        (by rw [hrw2 .x28 (by decide), hrw1 .x28 (by decide), hvB_28, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
      obtain ⟨sNext, r25, hsN_pc, hsN_mem, hrsN⟩ := step_j_ex (regions := regs1)
        (fetch_of_slice hslStage (k := 25) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using hw3_pc)) (by simpa only [Nat.add_assoc, base] using hw3_pc)
        (w14_pcAt_jal base (by omega) (by decide) (by decide))
      have hmsN_other : ∀ addr, addr < 2 ^ 64 → addr ≠ heap1 + W6_BASE_OFF + 32 → rdW sNext addr = rdW vB addr := fun addr ha h32 => by
        rw [show rdW sNext addr = rdW w3 addr by unfold rdW MachineState.getMem; rw [hsN_mem],
            hfw3 addr ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h32)]
        unfold rdW MachineState.getMem; rw [hw2_mem, hw1_mem]
      -- Update Gauss–Seidel potential witness `g''`!
      have hD0_B : D stB ⟨0, by omega⟩ = D stA_s ⟨0, by omega⟩ := by
        rw [gramDet_zero_eq_one hvB_bdry, gramDet_zero_eq_one hvA_bdry]
      have hDk_B : D stB ⟨k, by omega⟩ = D stA_s ⟨k, by omega⟩ := by
        have h1 : D stB ⟨k, by omega⟩ = (Hex.GramSchmidt.Int.gramDet stB.b k le_rfl : Int) := by
          simpa only [D, Int.ofNat_eq_natCast] using congrArg Int.ofNat (hvB_bdry.valid.d_eq k (Nat.lt_succ_self k))
        have h2 : D stA_s ⟨k, by omega⟩ = (Hex.GramSchmidt.Int.gramDet stA_s.b k le_rfl : Int) := by
          simpa only [D, Int.ofNat_eq_natCast] using congrArg Int.ofNat (hvA_bdry.valid.d_eq k (Nat.lt_succ_self k))
        rw [h1, h2, hvB_det]
      have hB_le_A : ∀ r ≤ k, blockPot stB 0 k (by omega) r ≤ blockPot stA_s 0 k (by omega) r := fun r hr =>
        blockPot_mono_D hvA_bdry hvB_bdry (by omega) hr hD0_B
          (by simpa only [Nat.zero_add] using hDk_B) (by simpa only [Nat.zero_add] using hvB_mono ⟨r, by omega⟩)
      have hA_eq_C : ∀ r ≤ k, (r ≤ pos ∨ pos + L ≤ r) → blockPot stA_s 0 k (by omega) r = blockPot stC 0 k (by omega) r := fun r hr hside => by
        unfold blockPot; rw [dif_pos hr, dif_pos hr]; simp only [Nat.zero_add]
        rw [hvA_Dout ⟨0, by omega⟩ (Or.inl (Nat.zero_le _)), hvA_Dout ⟨k, by omega⟩ (Or.inr hiL), hvA_Dout ⟨r, by omega⟩ hside]
      have hstepA := w14_top_log_to_blockPot_step hvA_bdry hk2 hL2 hiL hvA_log
      let g'' : Nat → ℝ := fun r => if r = pos + 1 then blockPot stB 0 k (by omega) (pos + 1) else g' r
      have hg''_0 : g'' 0 = 0 := by dsimp only [g'']; rw [if_neg (by omega)]; exact hg0
      have hg''_k : g'' k = 0 := by dsimp only [g'']; rw [if_neg (by omega)]; exact hgk
      have hpref_next : ∀ r ≤ pos + 1, blockPot stB 0 k (by omega) r ≤ g'' r := fun r hr => by
        by_cases heq : r = pos + 1
        · subst heq; dsimp only [g'']; rw [if_pos rfl]
        · dsimp only [g'']; rw [if_neg heq]
          exact (hB_le_A r (by omega)).trans ((hA_eq_C r (by omega) (Or.inl (by omega))) ▸ hpref r (by omega))
      have htail_next : ∀ r, min (pos + 1 + e.beta) k ≤ r → r ≤ k → blockPot stB 0 k (by omega) r ≤ gStart r := fun r hr1 hr2 => by
        have hgeL : pos + L ≤ r := by dsimp only [L]; omega
        exact (hB_le_A r hr2).trans ((hA_eq_C r hr2 (Or.inr hgeL)) ▸ htail r (by dsimp only [L] at hgeL; omega) hr2)
      have hsteps_next : 2 ≤ k → ∀ j < pos + 1,
          let L' := min e.beta (k - j)
          g'' (j + 1) ≤ ((L' - 1 : Nat) : ℝ) / (L' : ℝ) * g'' j + (1 : ℝ) / (L' : ℝ) * gStart (j + L') +
            ((lnGbCENat180 L' + epsP : Nat) : ℝ) / (D24 : ℝ) := fun _ j hj => by
        by_cases hji : j = pos
        · subst j
          dsimp only [g'']; rw [if_pos rfl, if_neg (by omega)]
          have hgi : blockPot stA_s 0 k (by omega) pos ≤ g' pos := by
            rw [hA_eq_C pos (by omega) (Or.inl le_rfl)]; exact hpref pos le_rfl
          have hgt : blockPot stA_s 0 k (by omega) (pos + L) ≤ gStart (pos + L) := by
            rw [hA_eq_C (pos + L) hiL (Or.inr le_rfl)]
            exact htail (pos + L) (by dsimp only [L]; omega) hiL
          have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
          have hm1 : ((L - 1 : Nat) : ℝ) / (L : ℝ) * blockPot stA_s 0 k (by omega) pos ≤
              ((L - 1 : Nat) : ℝ) / (L : ℝ) * g' pos :=
            mul_le_mul_of_nonneg_left hgi (div_nonneg (Nat.cast_nonneg _) hL_pos.le)
          have hm2 : (1 : ℝ) / (L : ℝ) * blockPot stA_s 0 k (by omega) (pos + L) ≤
              (1 : ℝ) / (L : ℝ) * gStart (pos + L) :=
            mul_le_mul_of_nonneg_left hgt (div_nonneg zero_le_one hL_pos.le)
          have hB1 := hB_le_A (pos + 1) (by omega)
          linarith only [hB1, hstepA, hm1, hm2]
        · dsimp only [g'']; rw [if_neg (by omega), if_neg (by omega)]; exact hsteps hk2 j (by omega)
      have hsN_real : Realizes sNext heap1 valsB := by
        intro cell hpl; have hhold := hvB_real cell hpl
        have hfr : CellHeap64.Frame vB sNext heap1 cell := fun idx hidx => by
          have hsc := (hs.layout_facts hkp hp).2.2.2.2
          have hhi := dp_wordAddress_lt (heap := heap1) hpl hidx hsc
          have h1 := hmsN_other _ (cell.wordAddress heap1 idx).isLt (by have hb : CellLayout64.scratchBytes = 297132359760 := (by decide); unfold W6_BASE_OFF; omega)
          unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
        exact ⟨CellHeap64.Frame.valid hfr hhold.1, (CellHeap64.Frame.value hfr hhold.1).trans hhold.2⟩
      have hsN_s2 : sNext.getMem (slotAddress heap1 2) = BitVec.ofNat 64 k := by
        have hsn : (slotAddress heap1 2).toNat = heap1 + 16 := by
          unfold slotAddress; rw [bv64_toNat_eq (by have h1 := hw.w14_space_lt hkp hp; have h2 := w14TotalScratchBytes_val; have h3 : heap1 = w6Heap cfg1 p k a b := rfl; clear * - h1 h2 h3; omega)]
        have h1 := hmsN_other _ (slotAddress heap1 2).isLt (by have hb : CellLayout64.scratchBytes = 297132359760 := (by decide); unfold W6_BASE_OFF; omega)
        unfold rdW at h1; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h1
        exact h1.trans ((hvB_slots 2 (by simp)).trans (by unfold MachineState.getMem; rw [hvH0_mem]; exact hvA_s2))
      have hsN_N : sNext.getMem (w6CtrlAddr heap1 CTRL_N) = BitVec.ofNat 64 k := by
        rw [w6CtrlAddr_eq]; show rdW sNext (heap1 + W6_BASE_OFF + 48) = _; rw [hmsN_other _ (hlt64_c 48 (by decide)) (by omega)]
        rw [show rdW vB (heap1 + W6_BASE_OFF + 48) = vB.getMem (w6Addr heap1 (CTRL_N * 8)) from rfl, hvB_ext (CTRL_N * 8) (by decide) (by decide) (by intro c hc; simp at hc; rcases hc with rfl|rfl|rfl <;> decide)]
        unfold MachineState.getMem; rw [hvH0_mem]; exact hvA_N
      have hsN_SP : sNext.getMem (w6CtrlAddr heap1 CTRL_SP) = 0#64 := by
        rw [w6CtrlAddr_eq]; show rdW sNext (heap1 + W6_BASE_OFF + 40) = _; rw [hmsN_other _ (hlt64_c 40 (by decide)) (by omega)]
        rw [show rdW vB (heap1 + W6_BASE_OFF + 40) = vB.getMem (w6Addr heap1 (CTRL_SP * 8)) from rfl, hvB_ext (CTRL_SP * 8) (by decide) (by decide) (by intro c hc; simp at hc; rcases hc with rfl|rfl|rfl <;> decide)]
        unfold MachineState.getMem; rw [hvH0_mem]; exact hvA_sp
      have hsN_I : sNext.getMem (w6CtrlAddr heap1 CTRL_OUTER_I) = BitVec.ofNat 64 (pos + 1) := by
        rw [w6CtrlAddr_eq]; show rdW sNext (heap1 + W6_BASE_OFF + 32) = _
        rw [show rdW sNext _ = rdW w3 _ by unfold rdW MachineState.getMem; rw [hsN_mem]]
        have hv := hww3; rw [Nat.mul_zero, Nat.add_zero, hx2_w2, hx2_w1, Nat.mul_zero, Nat.add_zero] at hv
        rw [hv]; unfold rdW; rw [show BitVec.ofNat 64 (heap1 + W6_BASE_OFF + 32) = w6CtrlAddr heap1 CTRL_OUTER_I from rfl, hvB_I, show signExtend12 1 = BitVec.ofNat 64 1 from by decide, bv64_add]
      have hsN_ce : W6CEValid sNext heap1 cfg1.beta := fun r hr1 hr2 => by
        have hok : W6_CE_OFF + r * 8 + 8 ≤ W6_EXTRA_BYTES := by have : W6_CE_OFF = 9480 := rfl; have := w6_extra_bytes_val; omega
        change rdW sNext _ = _; rw [hmsN_other _ (hlt64_c _ hok) (by have : W6_CE_OFF = 9480 := rfl; omega)]
        rw [show rdW vB (heap1 + W6_BASE_OFF + (W6_CE_OFF + r * 8)) = vB.getMem (w6Addr heap1 (W6_CE_OFF + r * 8)) from rfl]
        rw [hvB_ext (W6_CE_OFF + r * 8) hok (by have : W6_CE_OFF = 9480 := rfl; omega)
          (by intro c hc; simp at hc; have : W6_CE_OFF = 9480 := rfl; rcases hc with rfl|rfl|rfl <;> first | omega | (unfold CTRL_MODE; omega) | (unfold CTRL_RET_PC; omega) | (unfold CTRL_PHASE; omega))]
        unfold MachineState.getMem; rw [hvH0_mem]; exact hvA_ce r hr1 hr2
      obtain ⟨t, stR, cyR, valsOut, stOut, cRest, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_lll,
        ht_const, ht_det, ht_lat, ht_pot, ht_sp, ht_T, ht_N, ht_ce, ht_slots, hstR, hcyR⟩ :=
        ih (pos + 1) (by omega) stB valsB sNext g'' hsN_pc
          ((hrsN .x28).trans ((hrw3 .x28).trans ((hrw2 .x28 (by decide)).trans ((hrw1 .x28 (by decide)).trans hvB_28))))
          ((hrsN .x29).trans ((hrw3 .x29).trans ((hrw2 .x29 (by decide)).trans ((hrw1 .x29 (by decide)).trans hvB_29))))
          ((hrsN .x30).trans ((hrw3 .x30).trans ((hrw2 .x30 (by decide)).trans ((hrw1 .x30 (by decide)).trans hvB_30))))
          hsN_s2 hsN_N hsN_SP hsN_I hsN_real hvB_view hvB_bdry hvB_lll hvB_const
          (hvB_det.trans (hvA_det.trans hdetC)) (fun v => (hvB_lat v).trans ((hvA_lat v).trans (hlatC v)))
          hsN_ce hg''_0 hg''_k hpref_next htail_next hsteps_next
      have rPre := ((((((GuardedRunsLe.of_exact (((r5.thenDo r6).thenDo r7).thenDo r8)).thenDo rMin1).thenDo
        (GuardedRunsLe.of_exact ((r11.thenDo r12).thenDo r13))).thenDo rMin2).thenDo
        (GuardedRunsLe.of_exact (((r16.thenDo r17).thenDo r18).thenDo r19))))
      obtain ⟨stPre, cyPre, cPre, hstPre, hcyPre⟩ := guardedRunsLe_to_cps rPre
      have cStep := ((((cPre).trans cA).trans ((guardedRuns_to_cps r21).trans cH)).trans
        (guardedRuns_to_cps (((r22.thenDo r23).thenDo r24).thenDo r25))).trans cRest
      have hhex := w14_hexExact_le
      refine ⟨t, _, _, valsOut, stOut, cStep, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_lll,
        ht_const, ht_det, ht_lat, ht_pot, ht_sp, ?_, ht_N, ht_ce, ?_, ?_, ?_⟩
      · rw [ht_T, w6CtrlAddr_eq]; show rdW sNext (heap1 + W6_BASE_OFF + 24) = _; rw [hmsN_other _ (hlt64_c 24 (by decide)) (by omega)]
        rw [show rdW vB (heap1 + W6_BASE_OFF + 24) = vB.getMem (w6Addr heap1 (CTRL_OUTER_T * 8)) from rfl, hvB_ext (CTRL_OUTER_T * 8) (by decide) (by decide) (by intro c hc; simp at hc; rcases hc with rfl|rfl|rfl <;> decide)]
        unfold MachineState.getMem; rw [hvH0_mem]; exact hvA_T
      · intro sl hsl
        have hsl64 : sl < 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; omega
        have hsn : (slotAddress heap1 sl).toNat = heap1 + 8 * sl := by
          unfold slotAddress; rw [bv64_toNat_eq (by have h1 := hw.w14_space_lt hkp hp; have h2 := w14TotalScratchBytes_val; have h3 : heap1 = w6Heap cfg1 p k a b := rfl; clear * - h1 h2 h3 hsl64; omega)]
        rw [ht_slots sl hsl]
        have h1 := hmsN_other _ (slotAddress heap1 sl).isLt (by have hb : CellLayout64.scratchBytes = 297132359760 := (by decide); unfold W6_BASE_OFF; omega)
        unfold rdW at h1; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h1
        rw [h1, hvB_slots sl hsl]; have hf := hfpA.1 sl hsl; unfold MachineState.getMem at hf ⊢; rw [hvH0_mem, hf]
        have h2 := hma13_other _ (slotAddress heap1 sl).isLt (by have hb : CellLayout64.scratchBytes = 297132359760 := (by decide); unfold W6_BASE_OFF; omega) (by have hb : CellLayout64.scratchBytes = 297132359760 := (by decide); unfold W6_BASE_OFF; omega) (by have hb : CellLayout64.scratchBytes = 297132359760 := (by decide); unfold W6_BASE_OFF; omega)
        unfold rdW at h2; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h2; exact h2
      · dsimp only [w14StageRemCycles, w14StagePosCycles]; dsimp only [L] at hstA; omega
      · dsimp only [w14StageRemCycles, w14StagePosCycles]; dsimp only [L] at hcyA; omega
  let g0 : Nat → ℝ := fun _ => 0
  have hpref0 : ∀ r ≤ 0, blockPot st0 0 k (by omega) r ≤ g0 r := fun r hr => by
    have hr0 : r = 0 := by omega
    subst hr0; dsimp only [g0]; rw [blockPot_zero hbdry (by omega)]
  have htail0 : ∀ r, min (0 + e.beta) k ≤ r → r ≤ k → blockPot st0 0 k (by omega) r ≤ gStart r := fun r _ hr2 => by
    dsimp only [gStart]; rw [dif_pos hr2]
  rw [← w14StageRemCycles_eq_oneTour]
  exact hloop lim 0 (Nat.zero_add lim) st0 vals0 s0 g0 hpc hx28 hx29 hx30 hslot2 hctrlN hctrlSP hctrlI
    hreal hview hbdry hlll hconst hdet0 hlat0 hce rfl rfl hpref0 htail0 (fun _ _ hj => absurd hj (Nat.not_lt_zero _))

/-- Apply `gsConeStep` `tours` times. -/
def gsConeIter (k p β epsP : Nat) : Nat → List Nat → List Nat
  | 0, S => S
  | t + 1, S => gsConeIter k p β epsP t (gsConeStep k p β epsP S)

/-- The prefix sweep with full range equals the full tour, provided the trailing list is `[0]` at `k`. -/
private theorem w14E_prefix_aux (s b epsP : Nat) (S : List Nat) (hS : S.drop s = [0]) (rem : Nat) :
    ∀ i prev (acc tail : List Nat), i + rem + 1 = s → acc.length = i + 1 →
      (i + b < s → tail = S.drop (i + b)) →
      gsPrimalPrefixEpsAux s b epsP S rem i prev acc = gsPrimalTourEpsAux s b epsP rem i prev tail acc := by
  induction rem with
  | zero =>
    intro i prev acc tail hi hl ht
    unfold gsPrimalPrefixEpsAux gsPrimalTourEpsAux
    have : acc.length = s := by omega
    rw [this, hS, List.reverse_cons]
  | succ rem ih =>
    intro i prev acc tail hi hl ht
    unfold gsPrimalPrefixEpsAux gsPrimalTourEpsAux
    dsimp only
    by_cases hlt : i + b < s
    · have hb : Nat.blt (i + b) s = true := by simpa using hlt
      have htl := ht hlt
      have hhd : tail.headD 0 = S.getD (i + b) 0 := by
        rw [htl, List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]
      rw [hb]
      simp only [if_pos hlt, hhd]
      refine ih (i + 1) _ _ _ (by omega) (by simp [hl]) (fun h => ?_)
      rw [htl, List.drop_drop]; congr 1; omega
    · have hb : Nat.blt (i + b) s = false := Bool.eq_false_iff.mpr (fun h => hlt (by simpa using h))
      rw [hb]
      simp only [if_neg hlt]
      refine ih (i + 1) _ _ _ (by omega) (by simp [hl]) (fun h => absurd h (by omega))

private theorem w14E_prefix_len (s b epsP : Nat) (S : List Nat) (rem : Nat) :
    ∀ i prev (acc : List Nat), ∃ acc' : List Nat, acc'.length = acc.length + rem ∧
      gsPrimalPrefixEpsAux s b epsP S rem i prev acc = acc'.reverse ++ S.drop acc'.length := by
  induction rem with
  | zero => intro i prev acc; exact ⟨acc, by simp, by unfold gsPrimalPrefixEpsAux; rfl⟩
  | succ rem ih =>
    intro i prev acc
    unfold gsPrimalPrefixEpsAux
    obtain ⟨acc', h1, h2⟩ := ih (i + 1) _ (_ :: acc)
    exact ⟨acc', by simp at h1; omega, h2⟩

private theorem w14E_cone_good {k β epsP : Nat} (hk : 1 ≤ k) (hk1024 : k ≤ 1024) {S : List Nat}
    (hS : S.drop k = [0]) : (gsConeStep k 1023 β epsP S).drop k = [0] := by
  unfold gsConeStep gsPrimalPrefixEps
  obtain ⟨acc', h1, h2⟩ := w14E_prefix_len k β epsP S (min 1023 (k - 1)) 0 0 [0]
  have hl : acc'.length = k := by simp at h1; omega
  rw [h2, List.drop_left' (by rw [List.length_reverse]; exact hl), hl]
  exact hS

private theorem gsConeStep_full_eq_primalTour {k β epsP : Nat} (hk : 2 ≤ k) (hk1024 : k ≤ 1024) {S : List Nat}
    (hS : S.drop k = [0]) :
    gsConeStep k 1023 β epsP S = gsPrimalTourEps k β epsP S := by
  unfold gsConeStep gsPrimalTourEps gsPrimalPrefixEps
  rw [show min 1023 (k - 1) = k - 1 by omega]
  exact w14E_prefix_aux k β epsP S hS (k - 1) 0 0 [0] _ (by omega) rfl (by simp)

private theorem gsConeIter_full_eq_applyStage {k β tours epsP : Nat} (hk : 2 ≤ k) (hk1024 : k ≤ 1024) {S : List Nat}
    (hS : S.drop k = [0]) :
    gsConeIter k 1023 β epsP tours S = applyStage k S (.primal β tours epsP) := by
  induction tours generalizing S with
  | zero => rfl
  | succ t ih =>
    have hstep := gsConeStep_full_eq_primalTour (β := β) (epsP := epsP) hk hk1024 hS
    have hg := w14E_cone_good (β := β) (epsP := epsP) (by omega) hk1024 hS
    show gsConeIter k 1023 β epsP t (gsConeStep k 1023 β epsP S) = runPrimalTours k β epsP t (gsPrimalTourEps k β epsP S)
    rw [← hstep]
    exact ih hg

private theorem w14E_iter_good {k β epsP : Nat} (hk : 1 ≤ k) (hk1024 : k ≤ 1024) (t : Nat) :
    ∀ {S : List Nat}, S.drop k = [0] → (gsConeIter k 1023 β epsP t S).drop k = [0] := by
  induction t with
  | zero => intro S hS; exact hS
  | succ t ih => intro S hS; exact ih (w14E_cone_good hk hk1024 hS)

private theorem w14E_stage_good {k : Nat} (hk : 2 ≤ k) (hk1024 : k ≤ 1024) (β epsP t : Nat) {S : List Nat}
    (hS : S.drop k = [0]) : (applyStage k S (.primal β t epsP)).drop k = [0] := by
  rw [← gsConeIter_full_eq_applyStage hk hk1024 hS]; exact w14E_iter_good (by omega) hk1024 t hS

private theorem w14E_init_good {k : Nat} : (gsInitList180 k).drop k = [0] := by
  unfold gsInitList180
  rw [List.drop_eq_getElem_cons (by simp)]
  simp [Nat.sub_self]

private theorem gsConeStep_closing_getD_1 {k : Nat} (hk : 2 ≤ k) (S : List Nat) (hSk : S.getD k 0 = 0) :
    (gsConeStep k 1 W14_D_FIN W14_EPS_172 S).getD 1 0 = gsClosingVal k W14_D_FIN W14_EPS_172 S := by
  unfold gsConeStep gsClosingVal
  have hm : min 1 (k - 1) = 1 := by omega
  rw [hm]
  obtain ⟨h0, _, hrec⟩ := gsPrimalPrefixEps_spec (s := k) (b_prev := W14_D_FIN) (m := 1) (epsP := W14_EPS_172) (by omega) S
  have h1 := hrec 0 (by decide)
  dsimp only at h1
  rw [h0] at h1
  simp only [Nat.mul_zero, Nat.zero_add, Nat.sub_zero] at h1
  rw [h1, fastMin_eq]
  dsimp only
  rw [lnGbHiLit180_eq_all]
  by_cases hlt : W14_D_FIN < k
  · rw [if_pos hlt, show min W14_D_FIN k = W14_D_FIN by omega]
  · rw [if_neg hlt, show min W14_D_FIN k = k by omega, hSk]

/-- **Uniform Wave-14 Outer Stage Certification (`w14StageCode`, `32` instrs, `base + 0 → base + 32`):**
Executes `e.tours` sweeps of `pos = 0 .. min e.maxPos (k - 1) - 1`, advancing `S_in` by `gsConeIter`! -/
theorem w14_stage_at {maxDim S a b p k stageOff : Nat} {cfg1 : W6Config}
    (e : W14SchedEntry) (basis : Basis k)
    (hw : W14SpaceOk maxDim cfg1 S a b) (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hinput : RiscvDimensionInput p basis)
    (hb0 : cfg1.b0 = 52) (hb1 : cfg1.b1 = 96) (hb2_eq : cfg1.b2 = 125) (htIn : cfg1.tInner = 25)
    (hbeta52 : 52 ≤ cfg1.beta) (hbeta_ge : 172 ≤ cfg1.beta) (hbeta172 : cfg1.beta ≤ 172)
    (he_b2 : 2 ≤ e.beta) (he_bmax : e.beta ≤ if e.useDP then 172 else 125)
    (he_tours : e.tours ≤ 200) (he_maxPos : e.maxPos ≤ 1024)
    (hstage_lt : w14EntryBase cfg1 + stageOff + 64 < 2 ^ 18)
    (hslStage : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + stageOff) (w14StageCode (w14EntryBase cfg1) stageOff e))
    (hslTramp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTramp) w14TrampCode)
    (hslNest : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffEntryLoop) (w14NestedHandlerCode (w14EntryBase cfg1)))
    (hslUnpkR : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffUnpackRows) w14UnpackBlockRowsCode)
    (hslPackR : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffPackRows) w14PackBlockRowsCode)
    (hslSvp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualSvp) (w14DualSvpModeBCode (w14EntryBase cfg1)))
    (hslHkz : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualHkz) (w14DualHkzCode (w14EntryBase cfg1)))
    (hslTop : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTopDP) (w14SolveBlockTopDPCode (w14EntryBase cfg1) 125 25))
    (hslLib : W14LibSlices (w6Image cfg1) (w14EntryBase cfg1 + w14OffLib))
    (hslEucl : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffEuclid) Compressor.Adapters.dualEuclidCode)
    (st0 : Core.State k k) (vals0 : Heap) (s0 : State)
    (hpc : s0.pc = pcAt (w14EntryBase cfg1 + stageOff))
    (hx28 : s0.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx29 : s0.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hx30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hslot2 : s0.getMem (slotAddress (w6Heap cfg1 p k a b) 2) = BitVec.ofNat 64 k)
    (hctrlN : s0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_N) = BitVec.ofNat 64 k)
    (hctrlSP : s0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_SP) = 0#64)
    (hreal : Realizes s0 (w6Heap cfg1 p k a b) vals0)
    (hview : Controller64.NativeView (project vals0) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hlll : Hex.isLLLReduced st0.b (99 / 100) (1 / 2))
    (hconst : CellLovasz64.Constants vals0)
    (hdet0 : Hex.GramSchmidt.Int.gramDet st0.b k le_rfl = Hex.GramSchmidt.Int.gramDet (LLLInputBasis.fromBasis basis) k le_rfl)
    (hlat0 : ∀ v, Hex.Matrix.memLattice st0.b v ↔ Hex.Matrix.memLattice (LLLInputBasis.fromBasis basis) v)
    (hce : W6CEValid s0 (w6Heap cfg1 p k a b) cfg1.beta)
    (pPrev : Nat) (hcausal : k ≤ pPrev ∨ e.maxPos + e.beta ≤ pPrev + 1)
    (hmulti : e.tours ≤ 1 ∨ k - 1 ≤ e.maxPos)
    (S_in : List Nat)
    (hpot_in : 2 ≤ k → ∀ r ≤ min k pPrev, blockPot st0 0 k (by omega) r ≤ (S_in.getD r 0 : ℝ) / (D24 : ℝ)) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    let epsP := if e.useDP then W14_EPS_172 else W14_EPS_PRE
    let pOut := if e.tours = 0 then pPrev else coneValidTop k e.maxPos
    ∃ t stp cy valsOut stOut,
      Cps (w6Image cfg1) (some regs1) s0 t stp cy ∧
      t.pc = pcAt (w14EntryBase cfg1 + stageOff + 32) ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      t.getReg .x30 = BitVec.ofNat 64 k ∧
      Realizes t heap1 valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      Hex.isLLLReduced stOut.b (99 / 100) (1 / 2) ∧
      CellLovasz64.Constants valsOut ∧
      Hex.GramSchmidt.Int.gramDet stOut.b k le_rfl = Hex.GramSchmidt.Int.gramDet (LLLInputBasis.fromBasis basis) k le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice (LLLInputBasis.fromBasis basis) v) ∧
      (2 ≤ k → ∀ r ≤ min k pOut,
        blockPot stOut 0 k (by omega) r ≤ ((gsConeIter k e.maxPos e.beta epsP e.tours S_in).getD r 0 : ℝ) / (D24 : ℝ)) ∧
      t.getMem (w6CtrlAddr heap1 CTRL_SP) = 0#64 ∧
      t.getMem (w6CtrlAddr heap1 CTRL_N) = BitVec.ofNat 64 k ∧
      W6CEValid t heap1 cfg1.beta ∧
      (∀ sl ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress heap1 sl) = s0.getMem (slotAddress heap1 sl)) ∧
      stp ≤ w14StageCycles k e ∧
      cy ≤ w14StageCycles k e := by
  intro heap1 regs1 epsP pOut
  let base := w14EntryBase cfg1 + stageOff
  have hs := hw.hs1
  have hlt64_c : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → heap1 + W6_BASE_OFF + off < 2 ^ 64 := fun off hoff => by
    have h1 := hw.w14_space_lt hkp hp
    have h2 : W6_BASE_OFF + off < w14TotalScratchBytes := by
      unfold w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF CA_BASE_OFF W6_BASE_OFF CA_GUARD_BYTES; omega
    have h3 : heap1 = w6Heap cfg1 p k a b := rfl
    omega
  -- Step `0`: `CTRL_OUTER_T := 0`!
  obtain ⟨s1, r0, hs1_pc, hws1, hfs1, hrs1⟩ := step_sd_buf_ex (regions := regs1)
    (fetch_of_slice hslStage (k := 0) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_zero] using hpc))
    (by simpa only [Nat.add_zero] using hpc)
    (w14_ctrl_buf hw hkp hp 24 (by decide) (by decide) true) (i := 0) (by decide)
    (by rw [hx28, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
  have hms1_other : ∀ addr, addr < 2 ^ 64 → addr ≠ heap1 + W6_BASE_OFF + 24 → rdW s1 addr = rdW s0 addr := fun addr ha h24 =>
    hfs1 addr ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h24)
  -- Induction on remaining tours `rem = e.tours - tCur`:
  have htour : ∀ (rem tCur : Nat), tCur + rem = e.tours →
      ∀ (pCur : Nat), (rem = 0 ∨ k ≤ pCur ∨ e.maxPos + e.beta ≤ pCur + 1) →
      ∀ (S_cur : List Nat) (stC : Core.State k k) (valsC : Heap) (sC : State),
        sC.pc = pcAt (base + 1) →
        sC.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) →
        sC.getReg .x29 = BitVec.ofNat 64 heap1 →
        sC.getReg .x30 = BitVec.ofNat 64 k →
        sC.getMem (slotAddress heap1 2) = BitVec.ofNat 64 k →
        sC.getMem (w6CtrlAddr heap1 CTRL_N) = BitVec.ofNat 64 k →
        sC.getMem (w6CtrlAddr heap1 CTRL_SP) = 0#64 →
        sC.getMem (w6CtrlAddr heap1 CTRL_OUTER_T) = BitVec.ofNat 64 tCur →
        Realizes sC heap1 valsC →
        Controller64.NativeView (project valsC) stC →
        TargetBounds.Boundary stC →
        Hex.isLLLReduced stC.b (99 / 100) (1 / 2) →
        CellLovasz64.Constants valsC →
        Hex.GramSchmidt.Int.gramDet stC.b k le_rfl = Hex.GramSchmidt.Int.gramDet (LLLInputBasis.fromBasis basis) k le_rfl →
        (∀ v, Hex.Matrix.memLattice stC.b v ↔ Hex.Matrix.memLattice (LLLInputBasis.fromBasis basis) v) →
        W6CEValid sC heap1 cfg1.beta →
        (2 ≤ k → ∀ r ≤ min k pCur, blockPot stC 0 k (by omega) r ≤ (S_cur.getD r 0 : ℝ) / (D24 : ℝ)) →
        let pFin := if rem = 0 then pCur else coneValidTop k e.maxPos
        ∃ t stp cy valsOut stOut,
          Cps (w6Image cfg1) (some regs1) sC t stp cy ∧
          t.pc = pcAt (base + 32) ∧
          t.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
          t.getReg .x29 = BitVec.ofNat 64 heap1 ∧
          t.getReg .x30 = BitVec.ofNat 64 k ∧
          Realizes t heap1 valsOut ∧
          Controller64.NativeView (project valsOut) stOut ∧
          TargetBounds.Boundary stOut ∧
          Hex.isLLLReduced stOut.b (99 / 100) (1 / 2) ∧
          CellLovasz64.Constants valsOut ∧
          Hex.GramSchmidt.Int.gramDet stOut.b k le_rfl = Hex.GramSchmidt.Int.gramDet (LLLInputBasis.fromBasis basis) k le_rfl ∧
          (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice (LLLInputBasis.fromBasis basis) v) ∧
          (2 ≤ k → ∀ r ≤ min k pFin,
            blockPot stOut 0 k (by omega) r ≤ ((gsConeIter k e.maxPos e.beta epsP rem S_cur).getD r 0 : ℝ) / (D24 : ℝ)) ∧
          t.getMem (w6CtrlAddr heap1 CTRL_SP) = 0#64 ∧
          t.getMem (w6CtrlAddr heap1 CTRL_N) = BitVec.ofNat 64 k ∧
          W6CEValid t heap1 cfg1.beta ∧
          (∀ sl ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress heap1 sl) = sC.getMem (slotAddress heap1 sl)) ∧
          stp ≤ rem * (w14StageOneTourCycles k e + 50) + 10 ∧
          cy ≤ rem * (w14StageOneTourCycles k e + 50) + 10 := by
    intro rem
    induction rem with
    | zero =>
      intro tCur ht pCur _ S_cur stC valsC sC hpcC h28C h29C h30C hsl2C hNC hSPC hTC hrlC hvwC hbdC hlllC hcoC hdetC hlatC hceC hpotC
      obtain ⟨u1, r1, hu1_pc, hu1_mem, hx2_u1, hru1⟩ := step_ld_buf_ex (regions := regs1)
        (fetch_of_slice hslStage (k := 1) (by rw [w14StageCode_length]; decide) hpcC) hpcC
        (w14_ctrl_buf hw hkp hp 24 (by decide) (by decide) false) (i := 0) (by decide)
        (by rw [h28C, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
      obtain ⟨u2, r2, hu2_pc, hu2_mem, hx3_u2, hru2⟩ := step_li12_ex (regions := regs1)
        (fetch_of_slice hslStage (k := 2) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using hu1_pc))
        (by simpa only [Nat.add_assoc, base] using hu1_pc) (by decide)
      obtain ⟨u3, r3, hu3_pc, hu3_mem, hru3⟩ := step_bge_taken_ex (regions := regs1)
        (fetch_of_slice hslStage (k := 3) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using hu2_pc))
        (by simpa only [Nat.add_assoc, base] using hu2_pc)
        (by rw [hru2 .x2 (by decide), hx2_u1, Nat.mul_zero, Nat.add_zero, hx3_u2, signExtend12_ofNat_small (by omega)]
            unfold rdW; rw [show BitVec.ofNat 64 (heap1 + W6_BASE_OFF + 24) = w6CtrlAddr heap1 CTRL_OUTER_T from rfl, hTC, bv64_toInt_small (by omega), bv64_toInt_small (by omega)]; omega)
        (w14_pcAt_br base (by omega) (by decide) (by decide))
      have hmu3 : u3.mem = sC.mem := hu3_mem.trans (hu2_mem.trans hu1_mem)
      refine ⟨u3, 3, 3, valsC, stC, guardedRuns_to_cps ((r1.thenDo r2).thenDo r3), hu3_pc,
        (hru3 .x28).trans ((hru2 .x28 (by decide)).trans ((hru1 .x28 (by decide)).trans h28C)),
        (hru3 .x29).trans ((hru2 .x29 (by decide)).trans ((hru1 .x29 (by decide)).trans h29C)),
        (hru3 .x30).trans ((hru2 .x30 (by decide)).trans ((hru1 .x30 (by decide)).trans h30C)),
        realizes_of_memory hrlC hmu3, hvwC, hbdC, hlllC, hcoC, hdetC, hlatC, hpotC,
        by unfold MachineState.getMem; rw [hmu3]; exact hSPC,
        by unfold MachineState.getMem; rw [hmu3]; exact hNC,
        fun r hr1 hr2 => by unfold MachineState.getMem; rw [hmu3]; exact hceC r hr1 hr2,
        fun sl _ => by unfold MachineState.getMem; rw [hmu3], by omega, by omega⟩
    | succ rem' ih =>
      intro tCur ht pCur hca S_cur stC valsC sC hpcC h28C h29C h30C hsl2C hNC hSPC hTC hrlC hvwC hbdC hlllC hcoC hdetC hlatC hceC hpotC
      have hca' : k ≤ pCur ∨ e.maxPos + e.beta ≤ pCur + 1 := by rcases hca with h | h; exact absurd h (by omega); exact h
      obtain ⟨u1, r1, hu1_pc, hu1_mem, hx2_u1, hru1⟩ := step_ld_buf_ex (regions := regs1)
        (fetch_of_slice hslStage (k := 1) (by rw [w14StageCode_length]; decide) hpcC) hpcC
        (w14_ctrl_buf hw hkp hp 24 (by decide) (by decide) false) (i := 0) (by decide)
        (by rw [h28C, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
      obtain ⟨u2, r2, hu2_pc, hu2_mem, hx3_u2, hru2⟩ := step_li12_ex (regions := regs1)
        (fetch_of_slice hslStage (k := 2) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using hu1_pc))
        (by simpa only [Nat.add_assoc, base] using hu1_pc) (by decide)
      obtain ⟨u3, r3, hu3_pc, hu3_mem, hru3⟩ := step_bge_nt_ex (regions := regs1)
        (fetch_of_slice hslStage (k := 3) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using hu2_pc))
        (by simpa only [Nat.add_assoc, base] using hu2_pc)
        (by rw [hru2 .x2 (by decide), hx2_u1, Nat.mul_zero, Nat.add_zero, hx3_u2, signExtend12_ofNat_small (by omega)]
            unfold rdW; rw [show BitVec.ofNat 64 (heap1 + W6_BASE_OFF + 24) = w6CtrlAddr heap1 CTRL_OUTER_T from rfl, hTC, bv64_toInt_small (by omega), bv64_toInt_small (by omega)]; omega)
      obtain ⟨u4, r4, hu4_pc, hwu4, hfu4, hru4⟩ := step_sd_buf_ex (regions := regs1)
        (fetch_of_slice hslStage (k := 4) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using hu3_pc))
        (by simpa only [Nat.add_assoc, base] using hu3_pc)
        (w14_ctrl_buf hw hkp hp 32 (by decide) (by decide) true) (i := 0) (by decide)
        (by rw [hru3 .x28, hru2 .x28 (by decide), hru1 .x28 (by decide), h28C, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
      have hmu4_other : ∀ addr, addr < 2 ^ 64 → addr ≠ heap1 + W6_BASE_OFF + 32 → rdW u4 addr = rdW sC addr := fun addr ha h32 => by
        rw [hfu4 addr ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h32)]
        unfold rdW MachineState.getMem; rw [hu3_mem, hu2_mem, hu1_mem]
      have hu4_real : Realizes u4 heap1 valsC := by
        intro cell hpl; have hhold := hrlC cell hpl
        have hfr : CellHeap64.Frame sC u4 heap1 cell := fun idx hidx => by
          have hsc := (hs.layout_facts hkp hp).2.2.2.2
          have hhi := dp_wordAddress_lt (heap := heap1) hpl hidx hsc
          have h1 := hmu4_other _ (cell.wordAddress heap1 idx).isLt (by have hb : CellLayout64.scratchBytes = 297132359760 := (by decide); unfold W6_BASE_OFF; omega)
          unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
        exact ⟨CellHeap64.Frame.valid hfr hhold.1, (CellHeap64.Frame.value hfr hhold.1).trans hhold.2⟩
      have hu4_s2 : u4.getMem (slotAddress heap1 2) = BitVec.ofNat 64 k := by
        have hsn : (slotAddress heap1 2).toNat = heap1 + 16 := by
          unfold slotAddress; rw [bv64_toNat_eq (by have h1 := hw.w14_space_lt hkp hp; have h2 := w14TotalScratchBytes_val; have h3 : heap1 = w6Heap cfg1 p k a b := rfl; clear * - h1 h2 h3; omega)]
        have h1 := hmu4_other _ (slotAddress heap1 2).isLt (by have hb : CellLayout64.scratchBytes = 297132359760 := (by decide); unfold W6_BASE_OFF; omega)
        unfold rdW at h1; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h1; exact h1.trans hsl2C
      have hu4_N : u4.getMem (w6CtrlAddr heap1 CTRL_N) = BitVec.ofNat 64 k := by
        rw [w6CtrlAddr_eq]; show rdW u4 (heap1 + W6_BASE_OFF + 48) = _; rw [hmu4_other _ (hlt64_c 48 (by decide)) (by omega)]; exact hNC
      have hu4_SP : u4.getMem (w6CtrlAddr heap1 CTRL_SP) = 0#64 := by
        rw [w6CtrlAddr_eq]; show rdW u4 (heap1 + W6_BASE_OFF + 40) = _; rw [hmu4_other _ (hlt64_c 40 (by decide)) (by omega)]; exact hSPC
      have hu4_I : u4.getMem (w6CtrlAddr heap1 CTRL_OUTER_I) = 0#64 := by
        rw [w6CtrlAddr_eq]; show rdW u4 (heap1 + W6_BASE_OFF + 32) = _; simpa only [Nat.mul_zero, Nat.add_zero, Compressor.Common.getReg_x0] using hwu4
      have hu4_T : u4.getMem (w6CtrlAddr heap1 CTRL_OUTER_T) = BitVec.ofNat 64 tCur := by
        rw [w6CtrlAddr_eq]; show rdW u4 (heap1 + W6_BASE_OFF + 24) = _; rw [hmu4_other _ (hlt64_c 24 (by decide)) (by omega)]; exact hTC
      have hu4_ce : W6CEValid u4 heap1 cfg1.beta := fun r hr1 hr2 => by
        have hok : W6_CE_OFF + r * 8 + 8 ≤ W6_EXTRA_BYTES := by have : W6_CE_OFF = 9480 := rfl; have := w6_extra_bytes_val; omega
        change rdW u4 _ = _; rw [hmu4_other _ (hlt64_c _ hok) (by have : W6_CE_OFF = 9480 := rfl; omega)]; exact hceC r hr1 hr2
      obtain ⟨v1, stP, cyP, vals1, st1, cPos, hv1_pc, hv1_28, hv1_29, hv1_30, hv1_real, hv1_view, hv1_bdry, hv1_lll,
        hv1_const, hv1_det, hv1_lat, hv1_pot, hv1_sp, hv1_T, hv1_N, hv1_ce, hv1_slots, hstP, hcyP⟩ :=
        w14_stage_pos_loop_at e basis hw hk1 hkp hp hinput hb0 hb1 hb2_eq htIn hbeta52 hbeta_ge hbeta172
          he_b2 he_bmax he_maxPos hstage_lt hslStage hslTramp hslNest hslUnpkR hslPackR hslSvp hslHkz hslTop hslLib hslEucl
          stC valsC u4 (by simpa only [Nat.add_assoc, base] using hu4_pc)
          ((hru4 .x28).trans ((hru3 .x28).trans ((hru2 .x28 (by decide)).trans ((hru1 .x28 (by decide)).trans h28C))))
          ((hru4 .x29).trans ((hru3 .x29).trans ((hru2 .x29 (by decide)).trans ((hru1 .x29 (by decide)).trans h29C))))
          ((hru4 .x30).trans ((hru3 .x30).trans ((hru2 .x30 (by decide)).trans ((hru1 .x30 (by decide)).trans h30C))))
          hu4_s2 hu4_N hu4_SP hu4_I hu4_real hvwC hbdC hlllC hcoC hdetC hlatC hu4_ce pCur hca' S_cur hpotC
      -- Steps `28..31`: `CTRL_OUTER_T := tCur + 1`, jump to `base + 1`!
      obtain ⟨w1, r28, hw1_pc, hw1_mem, hx2_w1, hrw1⟩ := step_ld_buf_ex (regions := regs1)
        (fetch_of_slice hslStage (k := 28) (by rw [w14StageCode_length]; decide) hv1_pc) hv1_pc
        (w14_ctrl_buf hw hkp hp 24 (by decide) (by decide) false) (i := 0) (by decide)
        (by rw [hv1_28, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
      obtain ⟨w2, r29, hw2_pc, hw2_mem, hx2_w2, hrw2⟩ := step_addi_ex (regions := regs1)
        (fetch_of_slice hslStage (k := 29) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using hw1_pc))
        (by simpa only [Nat.add_assoc, base] using hw1_pc) (by decide)
      obtain ⟨w3, r30, hw3_pc, hww3, hfw3, hrw3⟩ := step_sd_buf_ex (regions := regs1)
        (fetch_of_slice hslStage (k := 30) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using hw2_pc))
        (by simpa only [Nat.add_assoc, base] using hw2_pc)
        (w14_ctrl_buf hw hkp hp 24 (by decide) (by decide) true) (i := 0) (by decide)
        (by rw [hrw2 .x28 (by decide), hrw1 .x28 (by decide), hv1_28, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
      obtain ⟨sN, r31, hsN_pc, hsN_mem, hrsN⟩ := step_j_ex (regions := regs1)
        (fetch_of_slice hslStage (k := 31) (by rw [w14StageCode_length]; decide) (by simpa only [Nat.add_assoc, base] using hw3_pc))
        (by simpa only [Nat.add_assoc, base] using hw3_pc)
        (w14_pcAt_jal base (by omega) (by decide) (by decide))
      have hmsN_other : ∀ addr, addr < 2 ^ 64 → addr ≠ heap1 + W6_BASE_OFF + 24 → rdW sN addr = rdW v1 addr := fun addr ha h24 => by
        rw [show rdW sN addr = rdW w3 addr by unfold rdW MachineState.getMem; rw [hsN_mem],
            hfw3 addr ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h24)]
        unfold rdW MachineState.getMem; rw [hw2_mem, hw1_mem]
      have hsN_real : Realizes sN heap1 vals1 := by
        intro cell hpl; have hhold := hv1_real cell hpl
        have hfr : CellHeap64.Frame v1 sN heap1 cell := fun idx hidx => by
          have hsc := (hs.layout_facts hkp hp).2.2.2.2
          have hhi := dp_wordAddress_lt (heap := heap1) hpl hidx hsc
          have h1 := hmsN_other _ (cell.wordAddress heap1 idx).isLt (by have hb : CellLayout64.scratchBytes = 297132359760 := (by decide); unfold W6_BASE_OFF; omega)
          unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
        exact ⟨CellHeap64.Frame.valid hfr hhold.1, (CellHeap64.Frame.value hfr hhold.1).trans hhold.2⟩
      have hca_next : rem' = 0 ∨ k ≤ coneValidTop k e.maxPos ∨ e.maxPos + e.beta ≤ coneValidTop k e.maxPos + 1 := by
        by_cases hr0 : rem' = 0
        · exact Or.inl hr0
        · right; left; rcases hmulti with h1 | h2
          · omega
          · unfold coneValidTop; rw [if_pos h2]
      obtain ⟨t, stR, cyR, valsOut, stOut, cRest, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_lll,
        ht_const, ht_det, ht_lat, ht_pot, ht_sp, ht_N, ht_ce, ht_slots, hstR, hcyR⟩ :=
        ih (tCur + 1) (by omega) (coneValidTop k e.maxPos) hca_next (gsConeStep k e.maxPos e.beta epsP S_cur)
          st1 vals1 sN hsN_pc
          ((hrsN .x28).trans ((hrw3 .x28).trans ((hrw2 .x28 (by decide)).trans ((hrw1 .x28 (by decide)).trans hv1_28))))
          ((hrsN .x29).trans ((hrw3 .x29).trans ((hrw2 .x29 (by decide)).trans ((hrw1 .x29 (by decide)).trans hv1_29))))
          ((hrsN .x30).trans ((hrw3 .x30).trans ((hrw2 .x30 (by decide)).trans ((hrw1 .x30 (by decide)).trans hv1_30))))
          (by have hsn : (slotAddress heap1 2).toNat = heap1 + 16 := by
                unfold slotAddress; rw [bv64_toNat_eq (by have h1 := hw.w14_space_lt hkp hp; have h2 := w14TotalScratchBytes_val; have h3 : heap1 = w6Heap cfg1 p k a b := rfl; clear * - h1 h2 h3; omega)]
              have h1 := hmsN_other _ (slotAddress heap1 2).isLt (by have hb : CellLayout64.scratchBytes = 297132359760 := (by decide); unfold W6_BASE_OFF; omega)
              unfold rdW at h1; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h1; exact h1.trans ((hv1_slots 2 (by simp)).trans hu4_s2))
          (by rw [w6CtrlAddr_eq]; show rdW sN (heap1 + W6_BASE_OFF + 48) = _; rw [hmsN_other _ (hlt64_c 48 (by decide)) (by omega)]; exact hv1_N)
          (by rw [w6CtrlAddr_eq]; show rdW sN (heap1 + W6_BASE_OFF + 40) = _; rw [hmsN_other _ (hlt64_c 40 (by decide)) (by omega)]; exact hv1_sp)
          (by rw [w6CtrlAddr_eq]; show rdW sN (heap1 + W6_BASE_OFF + 24) = _
              rw [show rdW sN _ = rdW w3 _ by unfold rdW MachineState.getMem; rw [hsN_mem]]
              have hv := hww3; rw [Nat.mul_zero, Nat.add_zero, hx2_w2, hx2_w1, Nat.mul_zero, Nat.add_zero] at hv
              rw [hv]; unfold rdW; rw [show BitVec.ofNat 64 (heap1 + W6_BASE_OFF + 24) = w6CtrlAddr heap1 CTRL_OUTER_T from rfl, hv1_T, hu4_T, show signExtend12 1 = BitVec.ofNat 64 1 from by decide, bv64_add])
          hsN_real hv1_view hv1_bdry hv1_lll hv1_const hv1_det hv1_lat
          (fun r hr1 hr2 => by
            have hok : W6_CE_OFF + r * 8 + 8 ≤ W6_EXTRA_BYTES := by have : W6_CE_OFF = 9480 := rfl; have := w6_extra_bytes_val; omega
            change rdW sN _ = _; rw [hmsN_other _ (hlt64_c _ hok) (by have : W6_CE_OFF = 9480 := rfl; omega)]; exact hv1_ce r hr1 hr2)
          (fun hk2 r hr => hv1_pot hk2 r (by omega))
      have hpFin_eq : (if rem' + 1 = 0 then pCur else coneValidTop k e.maxPos) = coneValidTop k e.maxPos := if_neg (Nat.succ_ne_zero _)
      have hpFin_eq2 : (if rem' = 0 then coneValidTop k e.maxPos else coneValidTop k e.maxPos) = coneValidTop k e.maxPos := by split_ifs <;> rfl
      refine ⟨t, _, _, valsOut, stOut,
        (((guardedRuns_to_cps (((r1.thenDo r2).thenDo r3).thenDo r4)).trans cPos).trans
          (guardedRuns_to_cps (((r28.thenDo r29).thenDo r30).thenDo r31))).trans cRest,
        ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_lll, ht_const, ht_det, ht_lat,
        by simpa only [hpFin_eq, hpFin_eq2, gsConeIter] using ht_pot, ht_sp, ht_N, ht_ce, ?_,
        by rw [Nat.succ_mul]; omega, by rw [Nat.succ_mul]; omega⟩
      intro sl hsl
      have hsl64 : sl < 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; omega
      have hsn : (slotAddress heap1 sl).toNat = heap1 + 8 * sl := by
        unfold slotAddress; rw [bv64_toNat_eq (by have h1 := hw.w14_space_lt hkp hp; have h2 := w14TotalScratchBytes_val; have h3 : heap1 = w6Heap cfg1 p k a b := rfl; clear * - h1 h2 h3 hsl64; omega)]
      rw [ht_slots sl hsl]
      have h1 := hmsN_other _ (slotAddress heap1 sl).isLt (by have hb : CellLayout64.scratchBytes = 297132359760 := (by decide); unfold W6_BASE_OFF; omega)
      unfold rdW at h1; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h1
      rw [h1, hv1_slots sl hsl]
      have h2 := hmu4_other _ (slotAddress heap1 sl).isLt (by have hb : CellLayout64.scratchBytes = 297132359760 := (by decide); unfold W6_BASE_OFF; omega)
      unfold rdW at h2; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h2; exact h2
  have hs1_real : Realizes s1 heap1 vals0 := by
    intro cell hpl; have hhold := hreal cell hpl
    have hfr : CellHeap64.Frame s0 s1 heap1 cell := fun idx hidx => by
      have hsc := (hs.layout_facts hkp hp).2.2.2.2
      have hhi := dp_wordAddress_lt (heap := heap1) hpl hidx hsc
      have h1 := hms1_other _ (cell.wordAddress heap1 idx).isLt (by have hb : CellLayout64.scratchBytes = 297132359760 := (by decide); unfold W6_BASE_OFF; omega)
      unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
    exact ⟨CellHeap64.Frame.valid hfr hhold.1, (CellHeap64.Frame.value hfr hhold.1).trans hhold.2⟩
  obtain ⟨t, stT, cyT, valsOut, stOut, cT, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_lll,
    ht_const, ht_det, ht_lat, ht_pot, ht_sp, ht_N, ht_ce, ht_slots, hstT, hcyT⟩ :=
    htour e.tours 0 (Nat.zero_add e.tours) pPrev (Or.inr hcausal) S_in st0 vals0 s1 (by simpa only [Nat.zero_add] using hs1_pc)
      ((hrs1 .x28).trans hx28) ((hrs1 .x29).trans hx29) ((hrs1 .x30).trans hx30)
      (by have hsn : (slotAddress heap1 2).toNat = heap1 + 16 := by
            unfold slotAddress; rw [bv64_toNat_eq (by have h1 := hw.w14_space_lt hkp hp; have h2 := w14TotalScratchBytes_val; have h3 : heap1 = w6Heap cfg1 p k a b := rfl; clear * - h1 h2 h3; omega)]
          have h1 := hms1_other _ (slotAddress heap1 2).isLt (by have hb : CellLayout64.scratchBytes = 297132359760 := (by decide); unfold W6_BASE_OFF; omega)
          unfold rdW at h1; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h1; exact h1.trans hslot2)
      (by rw [w6CtrlAddr_eq]; show rdW s1 (heap1 + W6_BASE_OFF + 48) = _; rw [hms1_other _ (hlt64_c 48 (by decide)) (by omega)]; exact hctrlN)
      (by rw [w6CtrlAddr_eq]; show rdW s1 (heap1 + W6_BASE_OFF + 40) = _; rw [hms1_other _ (hlt64_c 40 (by decide)) (by omega)]; exact hctrlSP)
      (by rw [w6CtrlAddr_eq]; show rdW s1 (heap1 + W6_BASE_OFF + 24) = _; simpa only [Nat.mul_zero, Nat.add_zero, Compressor.Common.getReg_x0] using hws1)
      hs1_real hview hbdry hlll hconst hdet0 hlat0
      (fun r hr1 hr2 => by
        have hok : W6_CE_OFF + r * 8 + 8 ≤ W6_EXTRA_BYTES := by have : W6_CE_OFF = 9480 := rfl; have := w6_extra_bytes_val; omega
        change rdW s1 _ = _; rw [hms1_other _ (hlt64_c _ hok) (by have : W6_CE_OFF = 9480 := rfl; omega)]; exact hce r hr1 hr2)
      hpot_in
  refine ⟨t, _, _, valsOut, stOut, (guardedRuns_to_cps r0).trans cT, ht_pc, ht_28, ht_29, ht_30,
    ht_real, ht_view, ht_bdry, ht_lll, ht_const, ht_det, ht_lat, ht_pot, ht_sp, ht_N, ht_ce, ?_,
    by unfold w14StageCycles; omega, by unfold w14StageCycles; omega⟩
  intro sl hsl
  have hsl64 : sl < 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; omega
  have hsn : (slotAddress heap1 sl).toNat = heap1 + 8 * sl := by
    unfold slotAddress; rw [bv64_toNat_eq (by have h1 := hw.w14_space_lt hkp hp; have h2 := w14TotalScratchBytes_val; have h3 : heap1 = w6Heap cfg1 p k a b := rfl; clear * - h1 h2 h3 hsl64; omega)]
  rw [ht_slots sl hsl]
  have h1 := hms1_other _ (slotAddress heap1 sl).isLt (by have hb : CellLayout64.scratchBytes = 297132359760 := (by decide); unfold W6_BASE_OFF; omega)
  unfold rdW at h1; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h1; exact h1

/-- Execute `w14ExitCode` (`2` instrs): sets `x21 := 0` and jumps to `pcAt 2990` (`w6_exit_output_at`). -/
theorem w14_exit_at {maxDim S a b p k exitOff : Nat} {cfg1 : W6Config}
    (hexit_lt : w14EntryBase cfg1 + exitOff + 1 < 2 ^ 18)
    (hslExit : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + exitOff) (w14ExitCode (w14EntryBase cfg1) exitOff))
    {s : State} (hpc : s.pc = pcAt (w14EntryBase cfg1 + exitOff)) :
    ∃ t : State,
      Cps (w6Image cfg1) (some (w6ExtRegs cfg1 p k S a b)) s t 2 2 ∧
      t.pc = pcAt 2990 ∧
      t.getReg .x21 = 0#64 ∧
      t.mem = s.mem ∧
      (∀ r, r ≠ .x21 → t.getReg r = s.getReg r) := by
  let regs1 := w6ExtRegs cfg1 p k S a b
  obtain ⟨s1, r0, hs1_pc, hs1_mem, hx21_1, hrs1⟩ := step_li12_ex (regions := regs1)
    (fetch_of_slice hslExit (k := 0) (by rw [w14ExitCode_length]; decide) (by simpa only [Nat.add_zero] using hpc))
    (by simpa only [Nat.add_zero] using hpc) (by decide)
  obtain ⟨t, r1, ht_pc, ht_mem, hrt⟩ := step_j_ex (regions := regs1)
    (fetch_of_slice hslExit (k := 1) (by rw [w14ExitCode_length]; decide) (by simpa only [Nat.zero_add] using hs1_pc))
    (by simpa only [Nat.zero_add] using hs1_pc)
    (w14JalAbs_target (w14EntryBase cfg1 + exitOff + 1) 2990 (by omega) (by decide))
  exact ⟨t, guardedRuns_to_cps (r0.thenDo r1), ht_pc,
    (hrt .x21).trans (by rw [hx21_1]; decide), ht_mem.trans hs1_mem, fun r hr => (hrt r).trans (hrs1 r hr)⟩

/-! ## Section 2: Master `w14_prefix_certificate` (`w14SchedOpt`, M2-DFIN169 10-Stage Schedule) -/

/-- Locked M2-DFIN169 10-stage dim-1024 schedule (`52×20 → 96×25 → 125×200 → 169×45 →
5-sweep causal cone [(848,169),(679,169),(510,169),(341,169),(172,169)] → closing d=169`), defined
locally in `W14Entry` so `W14DualProgram`..`W14DualExecDP_B` remain completely untouched! -/
def w14SchedOpt : List W14SchedEntry :=
  [ { useDP := false, beta := 52,  tours := 20,  maxPos := 1023 }
  , { useDP := false, beta := 96,  tours := 25,  maxPos := 1023 }
  , { useDP := false, beta := 125, tours := 200, maxPos := 1023 }
  , { useDP := true,  beta := 169, tours := 45,  maxPos := 1023 }
  , { useDP := true,  beta := 169, tours := 1,   maxPos := 848  }
  , { useDP := true,  beta := 169, tours := 1,   maxPos := 679  }
  , { useDP := true,  beta := 169, tours := 1,   maxPos := 510  }
  , { useDP := true,  beta := 169, tours := 1,   maxPos := 341  }
  , { useDP := true,  beta := 169, tours := 1,   maxPos := 172  }
  , { useDP := true,  beta := 169, tours := 1,   maxPos := 1    }
  ]

private theorem w14_stages_split {img : Image} {entryBase stageOff : Nat} {e : W14SchedEntry} {es : List W14SchedEntry}
    (h : SliceAt img (entryBase + stageOff) (w14StagesCode entryBase stageOff (e :: es))) :
    SliceAt img (entryBase + stageOff) (w14StageCode entryBase stageOff e) ∧
    SliceAt img (entryBase + (stageOff + 32)) (w14StagesCode entryBase (stageOff + 32) es) := by
  unfold w14StagesCode at h
  refine ⟨h.left, ?_⟩
  have hr := h.right
  rwa [w14StageCode_length, Nat.add_assoc] at hr

private theorem w14_total_cy_le {st1 stS stOut coreB W k : Nat}
    (h1 : st1 ≤ 12 * coreB + 9) (hS : stS ≤ w14StagesCycles k w14SchedOpt)
    (hOut : stOut ≤ 1024 * (46 + 16 * 9) + 9)
    (hcore : 12 * coreB + 500000 ≤ 10000000000000000000000000000000)
    (hmono : w14TotalCycles w14SchedOpt k ≤ W) :
    st1 + 7 + 12 * 172 + 1 + 2 + stS + 2 + stOut ≤ W := by
  unfold w14TotalCycles at hmono; omega

private theorem w14_host_entry_pre_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (vals : Heap) (s : State)
    (hpc : s.pc = pcAt LBL_w6_entry)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hslot2 : s.getMem (slotAddress (w6Heap cfg p k a b) 2) = BitVec.ofNat 64 k)
    (hreal : Realizes s (w6Heap cfg p k a b) vals) :
    let heap := w6Heap cfg p k a b
    ∃ t,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t 7 7 ∧
      t.pc = pcAt (LBL_w6_entry + 7) ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s.getReg .x30 ∧
      t.getReg .x3 = w6Addr heap W6_CE_OFF ∧
      Realizes t heap vals ∧
      W6OnlyWrites heap s t (fun off => off = CTRL_N * 8 ∨ off = CTRL_HEAP * 8 ∨ off = CTRL_SP * 8) ∧
      t.getMem (w6CtrlAddr heap CTRL_N) = BitVec.ofNat 64 k ∧
      t.getMem (w6CtrlAddr heap CTRL_SP) = 0#64 := by
  intro heap
  let regs := some (w6ExtRegs cfg p k S a b)
  have hsp_lt := (hs.layout_facts hkp hp).2.2.2.1
  have hcode : ∀ j (hj : j < 7) (op : Instr),
      w6EntryPre[j]'(by simpa [w6EntryPre] using hj) = op →
      ((w6Image cfg).code[LBL_w6_entry + j]?).bind decodeInstruction = some (.base op) := fun j hj op hop => by
    subst hop
    have hl : w6EntryPre.length = 7 := rfl
    apply w6_code_w6Entry_prefix_at cfg (LBL_w6_entry + j) j rfl
      (by rw [List.length_append, hl, ceStoreAll_length]; omega)
    rw [List.getElem_append_left (by omega)]
  have c0 := w6_step_ld (regions := regs) (by decide) .x2 .x29 (BitVec.ofNat 12 16)
    (hcode 0 (by decide) _ rfl) s hpc (addr := slotAddress heap 2) (val := BitVec.ofNat 64 k)
    (by rw [hx29]; exact w6_slot_addr_eq heap 2 (by decide)) (hs.slot_rw hkp hp (by decide)) hslot2
  let s1 := (s.setReg .x2 (BitVec.ofNat 64 k)).setPC (pcAt (LBL_w6_entry + 1))
  have c1 := w6_step_sd (regions := regs) (by decide) .x28 .x2 (BitVec.ofNat 12 48)
    (hcode 1 (by decide) _ rfl) s1 rfl (addr := w6CtrlAddr heap CTRL_N) (val := BitVec.ofNat 64 k)
    (by simp only [s1, HermiteSVP.W6.ExecBase.getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]; exact w6_ctrl_addr_eq heap CTRL_N (by decide))
    (hs.w6_rw hkp hp (off := CTRL_N * 8) (by decide) (by decide))
    (by simp only [s1, HermiteSVP.W6.ExecBase.getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
  let s2 := (s1.setMem (w6CtrlAddr heap CTRL_N) (BitVec.ofNat 64 k)).setPC (pcAt (LBL_w6_entry + 2))
  have c2 := w6_step_sd (regions := regs) (by decide) .x28 .x29 (BitVec.ofNat 12 56)
    (hcode 2 (by decide) _ rfl) s2 rfl (addr := w6CtrlAddr heap CTRL_HEAP) (val := BitVec.ofNat 64 heap)
    (by simp only [s2, s1, HermiteSVP.W6.ExecBase.getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]; exact w6_ctrl_addr_eq heap CTRL_HEAP (by decide))
    (hs.w6_rw hkp hp (off := CTRL_HEAP * 8) (by decide) (by decide))
    (by simp only [s2, s1, heap, HermiteSVP.W6.ExecBase.getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29])
  let s3 := (s2.setMem (w6CtrlAddr heap CTRL_HEAP) (BitVec.ofNat 64 heap)).setPC (pcAt (LBL_w6_entry + 3))
  have c3 := w6_step_sd (regions := regs) (by decide) .x28 .x0 (BitVec.ofNat 12 40)
    (hcode 3 (by decide) _ rfl) s3 rfl (addr := w6CtrlAddr heap CTRL_SP) (val := 0#64)
    (by simp only [s3, s2, s1, HermiteSVP.W6.ExecBase.getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]; exact w6_ctrl_addr_eq heap CTRL_SP (by decide))
    (hs.w6_rw hkp hp (off := CTRL_SP * 8) (by decide) (by decide)) (Compressor.Common.getReg_x0 _)
  let s4 := (s3.setMem (w6CtrlAddr heap CTRL_SP) 0#64).setPC (pcAt (LBL_w6_entry + 4))
  have c4 := w6_step_lui (regions := regs) (by decide) .x3 (BitVec.ofNat 20 2)
    (hcode 4 (by decide) _ rfl) s4 rfl (val := 8192#64) (by decide)
  let s5 := (s4.setReg .x3 8192#64).setPC (pcAt (LBL_w6_entry + 5))
  have c5 := w6_step_addi (regions := regs) (by decide) .x3 .x3 (BitVec.ofNat 12 1288)
    (hcode 5 (by decide) _ rfl) s5 rfl (val := BitVec.ofNat 64 W6_CE_OFF)
    (by simp only [s5, HermiteSVP.W6.ExecBase.getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; decide)
  let s6 := (s5.setReg .x3 (BitVec.ofNat 64 W6_CE_OFF)).setPC (pcAt (LBL_w6_entry + 6))
  have c6 := w6_step_add (regions := regs) (by decide) .x3 .x28 .x3
    (hcode 6 (by decide) _ rfl) s6 rfl (val := w6Addr heap W6_CE_OFF)
    (by simp only [s6, s5, s4, s3, s2, s1, HermiteSVP.W6.ExecBase.getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]
        unfold w6Addr; rw [← BitVec.ofNat_add])
  let t := (s6.setReg .x3 (w6Addr heap W6_CE_OFF)).setPC (pcAt (LBL_w6_entry + 7))
  let Ppre : Nat → Prop := fun off => off = CTRL_N * 8 ∨ off = CTRL_HEAP * 8 ∨ off = CTRL_SP * 8
  have hf0 : W6OnlyWrites heap s s1 Ppre :=
    W6OnlyWrites.of_mem_eq (t := s1) (P := Ppre) (by simp only [s1, Compressor.Common.mem_setPC, HermiteSVP.W6.ExecBase.mem_setReg_eq])
  have hf1 : W6OnlyWrites heap s1 s2 Ppre :=
    (W6OnlyWrites.setMem_ctrl (idx := CTRL_N) (v := BitVec.ofNat 64 k) (P := Ppre) (by decide) (Or.inl rfl)).trans
      (W6OnlyWrites.of_mem_eq (t := s2) (P := Ppre) Compressor.Common.mem_setPC)
  have hf2 : W6OnlyWrites heap s2 s3 Ppre :=
    (W6OnlyWrites.setMem_ctrl (idx := CTRL_HEAP) (v := BitVec.ofNat 64 heap) (P := Ppre) (by decide) (Or.inr (Or.inl rfl))).trans
      (W6OnlyWrites.of_mem_eq (t := s3) (P := Ppre) Compressor.Common.mem_setPC)
  have hf3 : W6OnlyWrites heap s3 s4 Ppre :=
    (W6OnlyWrites.setMem_ctrl (idx := CTRL_SP) (v := 0#64) (P := Ppre) (by decide) (Or.inr (Or.inr rfl))).trans
      (W6OnlyWrites.of_mem_eq (t := s4) (P := Ppre) Compressor.Common.mem_setPC)
  have hf4 : W6OnlyWrites heap s4 t Ppre :=
    W6OnlyWrites.of_mem_eq (t := t) (P := Ppre) (by simp only [t, s6, s5, Compressor.Common.mem_setPC, HermiteSVP.W6.ExecBase.mem_setReg_eq])
  have hfw : W6OnlyWrites heap s t Ppre := hf0.trans (hf1.trans (hf2.trans (hf3.trans hf4)))
  refine ⟨t, (((((c0.trans c1).trans c2).trans c3).trans c4).trans c5).trans c6, rfl,
    by simp only [t, s6, s5, s4, s3, s2, s1, heap, HermiteSVP.W6.ExecBase.getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28],
    by simp only [t, s6, s5, s4, s3, s2, s1, heap, HermiteSVP.W6.ExecBase.getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29],
    by simp only [t, s6, s5, s4, s3, s2, s1, HermiteSVP.W6.ExecBase.getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
    by simp only [t, HermiteSVP.W6.ExecBase.getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
    hfw.realizes hreal hsp_lt, hfw,
    by simp only [t, s6, s5, s4, s3, s2, getMem_setPC, getMem_setReg]
       rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_N) (j := CTRL_SP) (by decide) (by decide) (by decide) hsp_lt),
         getMem_setPC, getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_N) (j := CTRL_HEAP) (by decide) (by decide) (by decide) hsp_lt),
         getMem_setPC, MachineState.getMem_setMem_eq],
    by simp only [t, s6, s5, s4, getMem_setPC, getMem_setReg, MachineState.getMem_setMem_eq]⟩

private theorem runCone_getD_k {k : Nat} (hk : 2 ≤ k) (cone : List ConeSweep) (S : List Nat) (hS : S.getD k 0 = 0) :
    (runCone k cone S).getD k 0 = 0 := by
  induction cone generalizing S with
  | nil => exact hS
  | cons sw rest ih =>
    apply ih
    unfold gsConeStep
    obtain ⟨_, hpost, _⟩ := gsPrimalPrefixEps_spec (s := k) (b_prev := sw.β) (m := min sw.p (k - 1)) (epsP := sw.epsP) (by omega) S
    rw [hpost k (by omega), hS]

theorem w14E_sum10 {f : W14SchedEntry → Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat}
    {e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 : W14SchedEntry}
    (h0 : a0 ≤ f e0) (h1 : a1 ≤ f e1) (h2 : a2 ≤ f e2) (h3 : a3 ≤ f e3) (h4 : a4 ≤ f e4)
    (h5 : a5 ≤ f e5) (h6 : a6 ≤ f e6) (h7 : a7 ≤ f e7) (h8 : a8 ≤ f e8) (h9 : a9 ≤ f e9) :
    a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 ≤ ([e0, e1, e2, e3, e4, e5, e6, e7, e8, e9].map f).sum := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

theorem w14E_hpot_fin {k : Nat} (hk2 : 2 ≤ k) (hk1024 : k ≤ 1024) {stOut : Core.State k k}
    (h1 : blockPot stOut 0 k (by omega) 1 ≤
      (((gsConeIter k 1 169 W14_EPS_172 1
        (gsConeIter k 172 169 W14_EPS_172 1
          (gsConeIter k 341 169 W14_EPS_172 1
            (gsConeIter k 510 169 W14_EPS_172 1
              (gsConeIter k 679 169 W14_EPS_172 1
                (gsConeIter k 848 169 W14_EPS_172 1
                  (gsConeIter k 1023 169 W14_EPS_172 45
                    (gsConeIter k 1023 125 W14_EPS_PRE 200
                      (gsConeIter k 1023 96 W14_EPS_PRE 25
                        (gsConeIter k 1023 52 W14_EPS_PRE 20 (gsInitList180 k))))))))))).getD 1 0 : Nat) : ℝ) / (D24 : ℝ)) :
    blockPot stOut 0 k (by omega) 1 ≤
      ((gsClosingVal k W14_D_FIN W14_EPS_172 (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : Nat) : ℝ) / (D24 : ℝ) := by
  let S0 : List Nat := gsInitList180 k
  have heq_list :
      gsConeIter k 1 169 W14_EPS_172 1
        (gsConeIter k 172 169 W14_EPS_172 1
          (gsConeIter k 341 169 W14_EPS_172 1
            (gsConeIter k 510 169 W14_EPS_172 1
              (gsConeIter k 679 169 W14_EPS_172 1
                (gsConeIter k 848 169 W14_EPS_172 1
                  (gsConeIter k 1023 169 W14_EPS_172 45
                    (gsConeIter k 1023 125 W14_EPS_PRE 200
                      (gsConeIter k 1023 96 W14_EPS_PRE 25
                        (gsConeIter k 1023 52 W14_EPS_PRE 20 S0))))))))) =
      gsConeStep k 1 W14_D_FIN W14_EPS_172 (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) := by
    have g0 : S0.drop k = [0] := w14E_init_good
    have g1 := w14E_stage_good hk2 hk1024 52 W14_EPS_PRE 20 g0
    have g2 := w14E_stage_good hk2 hk1024 96 W14_EPS_PRE 25 g1
    have g3 := w14E_stage_good hk2 hk1024 125 W14_EPS_PRE 200 g2
    rw [gsConeIter_full_eq_applyStage hk2 hk1024 g0, gsConeIter_full_eq_applyStage hk2 hk1024 g1,
      gsConeIter_full_eq_applyStage hk2 hk1024 g2, gsConeIter_full_eq_applyStage hk2 hk1024 g3]
    simp only [gsConeIter, runCone, w14OuterCone, gsSchedUQ24_180, w14OuterStages, List.foldl_cons,
      List.foldl_nil, S0, W14_D_FIN]
  have hSk : (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)).getD k 0 = 0 :=
    runCone_getD_k hk2 w14OuterCone _ (gsSchedUQ24_180_getD_k hk2 w14OuterStages)
  have hget1 := gsConeStep_closing_getD_1 hk2 _ hSk
  rw [heq_list, hget1] at h1; exact h1

/-- Base `W6Config` of the locked dim-1024 M2-DFIN169 + M3 submission (`tours` is irrelevant: the legacy
`w6EntryLoop` is replaced by `cfg.tail`). -/
def w14Base1024 : W6Config :=
  { maxDim := 1024, b0 := 52, b1 := 96, b2 := 125, beta := 172, tInner := 25 }

/-- Full locked dim-1024 configuration (frozen host + T1 `c = 70` stubs + M3 in-place `D+P` tail with M2-DFIN169 `w14SchedOpt`). -/
def w14Cfg1024 : W6Config := w14DualConfig w14Base1024 w14SchedOpt

/-- Length (in instructions) of the appended dual tail. -/
def w14DualTailLen (sched : List W14SchedEntry) : Nat := 3789 + 32 * sched.length

theorem w14Image_code_length (cfg : W6Config) (sched : List W14SchedEntry) :
    (w6Image (w14DualConfig cfg sched)).code.length = w14EntryBase cfg + w14DualTailLen sched := by
  rw [w6Image_code_length]
  unfold w14DualConfig w14DualTailLen w14EntryBase LBL_w6_entry
  simp only [Option.map_some, Option.getD_some, Compressor.Common.encodeProgram, List.length_map,
    w14DualTail_length]

/-- **Master Wave-14 M2-DFIN169 + M3 Zero-`heap2` Deterministic `RiscvPrefixCertificate` Theorem (`w14SchedOpt`, 10 stages):**
Certifies `w6Image w14Cfg1024` for EVERY dimension `1 ≤ k ≤ p ≤ 1024`
with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`! -/
theorem w14_prefix_certificate {W S : Nat}
    (hW_pos : 0 < W) (hW_max : W ≤ MAX_CYCLES)
    (hW_ge : w14TotalCycles w14SchedOpt 1024 ≤ W)
    (hw : W14SpaceOk 1024 w14Cfg1024 S W14_GAMMA_NUM W14_GAMMA_DEN) :
    RiscvPrefixCertificate 1024 (w6Image w14Cfg1024) W S W14_GAMMA_NUM W14_GAMMA_DEN := by
  let cfg1 := w14Cfg1024
  have hs := hw.hs1
  have hcode_pos : 0 < (w6Image cfg1).code.length := by
    have h1 := w14Image_code_length w14Base1024 w14SchedOpt
    change (w6Image cfg1).code.length = _ at h1
    rw [h1]; unfold w14EntryBase LBL_w6_entry w14DualTailLen; omega
  refine ⟨by unfold SupportedDimension; decide, hcode_pos, ⟨hW_pos, hW_max⟩, ⟨by decide, by decide⟩, ?_⟩
  intro p k hk_pos hkp hp
  refine ⟨hs.dimensionLayoutValid hkp hp, ?_⟩
  apply riscvDimensionSolvesWithin_of_deterministic
  intro basis hinput
  let heap1 := w6Heap cfg1 p k W14_GAMMA_NUM W14_GAMMA_DEN
  have hk1024 : k ≤ 1024 := hkp.trans hp
  have hsp_lt := (hs.layout_facts hkp hp).2.2.2.1
  have hslAll := w14DualConfig_tail_slices w14Base1024 w14SchedOpt (by decide) (by decide)
  have htramp := hslAll.slTramp
  have hnest := hslAll.slNested
  have hunpkR := hslAll.slUnpackRows
  have hpackR := hslAll.slPackRows
  have hsvp := hslAll.slDualSvp
  have hhkz := hslAll.slDualHkz
  have htop := hslAll.slTopDP
  have hlib := hslAll.lib
  have hstages := hslAll.slStages
  have hexit := hslAll.slExit
  -- 1. Startup + Input + Initializer + Initial HexLLL + Entry Hook (`0 → LBL_w6_entry`)
  obtain ⟨s1, st1, cy1, vals1, stInit, c1, hs1_pc, hs1_28, hs1_29, hs1_30, hs1_s1, hs1_s2, hs1_real, hs1_view,
    hs1_bdry, hs1_lll, hs1_lat, hs1_det, hs1_const, hs1_zero, hst1, hcy1⟩ :=
    w6_startup_to_entry_at hs hw.hoff0 basis hk_pos hkp hp hinput
  -- 2. `w6EntryPre` (`LBL_w6_entry → LBL_w6_entry + 7`) with `W6OnlyWrites` preserving `CTRL_NESTED = 0`!
  obtain ⟨s2, c2, hs2_pc, hs2_28, hs2_29, hs2_30, hs2_3, hs2_real, hfw2, hs2_N, hs2_SP⟩ :=
    w14_host_entry_pre_at hs hkp hp vals1 s1 hs1_pc hs1_28 hs1_29 hs1_s2 hs1_real
  -- 3. `ceStoreAll 172` (`LBL_w6_entry + 7 → w14EntryBase cfg1`)
  obtain ⟨s3, c3, hs3_pc, hs3_28, hs3_29, hs3_30, hfw3, hs3_ce⟩ :=
    w6_ceStoreAll_at hs hkp hp s2 hs2_pc hs2_3
  -- 4. Trampoline (`w14EntryBase cfg1 → w14EntryBase cfg1 + w14OffEntryLoop`)
  have hs3_pc' : s3.pc = pcAt (w14EntryBase cfg1) := by
    change s3.pc = pcAt (LBL_w6_entry + 7 + 12 * cfg1.beta); exact hs3_pc
  obtain ⟨sTr, cTr, hsTr_pc, hsTr_mem, hsTr_reg⟩ := w14_tramp_at (regions := w6ExtRegs cfg1 p k S W14_GAMMA_NUM W14_GAMMA_DEN) htramp hs3_pc'
  -- 5. Host fast-path of `w14NestedHandlerCode` (`CTRL_NESTED == 0` → `w14EntryBase cfg1 + w14OffEntryLoop + 146`)!
  have hsTr_nest0 : sTr.getMem (w6CtrlAddr heap1 CTRL_NESTED) = 0#64 := by
    rw [show sTr.getMem _ = s3.getMem _ by unfold MachineState.getMem; rw [hsTr_mem]]
    rw [hfw3.read_ctrl (idx := CTRL_NESTED) (by decide) (by have : W6_CE_OFF = 9480 := rfl; unfold CTRL_NESTED; omega) hsp_lt]
    rw [hfw2.read_ctrl (idx := CTRL_NESTED) (by decide) (by decide) hsp_lt]
    rw [w6CtrlAddr_eq]; exact hs1_zero (CTRL_NESTED * 8) (by decide) (by decide)
  obtain ⟨sH, cH, hsH_pc, hsH_mem, hsH_reg⟩ :=
    w14_nested_handler_host_at hw hkp hp hnest hsTr_pc ((hsTr_reg .x28).trans (hs3_28.trans hs2_28)) hsTr_nest0
  have hsH_s3_mem : sH.mem = s3.mem := hsH_mem.trans hsTr_mem
  have hsH_28 : sH.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) := (hsH_reg .x28 (by decide)).trans ((hsTr_reg .x28).trans (hs3_28.trans hs2_28))
  have hsH_29 : sH.getReg .x29 = BitVec.ofNat 64 heap1 := (hsH_reg .x29 (by decide)).trans ((hsTr_reg .x29).trans (hs3_29.trans hs2_29))
  have hsH_30 : sH.getReg .x30 = BitVec.ofNat 64 k := (hsH_reg .x30 (by decide)).trans ((hsTr_reg .x30).trans (hs3_30.trans (hs2_30.trans hs1_30)))
  have hsH_s1 : sH.getMem (slotAddress heap1 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) := by
    rw [show sH.getMem _ = s3.getMem _ by unfold MachineState.getMem; rw [hsH_s3_mem]]
    exact (hfw3.read_slot (by decide) hsp_lt).trans ((hfw2.read_slot (by decide) hsp_lt).trans hs1_s1)
  have hsH_s2 : sH.getMem (slotAddress heap1 2) = BitVec.ofNat 64 k := by
    rw [show sH.getMem _ = s3.getMem _ by unfold MachineState.getMem; rw [hsH_s3_mem]]
    exact (hfw3.read_slot (by decide) hsp_lt).trans ((hfw2.read_slot (by decide) hsp_lt).trans hs1_s2)
  have hsH_N : sH.getMem (w6CtrlAddr heap1 CTRL_N) = BitVec.ofNat 64 k := by
    rw [show sH.getMem _ = s3.getMem _ by unfold MachineState.getMem; rw [hsH_s3_mem]]
    exact (hfw3.read_ctrl (idx := CTRL_N) (by decide) (by have : W6_CE_OFF = 9480 := rfl; unfold CTRL_N; omega) hsp_lt).trans hs2_N
  have hsH_SP : sH.getMem (w6CtrlAddr heap1 CTRL_SP) = 0#64 := by
    rw [show sH.getMem _ = s3.getMem _ by unfold MachineState.getMem; rw [hsH_s3_mem]]
    exact (hfw3.read_ctrl (idx := CTRL_SP) (by decide) (by have : W6_CE_OFF = 9480 := rfl; unfold CTRL_SP; omega) hsp_lt).trans hs2_SP
  have hsH_real : Realizes sH heap1 vals1 := realizes_of_memory (hfw3.realizes hs2_real hsp_lt) hsH_s3_mem
  have hsH_ce : W6CEValid sH heap1 cfg1.beta := fun r hr1 hr2 => by
    rw [show sH.getMem _ = s3.getMem _ by unfold MachineState.getMem; rw [hsH_s3_mem]]; exact hs3_ce r hr1 hr2
  -- 6. Initial LLL potential bound `S0 = gsInitList180 k` + split all 10 stages of `w14SchedOpt`!
  let S0 : List Nat := gsInitList180 k
  have hpot0 : 2 ≤ k → ∀ r ≤ min k k, blockPot stInit 0 k (by omega) r ≤ (S0.getD r 0 : ℝ) / (D24 : ℝ) := fun hk2 r hr => by
    unfold blockPot; rw [dif_pos (by omega)]
    exact lll_to_gsInitUQ24 hs1_bdry hk2 (by omega) (fun i hi => by
      have hlov := isLLLReduced_lovasz hs1_bdry hs1_lll i (by omega)
      have h50 := lovasz_to_50_37_and_log hs1_bdry (r := i + 1) (by omega) (by omega)
        (isLLLReduced_prefixSizeReduced hs1_lll (i + 2)) hlov
      simpa only [Nat.zero_add, Nat.add_sub_cancel] using h50.2) r (by omega)
  have ⟨hsl0, hst_r1⟩ := w14_stages_split hstages
  have ⟨hsl1, hst_r2⟩ := w14_stages_split hst_r1
  have ⟨hsl2, hst_r3⟩ := w14_stages_split hst_r2
  have ⟨hsl3, hst_r4⟩ := w14_stages_split hst_r3
  have ⟨hsl4, hst_r5⟩ := w14_stages_split hst_r4
  have ⟨hsl5, hst_r6⟩ := w14_stages_split hst_r5
  have ⟨hsl6, hst_r7⟩ := w14_stages_split hst_r6
  have ⟨hsl7, hst_r8⟩ := w14_stages_split hst_r7
  have ⟨hsl8, hst_r9⟩ := w14_stages_split hst_r8
  have ⟨hsl9, _⟩ := w14_stages_split hst_r9
  have hbase_lt : ∀ off, off ≤ 5000 → w14EntryBase cfg1 + off + 64 < 2 ^ 18 := fun off hoff => by
    have := hs.entry_lt_2p20; have h2 : w14EntryBase cfg1 = w14EntryBase w14Cfg1024 := rfl; omega
  -- Execute Stages 0..3 (full tours: `52×20, 96×25, 125×200, 169×45`)!
  obtain ⟨u0, st_0, cy_0, v0, B0, c_0, hp0, h28_0, h29_0, h30_0, hr0, hv0, hb0', hl0, hco0, hd0, hlt0, hpo0, hsp0, hN0, hce0, hslt0, hst_0, hcy_0⟩ :=
    w14_stage_at _ basis hw hk_pos hkp hp hinput (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (hbase_lt _ (by unfold w14OffEntryLoop; decide))
      hsl0 htramp hnest hunpkR hpackR hsvp hhkz htop hlib hslAll.slEuclid stInit vals1 sH (by simpa only [Nat.add_assoc] using hsH_pc) hsH_28 hsH_29 hsH_30
      hsH_s2 hsH_N hsH_SP hsH_real hs1_view hs1_bdry hs1_lll hs1_const hs1_det hs1_lat hsH_ce k (Or.inl le_rfl) (Or.inr (by dsimp only; omega)) S0 hpot0
  obtain ⟨u1, st_1, cy_1, v1, B1, c_1, hp1, h28_1, h29_1, h30_1, hr1, hv1, hb1', hl1, hco1, hd1, hlt1, hpo1, hsp1, hN1, hce1, hslt1, hst_1, hcy_1⟩ :=
    w14_stage_at _ basis hw hk_pos hkp hp hinput (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (hbase_lt _ (by unfold w14OffEntryLoop; decide))
      hsl1 htramp hnest hunpkR hpackR hsvp hhkz htop hlib hslAll.slEuclid B0 v0 u0 (by simpa only [Nat.add_assoc] using hp0) h28_0 h29_0 h30_0
      ((hslt0 2 (by simp)).trans hsH_s2) hN0 hsp0 hr0 hv0 hb0' hl0 hco0 hd0 hlt0 hce0 _ (Or.inl (by dsimp only; unfold coneValidTop; split_ifs <;> omega)) (Or.inr (by dsimp only; omega)) _ hpo0
  obtain ⟨u2, st_2, cy_2, v2, B2, c_2, hp2, h28_2, h29_2, h30_2, hr2, hv2, hb2', hl2, hco2, hd2, hlt2, hpo2, hsp2, hN2, hce2, hslt2, hst_2, hcy_2⟩ :=
    w14_stage_at _ basis hw hk_pos hkp hp hinput (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (hbase_lt _ (by unfold w14OffEntryLoop; decide))
      hsl2 htramp hnest hunpkR hpackR hsvp hhkz htop hlib hslAll.slEuclid B1 v1 u1 (by simpa only [Nat.add_assoc] using hp1) h28_1 h29_1 h30_1
      ((hslt1 2 (by simp)).trans ((hslt0 2 (by simp)).trans hsH_s2)) hN1 hsp1 hr1 hv1 hb1' hl1 hco1 hd1 hlt1 hce1 _ (Or.inl (by dsimp only; unfold coneValidTop; split_ifs <;> omega)) (Or.inr (by dsimp only; omega)) _ hpo1
  obtain ⟨u3, st_3, cy_3, v3, B3, c_3, hp3, h28_3, h29_3, h30_3, hr3, hv3, hb3', hl3, hco3, hd3, hlt3, hpo3, hsp3, hN3, hce3, hslt3, hst_3, hcy_3⟩ :=
    w14_stage_at _ basis hw hk_pos hkp hp hinput (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (hbase_lt _ (by unfold w14OffEntryLoop; decide))
      hsl3 htramp hnest hunpkR hpackR hsvp hhkz htop hlib hslAll.slEuclid B2 v2 u2 (by simpa only [Nat.add_assoc] using hp2) h28_2 h29_2 h30_2
      ((hslt2 2 (by simp)).trans ((hslt1 2 (by simp)).trans ((hslt0 2 (by simp)).trans hsH_s2))) hN2 hsp2 hr2 hv2 hb2' hl2 hco2 hd2 hlt2 hce2 _ (Or.inl (by dsimp only; unfold coneValidTop; split_ifs <;> omega)) (Or.inr (by dsimp only; omega)) _ hpo2
  -- Execute Stages 4..8 (5-sweep shrinking causal cone: `(848,169),(679,169),(510,169),(341,169),(172,169)`) and closing stage 9 (`β = 169`, `maxPos = 1`)!
  obtain ⟨u4, st_4, cy_4, v4, B4, c_4, hp4, h28_4, h29_4, h30_4, hr4, hv4, hb4', hl4, hco4, hd4, hlt4, hpo4, hsp4, hN4, hce4, hslt4, hst_4, hcy_4⟩ :=
    w14_stage_at _ basis hw hk_pos hkp hp hinput (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (hbase_lt _ (by unfold w14OffEntryLoop; decide))
      hsl4 htramp hnest hunpkR hpackR hsvp hhkz htop hlib hslAll.slEuclid B3 v3 u3 (by simpa only [Nat.add_assoc] using hp3) h28_3 h29_3 h30_3
      ((hslt3 2 (by simp)).trans ((hslt2 2 (by simp)).trans ((hslt1 2 (by simp)).trans ((hslt0 2 (by simp)).trans hsH_s2)))) hN3 hsp3 hr3 hv3 hb3' hl3 hco3 hd3 hlt3 hce3 _ (Or.inl (by dsimp only; unfold coneValidTop; split_ifs <;> omega)) (Or.inl le_rfl) _ hpo3
  obtain ⟨u5, st_5, cy_5, v5, B5, c_5, hp5, h28_5, h29_5, h30_5, hr5, hv5, hb5', hl5, hco5, hd5, hlt5, hpo5, hsp5, hN5, hce5, hslt5, hst_5, hcy_5⟩ :=
    w14_stage_at _ basis hw hk_pos hkp hp hinput (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (hbase_lt _ (by unfold w14OffEntryLoop; decide))
      hsl5 htramp hnest hunpkR hpackR hsvp hhkz htop hlib hslAll.slEuclid B4 v4 u4 (by simpa only [Nat.add_assoc] using hp4) h28_4 h29_4 h30_4
      ((hslt4 2 (by simp)).trans ((hslt3 2 (by simp)).trans ((hslt2 2 (by simp)).trans ((hslt1 2 (by simp)).trans ((hslt0 2 (by simp)).trans hsH_s2))))) hN4 hsp4 hr4 hv4 hb4' hl4 hco4 hd4 hlt4 hce4 _ (by dsimp only; unfold coneValidTop; split_ifs <;> omega) (Or.inl le_rfl) _ hpo4
  obtain ⟨u6, st_6, cy_6, v6, B6, c_6, hp6, h28_6, h29_6, h30_6, hr6, hv6, hb6', hl6, hco6, hd6, hlt6, hpo6, hsp6, hN6, hce6, hslt6, hst_6, hcy_6⟩ :=
    w14_stage_at _ basis hw hk_pos hkp hp hinput (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (hbase_lt _ (by unfold w14OffEntryLoop; decide))
      hsl6 htramp hnest hunpkR hpackR hsvp hhkz htop hlib hslAll.slEuclid B5 v5 u5 (by simpa only [Nat.add_assoc] using hp5) h28_5 h29_5 h30_5
      ((hslt5 2 (by simp)).trans ((hslt4 2 (by simp)).trans ((hslt3 2 (by simp)).trans ((hslt2 2 (by simp)).trans ((hslt1 2 (by simp)).trans ((hslt0 2 (by simp)).trans hsH_s2)))))) hN5 hsp5 hr5 hv5 hb5' hl5 hco5 hd5 hlt5 hce5 _ (by dsimp only; unfold coneValidTop; split_ifs <;> omega) (Or.inl le_rfl) _ hpo5
  obtain ⟨u7, st_7, cy_7, v7, B7, c_7, hp7, h28_7, h29_7, h30_7, hr7, hv7, hb7', hl7, hco7, hd7, hlt7, hpo7, hsp7, hN7, hce7, hslt7, hst_7, hcy_7⟩ :=
    w14_stage_at _ basis hw hk_pos hkp hp hinput (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (hbase_lt _ (by unfold w14OffEntryLoop; decide))
      hsl7 htramp hnest hunpkR hpackR hsvp hhkz htop hlib hslAll.slEuclid B6 v6 u6 (by simpa only [Nat.add_assoc] using hp6) h28_6 h29_6 h30_6
      ((hslt6 2 (by simp)).trans ((hslt5 2 (by simp)).trans ((hslt4 2 (by simp)).trans ((hslt3 2 (by simp)).trans ((hslt2 2 (by simp)).trans ((hslt1 2 (by simp)).trans ((hslt0 2 (by simp)).trans hsH_s2))))))) hN6 hsp6 hr6 hv6 hb6' hl6 hco6 hd6 hlt6 hce6 _ (by dsimp only; unfold coneValidTop; split_ifs <;> omega) (Or.inl le_rfl) _ hpo6
  obtain ⟨u8, st_8, cy_8, v8, B8, c_8, hp8, h28_8, h29_8, h30_8, hr8, hv8, hb8', hl8, hco8, hd8, hlt8, hpo8, hsp8, hN8, hce8, hslt8, hst_8, hcy_8⟩ :=
    w14_stage_at _ basis hw hk_pos hkp hp hinput (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (hbase_lt _ (by unfold w14OffEntryLoop; decide))
      hsl8 htramp hnest hunpkR hpackR hsvp hhkz htop hlib hslAll.slEuclid B7 v7 u7 (by simpa only [Nat.add_assoc] using hp7) h28_7 h29_7 h30_7
      ((hslt7 2 (by simp)).trans ((hslt6 2 (by simp)).trans ((hslt5 2 (by simp)).trans ((hslt4 2 (by simp)).trans ((hslt3 2 (by simp)).trans ((hslt2 2 (by simp)).trans ((hslt1 2 (by simp)).trans ((hslt0 2 (by simp)).trans hsH_s2)))))))) hN7 hsp7 hr7 hv7 hb7' hl7 hco7 hd7 hlt7 hce7 _ (by dsimp only; unfold coneValidTop; split_ifs <;> omega) (Or.inl le_rfl) _ hpo7
  obtain ⟨u9, st_9, cy_9, valsOut, stOut, c_9, hp9, h28_9, h29_9, h30_9, hr9, hv9, hb9', hl9, hco9, hd9, hlt9, hpo9, hsp9, hN9, hce9, hslt9, hst_9, hcy_9⟩ :=
    w14_stage_at _ basis hw hk_pos hkp hp hinput (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (hbase_lt _ (by unfold w14OffEntryLoop; decide))
      hsl9 htramp hnest hunpkR hpackR hsvp hhkz htop hlib hslAll.slEuclid B8 v8 u8 (by simpa only [Nat.add_assoc] using hp8) h28_8 h29_8 h30_8
      ((hslt8 2 (by simp)).trans ((hslt7 2 (by simp)).trans ((hslt6 2 (by simp)).trans ((hslt5 2 (by simp)).trans ((hslt4 2 (by simp)).trans ((hslt3 2 (by simp)).trans ((hslt2 2 (by simp)).trans ((hslt1 2 (by simp)).trans ((hslt0 2 (by simp)).trans hsH_s2))))))))) hN8 hsp8 hr8 hv8 hb8' hl8 hco8 hd8 hlt8 hce8 _ (by dsimp only; unfold coneValidTop; split_ifs <;> omega) (Or.inl le_rfl) _ hpo8
  -- 7. Exit (`w14ExitCode`: `x21 := 0`, `JAL x0, 2990`) + `w6_exit_output_at` (`2990 → .success`)!
  have hp9' : u9.pc = pcAt (w14EntryBase cfg1 + (w14OffEntryLoop + 146 + 32 * w14SchedOpt.length)) := by
    rw [hp9]; congr 1
  have hexit_lt : w14EntryBase cfg1 + (w14OffEntryLoop + 146 + 32 * w14SchedOpt.length) + 1 < 2 ^ 18 := by
    have h1 := hs.entry_lt_2p20
    have h2 : w14EntryBase cfg1 = w14EntryBase w14Cfg1024 := rfl
    have h3 : w14SchedOpt.length = 10 := rfl
    have h4 : w14OffEntryLoop = 3641 := rfl
    omega
  obtain ⟨sEx, cEx, hsEx_pc, hsEx_21, hsEx_mem, hsEx_reg⟩ :=
    w14_exit_at (maxDim := 1024) (S := S) (a := W14_GAMMA_NUM) (b := W14_GAMMA_DEN) (p := p) (k := k) hexit_lt hexit hp9'
  have hs9_s1 : u9.getMem (slotAddress heap1 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
    (hslt9 1 (by simp)).trans ((hslt8 1 (by simp)).trans ((hslt7 1 (by simp)).trans ((hslt6 1 (by simp)).trans ((hslt5 1 (by simp)).trans ((hslt4 1 (by simp)).trans ((hslt3 1 (by simp)).trans ((hslt2 1 (by simp)).trans ((hslt1 1 (by simp)).trans ((hslt0 1 (by simp)).trans hsH_s1)))))))))
  have hs9_s2 : u9.getMem (slotAddress heap1 2) = BitVec.ofNat 64 k :=
    (hslt9 2 (by simp)).trans ((hslt8 2 (by simp)).trans ((hslt7 2 (by simp)).trans ((hslt6 2 (by simp)).trans ((hslt5 2 (by simp)).trans ((hslt4 2 (by simp)).trans ((hslt3 2 (by simp)).trans ((hslt2 2 (by simp)).trans ((hslt1 2 (by simp)).trans ((hslt0 2 (by simp)).trans hsH_s2)))))))))
  obtain ⟨last, stOut_e, cyOut_e, hstOut, hcyOut, hrunOut, hwritten⟩ :=
    w6_exit_output_at hs hw.hoff0 hkp hp sEx valsOut hsEx_pc hsEx_21
      ((hsEx_reg .x29 (by decide)).trans h29_9) ((hsEx_reg .x30 (by decide)).trans h30_9)
      (by unfold MachineState.getMem; rw [hsEx_mem]; exact hs9_s1)
      (by unfold MachineState.getMem; rw [hsEx_mem]; exact hs9_s2)
      (realizes_of_memory hr9 hsEx_mem)
  -- 8. Hermite quality on row 0 via `W14HermiteDim1024.w14_hermite_dim1024_all_k`!
  have hshort_row0 : HermiteShortVector W14_GAMMA_NUM W14_GAMMA_DEN basis (fun i => (stOut.b.row ⟨0, hk_pos⟩)[i]) := by
    by_cases hk2 : 2 ≤ k
    · have hpot_fin := w14E_hpot_fin hk2 hk1024 (hpo9 hk2 1 (by dsimp only; unfold coneValidTop; split_ifs <;> omega))
      exact w6_row0_hermite_ge2 hk2 (by unfold W14_GAMMA_DEN; decide) basis hinput.1 stOut hb9' hd9 hlt9
        hpot_fin (w14_hermite_dim1024_all_k k hk2 hk1024)
    · exact w6_row0_hermite_one (by omega) (by unfold W14_GAMMA_DEN; decide) (by unfold W14_GAMMA_NUM W14_GAMMA_DEN; decide)
        basis hinput.1 stOut hb9' hd9 hlt9
  have hrow0_eq : (fun i : Fin k => valsOut (CellStaging64.basis 0 i.val)) =
      (fun i : Fin k => (stOut.b.row ⟨0, hk_pos⟩)[i]) := by
    funext i; exact hv9.basis ⟨0, hk_pos⟩ i
  have hshort_vals : HermiteShortVector W14_GAMMA_NUM W14_GAMMA_DEN basis (fun i => valsOut (CellStaging64.basis 0 i.val)) :=
    hrow0_eq.symm ▸ hshort_row0
  -- 9. Total steps & cycles ≤ `w14TotalCycles w14SchedOpt k ≤ w14TotalCycles w14SchedOpt 1024 ≤ W`!
  have hout_limbs : outputLimbs p W14_GAMMA_NUM W14_GAMMA_DEN ≤ 9 := (w14_outputLimbs_mono_p hp).trans hs.outLimbs_le
  have hstOut_le : stOut_e ≤ 1024 * (46 + 16 * 9) + 9 := by
    have h1 := Nat.mul_le_mul hk1024 (Nat.add_le_add_left (Nat.mul_le_mul_left 16 hout_limbs) 41); omega
  have hcyOut_le : cyOut_e ≤ 1024 * (46 + 16 * 9) + 9 := by
    have h1 := Nat.mul_le_mul hk1024 (Nat.add_le_add_left (Nat.mul_le_mul_left 16 hout_limbs) 46); omega
  have hstages_sum : st_0 + st_1 + st_2 + st_3 + st_4 + st_5 + st_6 + st_7 + st_8 + st_9 ≤
      w14StagesCycles k w14SchedOpt :=
    w14E_sum10 (f := w14StageCycles k) hst_0 hst_1 hst_2 hst_3 hst_4 hst_5 hst_6 hst_7 hst_8 hst_9
  have hstages_cy : cy_0 + cy_1 + cy_2 + cy_3 + cy_4 + cy_5 + cy_6 + cy_7 + cy_8 + cy_9 ≤
      w14StagesCycles k w14SchedOpt :=
    w14E_sum10 (f := w14StageCycles k) hcy_0 hcy_1 hcy_2 hcy_3 hcy_4 hcy_5 hcy_6 hcy_7 hcy_8 hcy_9
  have hmono_cyc : w14TotalCycles w14SchedOpt k ≤ W := (w14TotalCycles_mono_k hk1024).trans hW_ge
  have hbeta_eq : cfg1.beta = 172 := rfl
  have htot_st : st1 + 7 + 12 * cfg1.beta + 1 + 2 + (st_0 + st_1 + st_2 + st_3 + st_4 + st_5 + st_6 + st_7 + st_8 + st_9) + 2 + stOut_e ≤ W := by
    rw [hbeta_eq]; exact w14_total_cy_le hst1 hstages_sum hstOut_le w14_coreExact_le hmono_cyc
  have htot_cy : cy1 + 7 + 12 * cfg1.beta + 1 + 2 + (cy_0 + cy_1 + cy_2 + cy_3 + cy_4 + cy_5 + cy_6 + cy_7 + cy_8 + cy_9) + 2 + cyOut_e ≤ W := by
    rw [hbeta_eq]; exact w14_total_cy_le hcy1 hstages_cy hcyOut_le w14_coreExact_le hmono_cyc
  -- 10. Chain full trace & decode output!
  have cStages := (((((((((c_0.trans c_1).trans c_2).trans c_3).trans c_4).trans c_5).trans c_6).trans c_7).trans c_8).trans c_9)
  have cAll := ((((((c1.trans c2).trans c3).trans cTr).trans cH).trans cStages).trans cEx)
  let stAll := st1 + 7 + 12 * cfg1.beta + 1 + 2 + (st_0 + st_1 + st_2 + st_3 + st_4 + st_5 + st_6 + st_7 + st_8 + st_9) + 2
  let cyAll := cy1 + 7 + 12 * cfg1.beta + 1 + 2 + (cy_0 + cy_1 + cy_2 + cy_3 + cy_4 + cy_5 + cy_6 + cy_7 + cy_8 + cy_9) + 2
  let extra := W - (stAll + stOut_e)
  have hfuel : W = stAll + (stOut_e + extra) := by
    dsimp only [extra]; rw [← Nat.add_assoc]; exact (Nat.add_sub_of_le htot_st).symm
  have hexec : execute (w6Image cfg1) W (riscvDimensionInitial p (w6Image cfg1) basis S W14_GAMMA_NUM W14_GAMMA_DEN)
      (some (w6ExtRegs cfg1 p k S W14_GAMMA_NUM W14_GAMMA_DEN)) =
      { exit := .success, state := last, cycles := cyAll + cyOut_e } := by
    rw [hfuel, cAll (stOut_e + extra), hrunOut extra]
    simp only [Execution.charge, cyAll, Nat.add_assoc]
    rfl
  have hdec : riscvDimensionOutput p k W14_GAMMA_NUM W14_GAMMA_DEN last =
      (fun i => valsOut (CellStaging64.basis 0 i.val)) := by
    funext i
    have hrt := hermite_output_roundTrip hk_pos hkp hp (by unfold W14_GAMMA_DEN; decide) hinput hshort_vals.2.2 i
    refine Eq.trans ?_ hrt
    apply CellIo64.decode_congr
    intro j hj
    exact hwritten i ⟨j, hj⟩
  dsimp only
  rw [w6ExtRegs_zero cfg1 hw.hoff0] at hexec
  rw [hexec, hdec]
  exact ⟨rfl, hshort_vals, htot_cy⟩

#print axioms w14_prefix_certificate

end HermiteSVP.W14.Entry

