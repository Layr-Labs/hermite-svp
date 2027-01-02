import Submission.W6.W14DualExecNested
import Submission.W6.W14DualExecMath
import Submission.W6.W13PLZDualPrimal

/-!
# Wave-14 `fn_dual_svp_modeB` Execution Proof — Part A: Stages 1–3 (`0..216`) (`W14DualExecSvpA`)

Certifies Stages 1–3 of `w14DualSvpModeBCode` (`0..216`) on host `w6Image cfg1`:
1. **`w14_cellBareissCfg_ok`:** Discharges `CellBareissCfg.Ok` directly from host `Realizes`,
   `Controller64.NativeView`, `TargetBounds.Boundary`, `PrefixSizeReduced st0.b (pos + q)`,
   and `∀ j < n, caBSq st0 0 j ≤ 2^{1020}` (`W14_P_WORDS = 5`, `W14_L_D = 24`, `W14_L_IN = 17569`).
2. **`w14_dual_svp_stage1_at` (`0..58` → `59` or `343`):**
   - Executes `cellLayout64ToCholesky_spec` (`0..49`) and `w14StrimScan_spec` (`50..54`),
   - Stores `CTRL_DP_SSTART := s_trim`, `CTRL_DP_KP := q - s_trim`, and branches `k' < 2 → 343`,
   - Preserves host `CellLayout64` `[heap1, w6Base1)` bit-for-bit (`MemOnlyIn` on `compArena` + 3 ctrl slots).
3. **`w14_modeB_perturbation_bounds`:** Pure-math Mode B perturbation certificate for `2 ≤ k' ≤ q ≤ 64`,
   proving `CompRoundFit`, `Z'.det ≠ 0`, `∀ i j, |Z' i j| < 2^56`, `‖action E_fp‖ ≤ 2^{-73}`,
   `‖action F_eff‖ ≤ 2^{-31}`, and `((1 + η_tot)/(1 - η_tot))^2 * (1 + 1/16384) ≤ exp(4096 / D24)`.
4. **`w14_dual_svp_stage2_at` (`59..189` → `190`):**
   Chains `dualReverseW_spec` → `dualWtuSolve_matrix_spec` → `dualFindExtremum_spec` →
   `dualScalePrep_spec` → `dualPrepULo_spec` → `compRoundTri_matrix_spec` → `formatYukonInput_spec`,
   producing `Z'` in `ca_Z_prime` and `ca_yukon_in` and `U` in `ca_U_h16`.
5. **`w14_dual_svp_stage3_at` (`190..194` → `217`):**
   Restores `(x28 = w6Base1, x29 = heap1, x10 = k')`, invokes **`w14_inplace_nested_at`** (zero-`heap2`
   in-place nested primal solver on host `heap1`), and jumps `194 → 217` with `v = Z' *ᵥ z` in
   `ca_yukon_out`, `(1 + 1/16384)`-SVP guarantee, restored host `Realizes`/`NativeView`/`Constants`,
   `W14ExtraPreservedCore`, and 5-range `compArena` preservation.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096

namespace HermiteSVP.W14.DualExecSvpA

open scoped BigOperators
open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll CellLayout64 CellHeap64 CellControl64 CellStaging64 CellPlan64 LLLBounds StraightExecution
open ControlLoop64 (Cps)
open HermiteSVP.Bkz.Transport
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase HermiteSVP.W6.ExecPrep HermiteSVP.W6.ExecCell
open HermiteSVP.W6.CellSafety HermiteSVP.W6.CoroutineA HermiteSVP.W6.CoroutineB
open HermiteSVP.W6.Entry HermiteSVP.W6.MathElem HermiteSVP.W6.MathBase
open HermiteSVP.W14.DualLayout HermiteSVP.W14.DualProgram HermiteSVP.W14.DualExecLeaves
open HermiteSVP.W14.DualExecRows HermiteSVP.W14.DualExecNested HermiteSVP.W14.DualExecMath
open HermiteSVP.W14.DualPrimal
open Compressor.Primal hiding action Space Square
open Compressor.Common Compressor.Adapters Compressor.Dual Matrix

private theorem w14_action_add {k : ℕ} (A B : Square k) :
    action (A + B) = action A + action B := by
  ext x i; simp [action_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private theorem w14_action_mul {k : ℕ} (A B : Square k) :
    action (A * B) = (action A).comp (action B) :=
  ContinuousLinearMap.ext (fun x => action_mul_apply A B x)

private theorem w14_round_le {P : Nat} {r : ℕ} {num B : ℝ} (hsc : (0 : ℝ) < (2 : ℝ) ^ (64 * P))
    (hub : (r : ℝ) / (2 : ℝ) ^ (64 * P) - num ≤ 1 / (2 * (2 : ℝ) ^ (64 * P))) (hnum : num ≤ B) :
    (r : ℝ) ≤ (B + 1 / (2 * (2 : ℝ) ^ (64 * P))) * (2 : ℝ) ^ (64 * P) := by
  have h : (r : ℝ) / (2 : ℝ) ^ (64 * P) ≤ B + 1 / (2 * (2 : ℝ) ^ (64 * P)) := by linarith
  calc (r : ℝ) = (r : ℝ) / (2 : ℝ) ^ (64 * P) * (2 : ℝ) ^ (64 * P) := (div_mul_cancel₀ _ hsc.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h hsc.le

private theorem w14_idx_bnd {i j k' l L : ℕ} (hi : i < k') (hj : j < k') (hk : k' ≤ 64) (hl : l < L) :
    (i * k' + j) * L + l < 64 * 64 * L := by
  have h1 : i * k' + j < k' * k' := by
    calc i * k' + j < i * k' + k' := by omega
      _ = (i + 1) * k' := by ring
      _ ≤ k' * k' := Nat.mul_le_mul_right k' hi
  have h2 : k' * k' ≤ 64 * 64 := Nat.mul_le_mul hk hk
  have h3 : (i * k' + j + 1) * L ≤ 64 * 64 * L := Nat.mul_le_mul_right L (by omega)
  have h4 : (i * k' + j + 1) * L = (i * k' + j) * L + L := by ring
  omega

private theorem w14_flat_lt {i j k : ℕ} (hi : i < k) (hj : j < k) : i * k + j < k * k := by
  calc i * k + j < i * k + k := by omega
    _ = (i + 1) * k := by ring
    _ ≤ k * k := Nat.mul_le_mul_right k hi

private theorem w14A_halfWordsFor_colUpper_le {k' : Nat} (hk : k' ≤ W14_MAX_Q) :
    Compressor.Dual.halfWordsFor (Compressor.Dual.colUpperCount k') ≤ 4584 := by
  have h1 : Compressor.Dual.colUpperCount k' ≤ Compressor.Dual.colUpperCount W14_MAX_Q :=
    Compressor.Dual.colUpperCount_mono hk
  have h2 : Compressor.Dual.colUpperCount W14_MAX_Q = 16110 := by decide
  unfold Compressor.Dual.halfWordsFor
  omega

private theorem w14A_jalAbs_pc_eq {cur target : Nat} (hcur : cur ≤ 100000) (htgt : target ≤ 100000) :
    pcAt cur + signExtend21 (relJalOff cur target) = pcAt target := by
  have h1 := pcAt_add_signExtend21_rel (base := 0) (fromIdx := cur) (toIdx := target) (by omega) (by omega)
  simpa only [Nat.zero_add] using h1

theorem signExtend12_ofNat_lt {x : Nat} (hx : x < 2048) :
    signExtend12 (BitVec.ofNat 12 x) = BitVec.ofNat 64 x := by
  simpa only [BitVec.zero_add, Nat.zero_add] using bv64_add_sext12_nat (a := 0) hx

/-! ## Section 0: Reusable BitVec Constant-Load & Fetch Helpers for `w14DualSvpModeBCode` -/

theorem svp_pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

theorem svp_pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

theorem svp_lui_add {base x : Nat} (imm : Nat) (himm : imm < 2 ^ 19)
    (hsum : x = base + 4096 * imm) :
    BitVec.ofNat 64 base + (((BitVec.ofNat 20 imm).zeroExtend 32 <<< 12).signExtend 64) = BitVec.ofNat 64 x := by
  have hse : (((BitVec.ofNat 20 imm).zeroExtend 32 <<< 12).signExtend 64) = BitVec.ofNat 64 (4096 * imm) := by
    have hsh : ((BitVec.ofNat 20 imm).zeroExtend 32 <<< 12) = BitVec.ofNat 32 (4096 * imm) := by
      apply BitVec.eq_of_toNat_eq
      unfold BitVec.zeroExtend
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; ring
    have h32 : 4096 * imm < 2 ^ 32 := by omega
    have h64 : 4096 * imm < 2 ^ 64 := by omega
    have hmsb : (BitVec.ofNat 32 (4096 * imm)).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32]; omega
    rw [hsh, BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32,
      Nat.mod_eq_of_lt h64]
  rw [hse, bv64_add, hsum]

theorem svp_const_w6Extra :
    (((BitVec.ofNat 20 10412).zeroExtend 32 <<< 12).signExtend 64) + signExtend12 (BitVec.ofInt 12 (-1352)) =
      BitVec.ofNat 64 (W6_EXTRA_BYTES + CA_GUARD_BYTES) := by decide

theorem svp_const_L_in :
    (((BitVec.ofNat 20 4).zeroExtend 32 <<< 12).signExtend 64) + signExtend12 (1185 : BitVec 12) =
      BitVec.ofNat 64 W14_L_IN := by decide

theorem svp_const_detStride :
    (((BitVec.ofNat 20 69).zeroExtend 32 <<< 12).signExtend 64) + signExtend12 (BitVec.ofInt 12 (-1512)) =
      BitVec.ofNat 64 Kind.determinant.stride := by decide

theorem svp_const_nuOff :
    (((BitVec.ofNat 20 148608).zeroExtend 32 <<< 12).signExtend 64) + signExtend12 (672 : BitVec 12) =
      BitVec.ofNat 64 (Kind.nu.base + 16) := by decide

theorem svp_const_detOff :
    ((((((signExtend12 (34 : BitVec 12) <<< (11#6).toNat) ||| signExtend12 (791 : BitVec 12)) <<< (11#6).toNat) |||
        signExtend12 (512 : BitVec 12)) <<< (11#6).toNat)) =
      BitVec.ofNat 64 (Kind.determinant.base + 16) := by decide

theorem svp_const_H_val :
    ((((((((((signExtend12 (1 : BitVec 12) <<< (11#6).toNat) ||| signExtend12 (2047 : BitVec 12)) <<< (11#6).toNat) |||
        signExtend12 (2047 : BitVec 12)) <<< (11#6).toNat) ||| signExtend12 (2047 : BitVec 12)) <<< (11#6).toNat) |||
        signExtend12 (2047 : BitVec 12)) <<< (11#6).toNat) ||| signExtend12 (2047 : BitVec 12)) =
      BitVec.ofNat 64 W14_H_MAG := by decide

theorem svp_const_w6BaseOff :
    ((((((signExtend12 (34 : BitVec 12) <<< (11#6).toNat) ||| signExtend12 (1209 : BitVec 12)) <<< (11#6).toNat) |||
        signExtend12 (1792 : BitVec 12)) <<< (11#6).toNat) ||| signExtend12 (80 : BitVec 12)) =
      BitVec.ofNat 64 W6_BASE_OFF := by decide

theorem svp_const_compArenaBytes :
    (((BitVec.ofNat 20 22528).zeroExtend 32 <<< 12).signExtend 64) = BitVec.ofNat 64 COMP_ARENA_BYTES := by decide

/-- Extract a single instruction from `w14DualSvpModeBCode_p0` inside `w14DualSvpModeBCode`. -/
theorem w14DualSvp_get_p0 (entryBase idx : Nat) (h : idx < 216) :
    (w14DualSvpModeBCode entryBase)[idx]'(by rw [w14DualSvpModeBCode_length]; omega) =
      (w14DualSvpModeBCode entryBase)[idx]'(by rw [w14DualSvpModeBCode_length]; omega) := rfl

theorem fetch_svp_p0 {img : Image} {entryBase idx : Nat} {s : State}
    (hsl : SliceAt img (entryBase + w14OffDualSvp) (w14DualSvpModeBCode entryBase))
    (hidx : idx < 216) (hpc : s.pc = pcAt (entryBase + w14OffDualSvp + idx)) :
    fetch img s = some ((w14DualSvpModeBCode entryBase)[idx]'(by rw [w14DualSvpModeBCode_length]; omega)) :=
  fetch_of_slice hsl (k := idx) (by rw [w14DualSvpModeBCode_length]; omega) hpc

theorem svp_p0_idx_eq (entryBase idx : Nat) (h : idx < 216) :
    (w14DualSvpModeBCode entryBase)[idx]'(by rw [w14DualSvpModeBCode_length]; omega) =
      (w14DualSvpModeBCode 0)[idx]'(by rw [w14DualSvpModeBCode_length]; omega) := by
  unfold w14DualSvpModeBCode
  simp only [List.append_assoc]
  rw [List.getElem_append_left (by change idx < 216; exact h),
      List.getElem_append_left (by change idx < 216; exact h)]

theorem svp_216_eq (entryBase : Nat) :
    (w14DualSvpModeBCode entryBase)[216]'(by rw [w14DualSvpModeBCode_length]; decide) =
      w14JalAbs .x0 (entryBase + 3249) 0 := by
  unfold w14DualSvpModeBCode
  simp only [List.append_assoc]
  rw [List.getElem_append_right (by change 216 ≤ 216; omega)]
  rfl

/-- Helper: step through a `LUI rd imm` + `ADD rd' base rd` pair loading `base + 4096 * imm`. -/
private theorem step_lui_add_ex {regs : MemoryRegions} {img : Image} {pc : Nat}
    {s : State} {rTmp rBase rDst : Reg} {baseVal imm : Nat}
    (hf0 : fetch img s = some (.base (.LUI rTmp (BitVec.ofNat 20 imm))))
    (hf1 : ∀ s' : State, s'.pc = pcAt (pc + 1) → fetch img s' = some (.base (.ADD rDst rBase rTmp)))
    (hpc : s.pc = pcAt pc) (hTmp : rTmp ≠ .x0) (hDst : rDst ≠ .x0) (hNe : rBase ≠ rTmp)
    (hBase : s.getReg rBase = BitVec.ofNat 64 baseVal) (himm : imm < 2 ^ 19) :
    ∃ s' : State, GuardedRuns regs img s s' 2 2 ∧
      s'.pc = pcAt (pc + 2) ∧ s'.mem = s.mem ∧
      s'.getReg rDst = BitVec.ofNat 64 (baseVal + 4096 * imm) ∧
      (∀ r, r ≠ rTmp → r ≠ rDst → s'.getReg r = s.getReg r) := by
  obtain ⟨s1, r1, hp1, hm1, ht1, hr1⟩ := step_lui_ex (regions := regs) hf0 hpc hTmp
  obtain ⟨s2, r2, hp2, hm2, hd2, hr2⟩ := step_add_ex (regions := regs) (hf1 s1 hp1) hp1 hDst
  refine ⟨s2, r1.thenDo r2, by simpa only [Nat.add_assoc] using hp2, hm2.trans hm1, ?_,
    fun r h1 h2 => (hr2 r h2).trans (hr1 r h1)⟩
  rw [hd2, hr1 rBase hNe, hBase, ht1]
  exact svp_lui_add imm himm rfl

/-- Helper: store a `Nat` immediate via `ADDI rTmp x0 imm` + `SD rBase rTmp off`. -/
private theorem step_li_sd_ex {regs : MemoryRegions} {img : Image} {pc basePtr off idx imm : Nat}
    {s : State} {rTmp rBase : Reg} {nWords : Nat}
    (hf0 : fetch img s = some (.base (.ADDI rTmp .x0 (BitVec.ofNat 12 imm))))
    (hf1 : ∀ s' : State, s'.pc = pcAt (pc + 1) → fetch img s' = some (.base (.SD rBase rTmp (BitVec.ofNat 12 off))))
    (hpc : s.pc = pcAt pc) (hTmp : rTmp ≠ .x0) (hNe : rBase ≠ rTmp)
    (hbuf : BufOk regs img basePtr nWords true) (hidx : idx < nWords)
    (hoff : off = 8 * idx) (hoff_lt : off < 2048) (himm : imm < 2048)
    (hBase : s.getReg rBase = BitVec.ofNat 64 basePtr) :
    ∃ s' : State, GuardedRuns regs img s s' 2 2 ∧
      s'.pc = pcAt (pc + 2) ∧
      rdW s' (basePtr + 8 * idx) = BitVec.ofNat 64 imm ∧
      (∀ a, a < 2 ^ 64 → a ≠ basePtr + 8 * idx → rdW s' a = rdW s a) ∧
      (∀ r, r ≠ rTmp → s'.getReg r = s.getReg r) := by
  obtain ⟨s1, r1, hp1, hm1, ht1, hr1⟩ := step_li12_ex (regions := regs) hf0 hpc hTmp
  have ht1' : s1.getReg rTmp = BitVec.ofNat 64 imm := by
    rw [ht1]; exact signExtend12_ofNat_lt himm
  have haddr : s1.getReg rBase + signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 (basePtr + 8 * idx) := by
    rw [hr1 rBase hNe, hBase, signExtend12_ofNat_lt hoff_lt, bv64_add, hoff]
  obtain ⟨s2, r2, hp2, hw2, hfr2, hr2⟩ := step_sd_buf_ex (regions := regs) (hf1 s1 hp1) hp1 hbuf hidx haddr
  refine ⟨s2, r1.thenDo r2, by simpa only [Nat.add_assoc] using hp2,
    by rw [hw2, ht1'],
    fun a ha hne => (hfr2 a ha hne).trans (by unfold rdW MachineState.getMem; rw [hm1]),
    fun r hr => (hr2 r).trans (hr1 r hr)⟩

/-- Helper: `LUI rTmp imm` + `ADD rVal rArena rTmp` + `SD rDesc rVal off` storing `arena + 4096 * imm`. -/
private theorem step_lui_add_sd_ex {regs : MemoryRegions} {img : Image} {pc arenaPtr descPtr off idx imm : Nat}
    {s : State} {rTmp rVal rArena rDesc : Reg} {nWords : Nat}
    (hf0 : fetch img s = some (.base (.LUI rTmp (BitVec.ofNat 20 imm))))
    (hf1 : ∀ s' : State, s'.pc = pcAt (pc + 1) → fetch img s' = some (.base (.ADD rVal rArena rTmp)))
    (hf2 : ∀ s' : State, s'.pc = pcAt (pc + 2) → fetch img s' = some (.base (.SD rDesc rVal (BitVec.ofNat 12 off))))
    (hpc : s.pc = pcAt pc) (hTmp : rTmp ≠ .x0) (hVal : rVal ≠ .x0)
    (hAT : rArena ≠ rTmp) (hDT : rDesc ≠ rTmp) (hDV : rDesc ≠ rVal)
    (hbuf : BufOk regs img descPtr nWords true) (hidx : idx < nWords)
    (hoff : off = 8 * idx) (hoff_lt : off < 2048) (himm : imm < 2 ^ 19)
    (hArena : s.getReg rArena = BitVec.ofNat 64 arenaPtr)
    (hDesc : s.getReg rDesc = BitVec.ofNat 64 descPtr) :
    ∃ s' : State, GuardedRuns regs img s s' 3 3 ∧
      s'.pc = pcAt (pc + 3) ∧
      rdW s' (descPtr + 8 * idx) = BitVec.ofNat 64 (arenaPtr + 4096 * imm) ∧
      (∀ a, a < 2 ^ 64 → a ≠ descPtr + 8 * idx → rdW s' a = rdW s a) ∧
      (∀ r, r ≠ rTmp → r ≠ rVal → s'.getReg r = s.getReg r) := by
  obtain ⟨s2, r12, hp2, hm2, hv2, hr12⟩ := step_lui_add_ex hf0 hf1 hpc hTmp hVal hAT hArena himm
  have haddr : s2.getReg rDesc + signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 (descPtr + 8 * idx) := by
    rw [hr12 rDesc hDT hDV, hDesc, signExtend12_ofNat_lt hoff_lt, bv64_add, hoff]
  obtain ⟨s3, r3, hp3, hw3, hfr3, hr3⟩ := step_sd_buf_ex (regions := regs) (hf2 s2 hp2) hp2 hbuf hidx haddr
  refine ⟨s3, r12.thenDo r3, by simpa only [Nat.add_assoc] using hp3,
    by rw [hw3, hv2],
    fun a ha hne => (hfr3 a ha hne).trans (by unfold rdW MachineState.getMem; rw [hm2]),
    fun r h1 h2 => (hr3 r).trans (hr12 r h1 h2)⟩

/-! ## Section 1: `w14_cellBareissCfg_ok` (Host `Realizes` + `Boundary` → `CellBareissCfg.Ok`) -/

/-- `Digit32CellBufOk` for any placed `determinant` cell `r ≤ 1024`. -/
theorem det_cellBufOk_of_scratch {p k S a b : Nat} {img : Image} {heap r : Nat}
    (hscr : w14TotalScratchBytes ≤ (dimensionRegions p k img S a b).scratch.2)
    (hheap : heap = riscvDimensionOutputBase p k + outputBytes p k a b)
    (hspace : heap + w14TotalScratchBytes ≤ 2 ^ 64) (hr : r ≤ 1024) :
    Digit32CellBufOk (dimensionRegions p k img S a b) img
      (heap + Kind.determinant.base + 16 + r * Kind.determinant.stride) Kind.determinant.capacity := by
  have h16 : 16 ≤ heap + Kind.determinant.base + 16 + r * Kind.determinant.stride := by omega
  have hbuf : BufOk (dimensionRegions p k img S a b) img
      (heap + Kind.determinant.base + r * Kind.determinant.stride) (2 + Kind.determinant.capacity) false := by
    rw [hheap]
    have heq : riscvDimensionOutputBase p k + outputBytes p k a b + Kind.determinant.base + r * Kind.determinant.stride =
        (riscvDimensionOutputBase p k + outputBytes p k a b) + (Kind.determinant.base + r * Kind.determinant.stride) := by omega
    rw [heq]
    refine w14_scratch_bufOk hscr ?_ ?_ (by rw [← hheap]; exact hspace)
    · have hb : Kind.determinant.base = 295376519152 := by decide
      have hs : Kind.determinant.stride = 281112 := by decide
      rw [hb, hs]; omega
    · have hb : Kind.determinant.base = 295376519152 := by decide
      have hs : Kind.determinant.stride = 281112 := by decide
      have hc : Kind.determinant.capacity = 35137 := by decide
      have htot := w14TotalScratchBytes_val
      rw [hb, hs, hc, htot]; omega
  have hsub_eq : (heap + Kind.determinant.base + 16 + r * Kind.determinant.stride) - 16 =
      heap + Kind.determinant.base + r * Kind.determinant.stride := by omega
  exact ⟨h16, by rw [hsub_eq]; exact hbuf⟩

/-- `Digit32CellBufOk` for any placed `nu` cell `(r, c)` (`r < 1024, c < 1024`). -/
theorem nu_cellBufOk_of_scratch {p k S a b : Nat} {img : Image} {heap r c : Nat}
    (hscr : w14TotalScratchBytes ≤ (dimensionRegions p k img S a b).scratch.2)
    (hheap : heap = riscvDimensionOutputBase p k + outputBytes p k a b)
    (hspace : heap + w14TotalScratchBytes ≤ 2 ^ 64) (hr : r < 1024) (hc : c < 1024) :
    Digit32CellBufOk (dimensionRegions p k img S a b) img
      (heap + Kind.nu.base + 16 + (r * 1024 + c) * Kind.nu.stride) Kind.nu.capacity := by
  have h16 : 16 ≤ heap + Kind.nu.base + 16 + (r * 1024 + c) * Kind.nu.stride := by omega
  have hbuf : BufOk (dimensionRegions p k img S a b) img
      (heap + Kind.nu.base + (r * 1024 + c) * Kind.nu.stride) (2 + Kind.nu.capacity) false := by
    rw [hheap]
    have heq : riscvDimensionOutputBase p k + outputBytes p k a b + Kind.nu.base + (r * 1024 + c) * Kind.nu.stride =
        (riscvDimensionOutputBase p k + outputBytes p k a b) + (Kind.nu.base + (r * 1024 + c) * Kind.nu.stride) := by omega
    rw [heq]
    refine w14_scratch_bufOk hscr ?_ ?_ (by rw [← hheap]; exact hspace)
    · have hb : Kind.nu.base = 608699024 := by decide
      have hs : Kind.nu.stride = 281112 := by decide
      rw [hb, hs]; omega
    · have hb : Kind.nu.base = 608699024 := by decide
      have hs : Kind.nu.stride = 281112 := by decide
      have hcp : Kind.nu.capacity = 35137 := by decide
      have htot := w14TotalScratchBytes_val
      rw [hb, hs, hcp, htot]; omega
  have hsub_eq : (heap + Kind.nu.base + 16 + (r * 1024 + c) * Kind.nu.stride) - 16 =
      heap + Kind.nu.base + (r * 1024 + c) * Kind.nu.stride := by omega
  exact ⟨h16, by rw [hsub_eq]; exact hbuf⟩

/-- General bridge: `Digit32Cell.Valid s (cell.pointer heap) cap` → `Compressor.Adapters.Digit32CellValid`
and identical integer value `cellIntVal s ptr = Digit32Cell.value s (cell.pointer heap)` for ANY placed cell! -/
theorem digit32CellValid_of_realizes_cell {s : State} {heap : Nat} {vals : Heap} {cell : Cell}
    (hreal : Realizes s heap vals) (hpl : cell.placed)
    (hspace : heap + CellLayout64.scratchBytes < 2 ^ 64) :
    let ptr := heap + cell.kind.base + 16 + cell.index * cell.kind.stride
    Digit32CellValid s ptr cell.kind.capacity ∧
    cellUsedLen s ptr ≤ cell.kind.capacity ∧
    cellIntVal s ptr = vals cell := by
  intro ptr
  have hcell := hreal cell hpl
  have hptr_eq : BitVec.ofNat 64 ptr = cell.pointer heap := by
    unfold ptr Cell.pointer Cell.offset; congr 1; ring
  have hlt_sc : cell.offset + 16 + 8 * cell.kind.capacity ≤ CellLayout64.scratchBytes := by
    have h1 := cell.bounds hpl
    unfold Cell.finish Kind.stride at h1
    omega
  have hptr64 : ptr + 8 * cell.kind.capacity < 2 ^ 64 := by
    have : ptr = heap + cell.offset + 16 := by unfold ptr Cell.offset; ring
    omega
  have hsub16 : BitVec.ofNat 64 ptr - 16 = BitVec.ofNat 64 (ptr - 16) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
    change (2 ^ 64 - 16 + ptr) % 2 ^ 64 = ptr - 16; omega
  have hsub8 : BitVec.ofNat 64 ptr - 8 = BitVec.ofNat 64 (ptr - 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
    change (2 ^ 64 - 8 + ptr) % 2 ^ 64 = ptr - 8; omega
  have hulen : cellUsedLen s ptr = Digit32Cell.usedLength s (cell.pointer heap) := by
    unfold cellUsedLen Digit32Cell.usedLength rdW; rw [← hptr_eq, hsub16]
  have hsgn : cellSignNeg s ptr = Digit32Cell.sign s (cell.pointer heap) := by
    unfold cellSignNeg Digit32Cell.sign rdW; rw [← hptr_eq, hsub8]; rfl
  have hread_len : ∀ (p : Word) m, (s.readWords p m).length = m := fun p m => by
    induction m generalizing p with
    | zero => rfl
    | succ m ih => simp [MachineState.readWords, ih]
  have hread_getW : ∀ m (p : Word) i (hi : i < m),
      (s.readWords p m)[i]'(by rw [hread_len]; exact hi) = s.getMem (p + BitVec.ofNat 64 (8 * i)) := by
    intro m; induction m with
    | zero => intro _ _ hi; omega
    | succ m ih =>
      intro p i hi
      cases i with
      | zero => simp [MachineState.readWords]
      | succ i' =>
        simp only [MachineState.readWords, List.getElem_cons_succ]
        rw [ih (p + 8) i' (by omega)]
        congr 1
        rw [BitVec.add_assoc, show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
        congr 1; congr 1; omega
  have hval_eq : ∀ m (p : Nat),
      Digit32.value (s.readWords (BitVec.ofNat 64 p) m) = digit32PrefixMag s p m := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro p
      have hadd8 : BitVec.ofNat 64 p + 8 = BitVec.ofNat 64 (p + 8) := by
        rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
      have hcons : s.readWords (BitVec.ofNat 64 p) (m + 1) =
          s.getMem (BitVec.ofNat 64 p) :: s.readWords (BitVec.ofNat 64 (p + 8)) m := by
        simp only [MachineState.readWords, hadd8]
      rw [hcons, show Digit32.value (s.getMem (BitVec.ofNat 64 p) :: s.readWords (BitVec.ofNat 64 (p + 8)) m) =
          (s.getMem (BitVec.ofNat 64 p)).toNat + 2 ^ 32 * Digit32.value (s.readWords (BitVec.ofNat 64 (p + 8)) m) from rfl,
          ih (p + 8)]
      unfold digit32PrefixMag
      rw [Finset.sum_range_succ', Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.mul_one,
          Finset.mul_sum, Nat.add_comm]
      have hrest : ∑ i ∈ Finset.range m, 2 ^ 32 * ((rdW s (p + 8 + 8 * i)).toNat * 2 ^ (32 * i)) =
          ∑ i ∈ Finset.range m, (rdW s (p + 8 * (i + 1))).toNat * 2 ^ (32 * (i + 1)) :=
        Finset.sum_congr rfl fun i _ => by
          rw [show p + 8 * (i + 1) = p + 8 + 8 * i by omega, show 32 * (i + 1) = 32 * i + 32 by omega, Nat.pow_add]
          ring
      have hfirst : (rdW s (p + 0)).toNat = (s.getMem (BitVec.ofNat 64 p)).toNat := by
        simp [rdW]
      rw [hrest, hfirst]
  have hv := hcell.1
  have hdv : Digit32CellValid s ptr cell.kind.capacity := by
    refine ⟨by omega, by rw [hulen]; exact hv.positive, by rw [hulen]; exact hv.fits, fun i hi => ?_, ?_⟩
    · rw [hulen] at hi
      have hmem : (s.readWords (cell.pointer heap) (Digit32Cell.usedLength s (cell.pointer heap)))[i]'(by rw [hread_len]; exact hi) ∈
          Digit32Cell.words s (cell.pointer heap) := List.getElem_mem _
      have hd := hv.digits _ hmem
      rw [hread_getW _ (cell.pointer heap) i hi, ← hptr_eq, ← BitVec.ofNat_add] at hd
      exact hd
    · have hs := hv.signBit
      rw [← hptr_eq, hsub8] at hs
      exact hs
  have hint : cellIntVal s ptr = vals cell := by
    rw [← hcell.2]
    unfold cellIntVal CellHeap64.value Digit32Cell.value
    rw [hsgn]
    have hmag : digit32Mag s ptr = Digit32.value (Digit32Cell.words s (cell.pointer heap)) := by
      unfold digit32Mag Digit32Cell.words
      rw [← hulen, ← hptr_eq, hval_eq]
    rw [hmag]
    rfl
  exact ⟨hdv, hdv.hlen_le, hint⟩

/-- **Host `CellBareissCfg.Ok` Discharge (`w14_cellBareissCfg_ok`):**
Discharges ALL 29 fields of `(w14CellBareissCfg heap1 pos q).Ok` directly from host `Realizes`,
`Controller64.NativeView`, `TargetBounds.Boundary`, `PrefixSizeReduced st0.b (pos + q)`, and
`∀ j < n, caBSq st0 0 j ≤ 2^{1020}`! -/
theorem w14_cellBareissCfg_ok {p k S a b n pos q : Nat} {img : Image}
    {st0 : Core.State n n} {vals0 : Heap} {s : State}
    (hscr : w14TotalScratchBytes ≤ (dimensionRegions p k img S a b).scratch.2)
    (hspace : riscvDimensionOutputBase p k + outputBytes p k a b + w14TotalScratchBytes ≤ 2 ^ 64)
    (hn : n ≤ 1024) (hq1 : 1 ≤ q) (hq : q ≤ W14_MAX_Q) (hposq : pos + q ≤ n)
    (hreal : Realizes s (riscvDimensionOutputBase p k + outputBytes p k a b) vals0)
    (hview : Controller64.NativeView (project vals0) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hred : PrefixSizeReduced st0.b (pos + q))
    (hceil : ∀ j < n, caBSq st0 0 j ≤ (2 : ℝ) ^ (1020 : Nat)) :
    let heap1 := riscvDimensionOutputBase p k + outputBytes p k a b
    let c := w14CellBareissCfg heap1 pos q
    c.Ok (dimensionRegions p k img S a b) img s ∧
    (∀ r (hr : r ≤ q), cellIntVal s (c.detPtr (pos + r)) = st0.d.get ⟨pos + r, by omega⟩) ∧
    (∀ i j (hj : j < i) (hi : i < q),
      cellIntVal s (c.nuPtr (pos + i) (pos + j)) = (st0.ν.getRow ⟨pos + i, by omega⟩).get ⟨pos + j, by omega⟩) := by
  intro heap1 c
  have hsp_sc : heap1 + CellLayout64.scratchBytes < 2 ^ 64 := by
    have h1 : CellLayout64.scratchBytes < w14TotalScratchBytes := by
      unfold w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF CA_BASE_OFF W6_BASE_OFF CA_GUARD_BYTES; decide
    omega
  have hdet_cell : ∀ r (hr : r ≤ q),
      Digit32CellValid s (c.detPtr (pos + r)) Kind.determinant.capacity ∧
      cellUsedLen s (c.detPtr (pos + r)) ≤ Kind.determinant.capacity ∧
      cellIntVal s (c.detPtr (pos + r)) = (st0.d.get ⟨pos + r, by omega⟩ : Int) := fun r hr => by
    have hpl : (Cell.mk .determinant (pos + r)).placed := by
      unfold Cell.placed Kind.count; dsimp only; omega
    have h := digit32CellValid_of_realizes_cell hreal hpl hsp_sc
    have hval : vals0 (Cell.mk .determinant (pos + r)) = (st0.d.get ⟨pos + r, by omega⟩ : Int) :=
      hview.determinant ⟨pos + r, by omega⟩
    exact ⟨h.1, h.2.1, h.2.2.trans hval⟩
  have hnu_cell : ∀ i j (hj : j < i) (hi : i < q),
      Digit32CellValid s (c.nuPtr (pos + i) (pos + j)) Kind.nu.capacity ∧
      cellUsedLen s (c.nuPtr (pos + i) (pos + j)) ≤ Kind.nu.capacity ∧
      cellIntVal s (c.nuPtr (pos + i) (pos + j)) = (st0.ν.getRow ⟨pos + i, by omega⟩).get ⟨pos + j, by omega⟩ := fun i j hj hi => by
    have hpl : (Cell.mk .nu ((pos + i) * 1024 + (pos + j))).placed := by
      unfold Cell.placed Kind.count; dsimp only; omega
    have h := digit32CellValid_of_realizes_cell hreal hpl hsp_sc
    have hval : vals0 (Cell.mk .nu ((pos + i) * 1024 + (pos + j))) =
        (st0.ν.getRow ⟨pos + i, by omega⟩).get ⟨pos + j, by omega⟩ := by
      have hv := hview.coefficient ⟨pos + i, by omega⟩ ⟨pos + j, by omega⟩ (by dsimp; omega)
      have e : (pos + i) * 1024 + (pos + j) = 1024 * (pos + i) + (pos + j) := by ring
      rw [e]; exact hv
    exact ⟨h.1, h.2.1, h.2.2.trans hval⟩
  -- Determinant upper bound `d[r] ≤ A^r ≤ 2^{1098 * 1024} < 2^{64 * 17569 - 1}`
  have hdet_pow : ∀ r (hr : r ≤ n), (st0.d.get ⟨r, by omega⟩ : Int) ≤ TargetBounds.A ^ r := by
    intro r; induction r with
    | zero =>
      intro _
      have h0 := hbdry.gram.first
      simp only [LLLBounds.dAt, show 0 < n + 1 by omega, ↓reduceDIte, LLLBounds.D] at h0
      rw [pow_zero]; exact le_of_eq h0
    | succ r' ih =>
      intro hr
      have hstep := hbdry.gram.growth r' (by omega)
      simp only [LLLBounds.dAt, show r' + 1 < n + 1 by omega, show r' < n + 1 by omega, ↓reduceDIte, LLLBounds.D] at hstep
      have hA_nn : (0 : Int) ≤ TargetBounds.A := by unfold TargetBounds.A; positivity
      calc (st0.d.get ⟨r' + 1, by omega⟩ : Int) ≤ TargetBounds.A * (st0.d.get ⟨r', by omega⟩ : Int) := hstep
        _ ≤ TargetBounds.A * TargetBounds.A ^ r' := mul_le_mul_of_nonneg_left (ih (by omega)) hA_nn
        _ = TargetBounds.A ^ (r' + 1) := by rw [pow_succ']
  have hA_lt_Lin : ∀ r (hr : r ≤ n), (st0.d.get ⟨r, by omega⟩ : Int) < (2 : Int) ^ (64 * W14_L_IN - 1) := fun r hr => by
    have h1 := hdet_pow r hr
    have hA_eq : TargetBounds.A = (2 : Int) ^ 1098 := rfl
    rw [hA_eq, ← pow_mul] at h1
    have hlt : (2 : Int) ^ (1098 * r) < (2 : Int) ^ (64 * W14_L_IN - 1) :=
      pow_lt_pow_right₀ (by norm_num) (by unfold W14_L_IN; omega)
    omega
  -- Size-reduction bound: `2 * |nu[pos+i, pos+j]| ≤ d[pos+j+1]`!
  have hnu_sr : ∀ i j (hj : j < i) (hi : i < q),
      2 * |(st0.ν.getRow ⟨pos + i, by omega⟩).get ⟨pos + j, by omega⟩| ≤ (st0.d.get ⟨pos + j + 1, by omega⟩ : Int) := fun i j hj hi => by
    have hsr := hred (pos + i) (pos + j) (by omega) (by omega) (by omega)
    have hmu := HexLLLTheory.lllState_ν_eq_coeffs st0 hbdry.valid (pos + i) (pos + j) (by omega) (by omega) (by omega)
    have hd_pos : (0 : Int) < (st0.d.get ⟨pos + j + 1, by omega⟩ : Int) := (hbdry.determinant ⟨pos + j + 1, by omega⟩).1
    have hd_posQ : (0 : Rat) < (st0.d.get ⟨pos + j + 1, by omega⟩ : Rat) := by exact_mod_cast hd_pos
    have hmu_eq : Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) ⟨pos + i, by omega⟩ ⟨pos + j, by omega⟩ =
        ((st0.ν.getRow ⟨pos + i, by omega⟩).get ⟨pos + j, by omega⟩ : Rat) / (st0.d.get ⟨pos + j + 1, by omega⟩ : Rat) := by
      rw [eq_div_iff hd_posQ.ne']
      exact (hmu.trans (mul_comm _ _)).symm
    rw [hmu_eq] at hsr
    have hsqQ : 4 * ((st0.ν.getRow ⟨pos + i, by omega⟩).get ⟨pos + j, by omega⟩ : Rat) ^ 2 ≤
        (st0.d.get ⟨pos + j + 1, by omega⟩ : Rat) ^ 2 := by
      have hden : (0 : Rat) < (st0.d.get ⟨pos + j + 1, by omega⟩ : Rat) ^ 2 := sq_pos_of_pos hd_posQ
      have h1 : (4 * ((st0.ν.getRow ⟨pos + i, by omega⟩).get ⟨pos + j, by omega⟩ : Rat) ^ 2) /
          ((st0.d.get ⟨pos + j + 1, by omega⟩ : Rat) ^ 2) ≤ 1 := by
        have hrew : 4 * (((st0.ν.getRow ⟨pos + i, by omega⟩).get ⟨pos + j, by omega⟩ : Rat) /
              (st0.d.get ⟨pos + j + 1, by omega⟩ : Rat)) *
            (((st0.ν.getRow ⟨pos + i, by omega⟩).get ⟨pos + j, by omega⟩ : Rat) /
              (st0.d.get ⟨pos + j + 1, by omega⟩ : Rat)) =
            (4 * ((st0.ν.getRow ⟨pos + i, by omega⟩).get ⟨pos + j, by omega⟩ : Rat) ^ 2) /
              ((st0.d.get ⟨pos + j + 1, by omega⟩ : Rat) ^ 2) := by ring
        rwa [← hrew]
      have h2 := (div_le_iff₀ hden).mp h1
      simpa only [one_mul] using h2
    have hsqZ : (2 * |(st0.ν.getRow ⟨pos + i, by omega⟩).get ⟨pos + j, by omega⟩|) ^ 2 ≤
        ((st0.d.get ⟨pos + j + 1, by omega⟩ : Int)) ^ 2 := by
      have h1 : 4 * ((st0.ν.getRow ⟨pos + i, by omega⟩).get ⟨pos + j, by omega⟩) ^ 2 ≤
          ((st0.d.get ⟨pos + j + 1, by omega⟩ : Int)) ^ 2 := by exact_mod_cast hsqQ
      rw [mul_pow, sq_abs]; exact h1
    by_contra hgt
    have hlt : (st0.d.get ⟨pos + j + 1, by omega⟩ : Int) < 2 * |(st0.ν.getRow ⟨pos + i, by omega⟩).get ⟨pos + j, by omega⟩| :=
      not_le.mp hgt
    have hsq_lt : ((st0.d.get ⟨pos + j + 1, by omega⟩ : Int)) ^ 2 <
        (2 * |(st0.ν.getRow ⟨pos + i, by omega⟩).get ⟨pos + j, by omega⟩|) ^ 2 := by
      rw [sq, sq]; exact mul_self_lt_mul_self hd_pos.le hlt
    exact not_le_of_gt hsq_lt hsqZ
  have hq180 : q ≤ 180 := hq
  have hqq : q * q ≤ 180 * 180 := Nat.mul_le_mul hq180 hq180
  have hscW : cellBareissScratchWords W14_L_IN W14_P_WORDS ≤ CA_COMP_SCR_WORDS := w14CellBareissScratch_le
  have hdet_lt_ca : ∀ r, r ≤ q → c.detPtr (pos + r) + 8 * Kind.determinant.capacity ≤ caPtr heap1 0 := fun r hr => by
    dsimp only [c, w14CellBareissCfg, CellBareissCfg.detPtr]; unfold caPtr
    have hca := ca_base_off_val
    have hb : Kind.determinant.base = 295376519152 := by decide
    have hs : Kind.determinant.stride = 281112 := by decide
    have hcp : Kind.determinant.capacity = 35137 := by decide
    rw [hca, hb, hs, hcp]; omega
  have hnu_lt_ca : ∀ i j, j < i → i < q → c.nuPtr (pos + i) (pos + j) + 8 * Kind.nu.capacity ≤ caPtr heap1 0 := fun i j hj hi => by
    dsimp only [c, w14CellBareissCfg, CellBareissCfg.nuPtr]; unfold caPtr W14_N_STRIDE
    have hca := ca_base_off_val
    have hb : Kind.nu.base = 608699024 := by decide
    have hs : Kind.nu.stride = 281112 := by decide
    have hcp : Kind.nu.capacity = 35137 := by decide
    rw [hca, hb, hs, hcp]; omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun r hr => det_cellBufOk_of_scratch hscr rfl hspace (by dsimp only [c, w14CellBareissCfg] at hr ⊢; omega),
    fun r hr => (hdet_cell r hr).1,
    fun r hr => (hdet_cell r hr).2.1.trans (by dsimp only [c, w14CellBareissCfg]; decide),
    fun r hr => by dsimp only [c, w14CellBareissCfg] at hr; change 0 < cellIntVal s (c.detPtr (pos + r)); rw [(hdet_cell r hr).2.2]; exact (hbdry.determinant ⟨pos + r, by omega⟩).1,
    fun r hr => by dsimp only [c, w14CellBareissCfg] at hr; change cellIntVal s (c.detPtr (pos + r)) < 2 ^ (64 * W14_L_IN - 1); rw [(hdet_cell r hr).2.2]; exact hA_lt_Lin (pos + r) (by omega),
    fun r hr => Or.inr (by have := hdet_lt_ca r hr; dsimp only [c, w14CellBareissCfg] at *; unfold caPtr CA_D_FP_OFF at *; omega),
    fun r hr => Or.inr (by have := hdet_lt_ca r hr; dsimp only [c, w14CellBareissCfg] at *; unfold caPtr CA_MU_FP_OFF at *; omega),
    fun r hr => Or.inr (by have := hdet_lt_ca r hr; dsimp only [c, w14CellBareissCfg] at *; unfold caPtr CA_COMP_SCR_OFF at *; omega),
    fun i j hj hi => nu_cellBufOk_of_scratch hscr rfl hspace (by dsimp only [c, w14CellBareissCfg] at hj hi ⊢; omega) (by dsimp only [c, w14CellBareissCfg] at hj hi ⊢; omega),
    fun i j hj hi => (hnu_cell i j hj hi).1,
    fun i j hj hi => (hnu_cell i j hj hi).2.1.trans (by dsimp only [c, w14CellBareissCfg]; decide),
    fun i j hj hi => by
      dsimp only [c, w14CellBareissCfg] at hj hi
      change -(2 : Int) ^ (64 * W14_L_IN - 1) ≤ cellIntVal s (c.nuPtr (pos + i) (pos + j))
      rw [(hnu_cell i j hj hi).2.2]
      have hsr := hnu_sr i j hj hi
      have hd := hA_lt_Lin (pos + j + 1) (by omega)
      have := neg_abs_le ((st0.ν.getRow ⟨pos + i, by omega⟩).get ⟨pos + j, by omega⟩)
      omega,
    fun i j hj hi => by
      dsimp only [c, w14CellBareissCfg] at hj hi
      change cellIntVal s (c.nuPtr (pos + i) (pos + j)) < (2 : Int) ^ (64 * W14_L_IN - 1)
      rw [(hnu_cell i j hj hi).2.2]
      have hsr := hnu_sr i j hj hi
      have hd := hA_lt_Lin (pos + j + 1) (by omega)
      have := le_abs_self ((st0.ν.getRow ⟨pos + i, by omega⟩).get ⟨pos + j, by omega⟩)
      omega,
    fun i j hj hi => Or.inr (by have := hnu_lt_ca i j hj hi; dsimp only [c, w14CellBareissCfg] at *; unfold caPtr CA_D_FP_OFF at *; omega),
    fun i j hj hi => Or.inr (by have := hnu_lt_ca i j hj hi; dsimp only [c, w14CellBareissCfg] at *; unfold caPtr CA_MU_FP_OFF at *; omega),
    fun i j hj hi => Or.inr (by have := hnu_lt_ca i j hj hi; dsimp only [c, w14CellBareissCfg] at *; unfold caPtr CA_COMP_SCR_OFF at *; omega),
    ?_, ?_⟩,
    fun r hr => (hdet_cell r hr).2.2,
    fun i j hj hi => (hnu_cell i j hj hi).2.2⟩
  · dsimp only [c, w14CellBareissCfg]; unfold W14_N_STRIDE; omega
  · dsimp only [c, w14CellBareissCfg]; decide
  · dsimp only [c, w14CellBareissCfg]; decide
  · dsimp only [c, w14CellBareissCfg]; decide
  · dsimp only [c, w14CellBareissCfg]; decide
  · dsimp only [c, w14CellBareissCfg]; decide
  · exact w14_arena_bufOk hscr (by decide) (by decide) hspace
  · exact w14_arena_bufOk hscr (by decide) (by dsimp only [c, w14CellBareissCfg]; unfold CA_D_FP_OFF W14_L_D COMP_ARENA_BYTES; omega) hspace
  · exact w14_arena_bufOk hscr (by decide) (by dsimp only [c, w14CellBareissCfg]; unfold CA_MU_FP_OFF W14_L_INV COMP_ARENA_BYTES; omega) hspace
  · exact w14_arena_bufOk hscr (by decide) (by dsimp only [c, w14CellBareissCfg]; unfold CA_COMP_SCR_OFF CA_COMP_SCR_WORDS COMP_ARENA_BYTES at *; omega) hspace
  · left; dsimp only [c, w14CellBareissCfg]; unfold caPtr CA_D_FP_OFF CA_MU_FP_OFF W14_L_D; omega
  · left; dsimp only [c, w14CellBareissCfg]; unfold caPtr CA_D_FP_OFF CA_COMP_SCR_OFF W14_L_D; omega
  · left; dsimp only [c, w14CellBareissCfg]; unfold caPtr CA_MU_FP_OFF CA_COMP_SCR_OFF W14_L_INV; omega
  · left; dsimp only [c, w14CellBareissCfg]; unfold caPtr CA_DESC_CB_OFF CA_D_FP_OFF; omega
  · left; dsimp only [c, w14CellBareissCfg]; unfold caPtr CA_DESC_CB_OFF CA_MU_FP_OFF; omega
  · left; dsimp only [c, w14CellBareissCfg]; unfold caPtr CA_DESC_CB_OFF CA_COMP_SCR_OFF; omega
  · -- `hfit_D`: `bareissRoundU 5 d[pos+i+1] d[pos+i] < 2^(64 * 24)`
    intro i hi
    dsimp only [c, w14CellBareissCfg] at hi
    change bareissRoundU W14_P_WORDS (cellIntVal s (c.detPtr (pos + i + 1))).natAbs (cellIntVal s (c.detPtr (pos + i))).natAbs < 2 ^ (64 * W14_L_D)
    rw [show c.detPtr (pos + i + 1) = c.detPtr (pos + (i + 1)) from by rw [Nat.add_assoc],
        (hdet_cell (i + 1) (by omega)).2.2, (hdet_cell i (by omega)).2.2]
    simp only [Int.natAbs_natCast]
    have hd0_pos : 0 < st0.d.get ⟨pos + i, by omega⟩ := by exact_mod_cast (hbdry.determinant ⟨pos + i, by omega⟩).1
    have hd1_pos : 0 < st0.d.get ⟨pos + i + 1, by omega⟩ := by exact_mod_cast (hbdry.determinant ⟨pos + i + 1, by omega⟩).1
    have hce := hceil (pos + i) (by omega)
    unfold caBSq at hce; rw [dif_pos (by omega)] at hce; simp only [Nat.zero_add] at hce
    have hratio : ((st0.d.get ⟨pos + i + 1, by omega⟩ : Nat) : ℝ) / ((st0.d.get ⟨pos + i, by omega⟩ : Nat) : ℝ) ≤ (2 : ℝ) ^ (1020 : Nat) := by
      simpa only [D, Int.cast_natCast] using hce
    have herr := bareissRoundU_err_le W14_P_WORDS (st0.d.get ⟨pos + i + 1, by omega⟩) hd0_pos
    have hle_R : (bareissRoundU W14_P_WORDS (st0.d.get ⟨pos + i + 1, by omega⟩)
        (st0.d.get ⟨pos + i, by omega⟩) : ℝ) < (2 : ℝ) ^ (64 * W14_L_D) := by
      have hsc : (0 : ℝ) < (2 : ℝ) ^ (64 * W14_P_WORDS) := by positivity
      have hub := (abs_le.mp herr).2
      have h1 : (bareissRoundU W14_P_WORDS (st0.d.get ⟨pos + i + 1, by omega⟩)
          (st0.d.get ⟨pos + i, by omega⟩) : ℝ) ≤
          ((2 : ℝ) ^ (1020 : Nat) + 1 / (2 * (2 : ℝ) ^ (64 * W14_P_WORDS))) * (2 : ℝ) ^ (64 * W14_P_WORDS) := by
        exact w14_round_le hsc hub hratio
      have h3 : ((2 : ℝ) ^ (1020 : Nat) + 1 / (2 * (2 : ℝ) ^ (64 * W14_P_WORDS))) * (2 : ℝ) ^ (64 * W14_P_WORDS) <
          (2 : ℝ) ^ (64 * W14_L_D) := by
        unfold W14_P_WORDS W14_L_D
        rw [add_mul, ← pow_add, show 1 / (2 * (2 : ℝ) ^ (64 * 5)) * (2 : ℝ) ^ (64 * 5) = 1 / 2 by field_simp]
        have hone : (1 : ℝ) ≤ (2 : ℝ) ^ (1020 + 64 * 5) := one_le_pow₀ (by norm_num)
        have hlt : (2 : ℝ) ^ (1020 + 64 * 5) * 2 ≤ (2 : ℝ) ^ (64 * 24) := by
          rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
        linarith
      linarith
    exact_mod_cast hle_R
  · -- `hfit_MU`: `bareissRoundU 5 |nu[pos+i, pos+j]| d[pos+j+1] ≤ 2^319 < 2^(64 * 6 - 1)`
    intro i j hj hi
    dsimp only [c, w14CellBareissCfg] at hj hi
    change bareissRoundU W14_P_WORDS (cellIntVal s (c.nuPtr (pos + i) (pos + j))).natAbs (cellIntVal s (c.detPtr (pos + j + 1))).natAbs < 2 ^ (64 * W14_L_INV - 1)
    rw [show c.detPtr (pos + j + 1) = c.detPtr (pos + (j + 1)) from by rw [Nat.add_assoc],
        (hnu_cell i j hj hi).2.2, (hdet_cell (j + 1) (by omega)).2.2]
    simp only [Int.natAbs_natCast]
    have hd_pos : 0 < st0.d.get ⟨pos + j + 1, by omega⟩ := by exact_mod_cast (hbdry.determinant ⟨pos + j + 1, by omega⟩).1
    have hsr := hnu_sr i j hj hi
    have hsrN : 2 * ((st0.ν.getRow ⟨pos + i, by omega⟩).get ⟨pos + j, by omega⟩).natAbs ≤
        st0.d.get ⟨pos + j + 1, by omega⟩ := by
      rw [Int.abs_eq_natAbs] at hsr; omega
    have hratio : (((st0.ν.getRow ⟨pos + i, by omega⟩).get ⟨pos + j, by omega⟩).natAbs : ℝ) /
        ((st0.d.get ⟨pos + j + 1, by omega⟩ : Nat) : ℝ) ≤ 1 / 2 := by
      have hdR : (0 : ℝ) < ((st0.d.get ⟨pos + j + 1, by omega⟩ : Nat) : ℝ) := by exact_mod_cast hd_pos
      rw [div_le_iff₀ hdR]
      have hsrR : (2 : ℝ) * (((st0.ν.getRow ⟨pos + i, by omega⟩).get ⟨pos + j, by omega⟩).natAbs : ℝ) ≤
          ((st0.d.get ⟨pos + j + 1, by omega⟩ : Nat) : ℝ) := by exact_mod_cast hsrN
      linarith
    have herr := bareissRoundU_err_le W14_P_WORDS ((st0.ν.getRow ⟨pos + i, by omega⟩).get ⟨pos + j, by omega⟩).natAbs hd_pos
    have hle_R : (bareissRoundU W14_P_WORDS ((st0.ν.getRow ⟨pos + i, by omega⟩).get ⟨pos + j, by omega⟩).natAbs
        (st0.d.get ⟨pos + j + 1, by omega⟩) : ℝ) < (2 : ℝ) ^ (64 * W14_L_INV - 1) := by
      have hsc : (0 : ℝ) < (2 : ℝ) ^ (64 * W14_P_WORDS) := by positivity
      have hub := (abs_le.mp herr).2
      have h1 : (bareissRoundU W14_P_WORDS ((st0.ν.getRow ⟨pos + i, by omega⟩).get ⟨pos + j, by omega⟩).natAbs
          (st0.d.get ⟨pos + j + 1, by omega⟩) : ℝ) ≤
          (1 / 2 + 1 / (2 * (2 : ℝ) ^ (64 * W14_P_WORDS))) * (2 : ℝ) ^ (64 * W14_P_WORDS) := by
        exact w14_round_le hsc hub hratio
      have h3 : (1 / 2 + 1 / (2 * (2 : ℝ) ^ (64 * W14_P_WORDS))) * (2 : ℝ) ^ (64 * W14_P_WORDS) <
          (2 : ℝ) ^ (64 * W14_L_INV - 1) := by
        unfold W14_P_WORDS W14_L_INV
        rw [add_mul, show 1 / (2 * (2 : ℝ) ^ (64 * 5)) * (2 : ℝ) ^ (64 * 5) = 1 / 2 by field_simp]
        have h1 : (1 / 2 : ℝ) * (2 : ℝ) ^ (64 * 5) + 1 / 2 < (2 : ℝ) ^ (64 * 5) := by
          have : (1 : ℝ) < (2 : ℝ) ^ (64 * 5) := one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by norm_num)
          linarith
        exact h1.trans_le (pow_le_pow_right₀ (by norm_num) (by norm_num))
      linarith
    exact_mod_cast hle_R

/-! ## Section 2: Stage 1 Execution (`0..58` → `59` or `343`: `CellBareiss` + `s_trim`) -/

/-- Execute `0..49`: save `ra` to `CTRL_DP_SVP_RA`, compute `(x26 = w6Base1, x27 = heap1, x24 = compArena)`,
fill 14-word `CellBareissCfg` descriptor at `ca_desc_cb`, and call `cellLayout64ToCholeskyCode` (`49 → 50`)! -/
private theorem w14_svp_stage1a_cb {maxDim S a b p k n pos q : Nat} {cfg1 : W6Config}
    {st0 : Core.State n n} {vals0 : Heap} {s0 : State} {retPC : Word}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hq2 : 2 ≤ q) (hq : q ≤ W14_MAX_Q) (hposq : pos + q ≤ n)
    (hslSvp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualSvp) (w14DualSvpModeBCode (w14EntryBase cfg1)))
    (hslCB : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffLib + w14OffCellBareiss) cellLayout64ToCholeskyCode)
    (hpc : s0.pc = pcAt (w14EntryBase cfg1 + w14OffDualSvp))
    (hra : s0.getReg .x1 = retPC)
    (hx28 : s0.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx29 : s0.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hctrlA : s0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_DP_A) = BitVec.ofNat 64 pos)
    (hctrlQ : s0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_DP_Q) = BitVec.ofNat 64 q)
    (hreal : Realizes s0 (w6Heap cfg1 p k a b) vals0)
    (hview : Controller64.NativeView (project vals0) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hred : PrefixSizeReduced st0.b (pos + q))
    (hceil : ∀ j < n, caBSq st0 0 j ≤ (2 : ℝ) ^ (1020 : Nat)) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    let base := w14EntryBase cfg1 + w14OffDualSvp
    let c := w14CellBareissCfg heap1 pos q
    ∃ sf : State,
      GuardedRunsLe regs1 (w6Image cfg1) s0 sf (50 + cellBareissCyc q W14_L_IN W14_P_WORDS W14_L_D W14_L_INV)
        (50 + cellBareissCyc q W14_L_IN W14_P_WORDS W14_L_D W14_L_INV) ∧
      sf.pc = pcAt (base + 50) ∧
      sf.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) ∧
      sf.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      sf.getReg .x27 = BitVec.ofNat 64 heap1 ∧
      rdW sf (heap1 + W6_BASE_OFF + 304) = retPC ∧
      (∀ addr, addr < 2 ^ 64 → addr ≠ heap1 + W6_BASE_OFF + 304 →
        (addr < caPtr heap1 0 ∨ caPtr heap1 COMP_ARENA_BYTES ≤ addr) →
        rdW sf addr = rdW s0 addr) ∧
      (∀ i (hi : i < q), getU sf (c.dOutPtr i) W14_L_D =
        bareissRoundU W14_P_WORDS (st0.d.get ⟨pos + i + 1, by omega⟩)
          (st0.d.get ⟨pos + i, by omega⟩)) ∧
      (∀ i j (hj : j < i) (hi : i < q),
        getS sf (c.muOutPtr i j) W14_L_INV =
          bareissRoundS W14_P_WORDS ((st0.ν.getRow ⟨pos + i, by omega⟩).get ⟨pos + j, by omega⟩)
            (st0.d.get ⟨pos + j + 1, by omega⟩) ∧
        getS sf (c.muOutPtr j i) W14_L_INV =
          bareissRoundS W14_P_WORDS ((st0.ν.getRow ⟨pos + i, by omega⟩).get ⟨pos + j, by omega⟩)
            (st0.d.get ⟨pos + j + 1, by omega⟩)) := by
  intro heap1 regs1 base c
  have hregs_eq : regs1 = dimensionRegions p k (w6Image cfg1) S a b := w6ExtRegs_zero cfg1 hw.hoff0 p k S a b
  have hheap_eq : heap1 = riscvDimensionOutputBase p k + outputBytes p k a b := by
    unfold heap1 w6Heap; rw [hw.hoff0, Nat.add_zero]
  have hscr_le := hw.w14_scratch_le hkp hp
  have hsp_lt := hw.w14_space_lt hkp hp
  have hbeta180 : cfg1.beta ≤ 180 := hw.hs1.cfg_valid.2.2.2.2.2.2.1
  have hcb_buf : BufOk regs1 (w6Image cfg1) (caPtr heap1 CA_DESC_CB_OFF) 14 true := by
    rw [hregs_eq, hheap_eq]
    exact w14_arena_bufOk hscr_le (by decide) (by decide) (by rw [← hheap_eq]; exact hsp_lt)
  have hctrl_buf : ∀ off (hoff : off + 8 ≤ W6_EXTRA_BYTES) (hal : off % 8 = 0) (w : Bool),
      BufOk regs1 (w6Image cfg1) (heap1 + W6_BASE_OFF + off) 1 w := fun off hoff hal w => by
    rw [hregs_eq, hheap_eq]
    have heq : riscvDimensionOutputBase p k + outputBytes p k a b + W6_BASE_OFF + off =
        (riscvDimensionOutputBase p k + outputBytes p k a b) + (W6_BASE_OFF + off) := by omega
    rw [heq]
    have hwb8 : W6_BASE_OFF % 8 = 0 := by decide
    have htot := w14TotalScratchBytes_val
    have hsc : CellLayout64.scratchBytes = 297132359760 := by decide
    have hex := w6_extra_bytes_val
    exact w14_scratch_bufOk hscr_le (by omega) (by unfold W6_BASE_OFF; omega) (by rw [← hheap_eq]; exact hsp_lt)
  have hf : ∀ idx (hi : idx < 216) (st : State), st.pc = pcAt (base + idx) →
      fetch (w6Image cfg1) st = some ((w14DualSvpModeBCode 0)[idx]'(by rw [w14DualSvpModeBCode_length]; omega)) :=
    fun idx hi st hp => by rw [← svp_p0_idx_eq (w14EntryBase cfg1) idx hi]; exact fetch_svp_p0 hslSvp hi hp
  -- Step `0..5`: save `ra`, `x26 = w6Base1`, `x27 = heap1`, `x24 = caPtr heap1 0`
  obtain ⟨s1, r1, hp1, hw1, hfr1, hr1⟩ := step_sd_buf_ex (regions := regs1) (hf 0 (by decide) s0 (by simpa only [Nat.add_zero] using hpc)) hpc
    (hctrl_buf 304 (by decide) (by decide) true) (i := 0) (by decide)
    (by rw [hx28, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨s2, r2, hp2, hm2, hx26_2, hr2⟩ := step_mv_ex (regions := regs1) (hf 1 (by decide) s1 hp1) hp1 (by decide)
  obtain ⟨s3, r3, hp3, hm3, hx27_3, hr3⟩ := step_mv_ex (regions := regs1) (hf 2 (by decide) s2 hp2) hp2 (by decide)
  obtain ⟨s4, r4, hp4, hm4, hx5_4, hr4⟩ := step_lui_ex (regions := regs1) (hf 3 (by decide) s3 hp3) hp3 (by decide)
  obtain ⟨s5, r5, hp5, hm5, hx5_5, hr5⟩ := step_addi_ex (regions := regs1) (hf 4 (by decide) s4 hp4) hp4 (by decide)
  obtain ⟨s6, r6, hp6, hm6, hx24_6, hr6⟩ := step_add_ex (regions := regs1) (hf 5 (by decide) s5 hp5) hp5 (by decide)
  obtain ⟨s7, r7, hp7, hm7, hx10_7, hr7⟩ := step_mv_ex (regions := regs1) (hf 6 (by decide) s6 hp6) hp6 (by decide)
  have hx26_s7 : s7.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) := by
    rw [hr7 .x26 (by decide), hr6 .x26 (by decide), hr5 .x26 (by decide), hr4 .x26 (by decide), hr3 .x26 (by decide), hx26_2, hr1 .x28, hx28]
  have hx27_s7 : s7.getReg .x27 = BitVec.ofNat 64 heap1 := by
    rw [hr7 .x27 (by decide), hr6 .x27 (by decide), hr5 .x27 (by decide), hr4 .x27 (by decide), hx27_3, hr2 .x29 (by decide), hr1 .x29, hx29]
  have hx24_s7 : s7.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) := by
    rw [hr7 .x24 (by decide), hx24_6, hr5 .x26 (by decide), hr4 .x26 (by decide), hr3 .x26 (by decide), hx26_2, hr1 .x28, hx28,
        hx5_5, hx5_4, svp_const_w6Extra, bv64_add]; unfold caPtr CA_BASE_OFF; refine congrArg (BitVec.ofNat 64) ?_; omega
  have hx10_s7 : s7.getReg .x10 = BitVec.ofNat 64 (caPtr heap1 CA_DESC_CB_OFF) := by
    have h7 := hr7 .x24 (by decide)
    rw [hx10_7, ← h7, hx24_s7]; rfl
  have hm7_s1 : s7.mem = s1.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans hm2))))
  have hr0_7 : GuardedRuns regs1 (w6Image cfg1) s0 s7 7 7 :=
    (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7
  -- Step `7..21`: write desc words `0..6` (`n=1024`, `a=pos`, `k=q`, `L_in=17569`, `P=5`, `L_D=24`, `L_MU=6`)
  obtain ⟨s9, r79, hp9, hw_n, hfr_n, hr79⟩ := step_li_sd_ex (hf 7 (by decide) s7 hp7) (hf 8 (by decide))
    hp7 (by decide) (by decide) hcb_buf (idx := 0) (by decide) rfl (by decide) (by decide) hx10_s7
  have hloadA : fetch (w6Image cfg1) s9 = some (.base (.LD .x5 .x26 (320 : BitVec 12))) := hf 9 (by decide) s9 hp9
  obtain ⟨s10, r10, hp10, hm10, hx5_10, hr10⟩ := step_ld_buf_ex (regions := regs1) hloadA hp9
    (hctrl_buf 320 (by decide) (by decide) false) (i := 0) (by decide)
    (by rw [hr79 .x26 (by decide), hx26_s7, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨s11, r11, hp11, hw_a, hfr_a, hr11⟩ := step_sd_buf_ex (regions := regs1) (hf 10 (by decide) s10 hp10) hp10
    hcb_buf (i := 1) (by decide) (by rw [hr10 .x10 (by decide), hr79 .x10 (by decide), hx10_s7]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨s12, r12, hp12, hm12, hx5_12, hr12⟩ := step_ld_buf_ex (regions := regs1) (hf 11 (by decide) s11 hp11) hp11
    (hctrl_buf 328 (by decide) (by decide) false) (i := 0) (by decide)
    (by rw [hr11 .x26, hr10 .x26 (by decide), hr79 .x26 (by decide), hx26_s7, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨s13, r13, hp13, hw_k, hfr_k, hr13⟩ := step_sd_buf_ex (regions := regs1) (hf 12 (by decide) s12 hp12) hp12
    hcb_buf (i := 2) (by decide) (by rw [hr12 .x10 (by decide), hr11 .x10, hr10 .x10 (by decide), hr79 .x10 (by decide), hx10_s7]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨s14, r14, hp14, hm14, hx5_14, hr14⟩ := step_lui_ex (regions := regs1) (hf 13 (by decide) s13 hp13) hp13 (by decide)
  obtain ⟨s15, r15, hp15, hm15, hx5_15, hr15⟩ := step_addi_ex (regions := regs1) (hf 14 (by decide) s14 hp14) hp14 (by decide)
  obtain ⟨s16, r16, hp16, hw_Lin, hfr_Lin, hr16⟩ := step_sd_buf_ex (regions := regs1) (hf 15 (by decide) s15 hp15) hp15
    hcb_buf (i := 3) (by decide) (by rw [hr15 .x10 (by decide), hr14 .x10 (by decide), hr13 .x10, hr12 .x10 (by decide), hr11 .x10, hr10 .x10 (by decide), hr79 .x10 (by decide), hx10_s7]; exact bv64_add_sext12_nat (by decide))
  have hx10_s16 : s16.getReg .x10 = BitVec.ofNat 64 (caPtr heap1 CA_DESC_CB_OFF) := by
    rw [hr16 .x10, hr15 .x10 (by decide), hr14 .x10 (by decide), hr13 .x10, hr12 .x10 (by decide), hr11 .x10, hr10 .x10 (by decide), hr79 .x10 (by decide), hx10_s7]
  obtain ⟨s18, r1618, hp18, hw_P, hfr_P, hr1618⟩ := step_li_sd_ex (hf 16 (by decide) s16 hp16) (hf 17 (by decide))
    hp16 (by decide) (by decide) hcb_buf (idx := 4) (by decide) rfl (by decide) (by decide) hx10_s16
  obtain ⟨s20, r1820, hp20, hw_LD, hfr_LD, hr1820⟩ := step_li_sd_ex (hf 18 (by decide) s18 hp18) (hf 19 (by decide))
    hp18 (by decide) (by decide) hcb_buf (idx := 5) (by decide) rfl (by decide) (by decide) ((hr1618 .x10 (by decide)).trans hx10_s16)
  obtain ⟨s22, r2022, hp22, hw_LMU, hfr_LMU, hr2022⟩ := step_li_sd_ex (hf 20 (by decide) s20 hp20) (hf 21 (by decide))
    hp20 (by decide) (by decide) hcb_buf (idx := 6) (by decide) rfl (by decide) (by decide) ((hr1820 .x10 (by decide)).trans ((hr1618 .x10 (by decide)).trans hx10_s16))
  have hkeep_s22 : ∀ r, r = .x10 ∨ r = .x24 ∨ r = .x26 ∨ r = .x27 → s22.getReg r = s7.getReg r := fun r hr => by
    have hne : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl <;> decide
    exact (hr2022 r hne).trans ((hr1820 r hne).trans ((hr1618 r hne).trans ((hr16 r).trans ((hr15 r hne).trans
      ((hr14 r hne).trans ((hr13 r).trans ((hr12 r hne).trans ((hr11 r).trans ((hr10 r hne).trans (hr79 r hne))))))))))
  -- Step `22..39`: write desc words `7..10` (`det_base`, `det_stride`, `nu_base`, `nu_stride`)
  obtain ⟨s23, r23, hp23, hm23, hx6_23, hr23⟩ := step_li12_ex (regions := regs1) (hf 22 (by decide) s22 hp22) hp22 (by decide)
  obtain ⟨s24, r24, hp24, hm24, hx6_24, hr24⟩ := step_slli_ex (regions := regs1) (hf 23 (by decide) s23 hp23) hp23 (by decide)
  obtain ⟨s25, r25, hp25, hm25, hx6_25, hr25⟩ := step_ori_ex (regions := regs1) (hf 24 (by decide) s24 hp24) hp24 (by decide)
  obtain ⟨s26, r26, hp26, hm26, hx6_26, hr26⟩ := step_slli_ex (regions := regs1) (hf 25 (by decide) s25 hp25) hp25 (by decide)
  obtain ⟨s27, r27, hp27, hm27, hx6_27, hr27⟩ := step_ori_ex (regions := regs1) (hf 26 (by decide) s26 hp26) hp26 (by decide)
  obtain ⟨s28, r28, hp28, hm28, hx6_28, hr28⟩ := step_slli_ex (regions := regs1) (hf 27 (by decide) s27 hp27) hp27 (by decide)
  obtain ⟨s29, r29, hp29, hm29, hx5_29, hr29⟩ := step_add_ex (regions := regs1) (hf 28 (by decide) s28 hp28) hp28 (by decide)
  have hx5_detB : s29.getReg .x5 = BitVec.ofNat 64 (heap1 + Kind.determinant.base + 16) := by
    rw [hx5_29, hr28 .x27 (by decide), hr27 .x27 (by decide), hr26 .x27 (by decide), hr25 .x27 (by decide),
        hr24 .x27 (by decide), hr23 .x27 (by decide), hkeep_s22 .x27 (by simp), hx27_s7,
        hx6_28, hx6_27, hx6_26, hx6_25, hx6_24, hx6_23, svp_const_detOff, bv64_add]; congr 1
  have hkeep_29 : ∀ r, r = .x10 ∨ r = .x24 ∨ r = .x26 ∨ r = .x27 → s29.getReg r = s7.getReg r := fun r hr => by
    have hne : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl <;> decide
    exact (hr29 r hne.1).trans ((hr28 r hne.2).trans ((hr27 r hne.2).trans ((hr26 r hne.2).trans
      ((hr25 r hne.2).trans ((hr24 r hne.2).trans ((hr23 r hne.2).trans (hkeep_s22 r hr)))))))
  obtain ⟨s30, r30, hp30, hw_detB, hfr_detB, hr30⟩ := step_sd_buf_ex (regions := regs1) (hf 29 (by decide) s29 hp29) hp29
    hcb_buf (i := 7) (by decide) (by rw [hkeep_29 .x10 (by simp), hx10_s7]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨s31, r31, hp31, hm31, hx5_31, hr31⟩ := step_lui_ex (regions := regs1) (hf 30 (by decide) s30 hp30) hp30 (by decide)
  obtain ⟨s32, r32, hp32, hm32, hx5_32, hr32⟩ := step_addi_ex (regions := regs1) (hf 31 (by decide) s31 hp31) hp31 (by decide)
  obtain ⟨s33, r33, hp33, hw_detS, hfr_detS, hr33⟩ := step_sd_buf_ex (regions := regs1) (hf 32 (by decide) s32 hp32) hp32
    hcb_buf (i := 8) (by decide) (by rw [hr32 .x10 (by decide), hr31 .x10 (by decide), hr30 .x10, hkeep_29 .x10 (by simp), hx10_s7]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨s34, r34, hp34, hm34, hx6_34, hr34⟩ := step_lui_ex (regions := regs1) (hf 33 (by decide) s33 hp33) hp33 (by decide)
  obtain ⟨s35, r35, hp35, hm35, hx6_35, hr35⟩ := step_addi_ex (regions := regs1) (hf 34 (by decide) s34 hp34) hp34 (by decide)
  obtain ⟨s36, r36, hp36, hm36, hx5_36, hr36⟩ := step_add_ex (regions := regs1) (hf 35 (by decide) s35 hp35) hp35 (by decide)
  have hx5_nuB : s36.getReg .x5 = BitVec.ofNat 64 (heap1 + Kind.nu.base + 16) := by
    rw [hx5_36, hr35 .x27 (by decide), hr34 .x27 (by decide), hr33 .x27, hr32 .x27 (by decide), hr31 .x27 (by decide),
        hr30 .x27, hkeep_29 .x27 (by simp), hx27_s7, hx6_35, hx6_34, svp_const_nuOff, bv64_add]; congr 1
  obtain ⟨s37, r37, hp37, hw_nuB, hfr_nuB, hr37⟩ := step_sd_buf_ex (regions := regs1) (hf 36 (by decide) s36 hp36) hp36
    hcb_buf (i := 9) (by decide) (by rw [hr36 .x10 (by decide), hr35 .x10 (by decide), hr34 .x10 (by decide), hr33 .x10, hr32 .x10 (by decide), hr31 .x10 (by decide), hr30 .x10, hkeep_29 .x10 (by simp), hx10_s7]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨s38, r38, hp38, hm38, hx5_38, hr38⟩ := step_lui_ex (regions := regs1) (hf 37 (by decide) s37 hp37) hp37 (by decide)
  obtain ⟨s39, r39, hp39, hm39, hx5_39, hr39⟩ := step_addi_ex (regions := regs1) (hf 38 (by decide) s38 hp38) hp38 (by decide)
  obtain ⟨s40, r40, hp40, hw_nuS, hfr_nuS, hr40⟩ := step_sd_buf_ex (regions := regs1) (hf 39 (by decide) s39 hp39) hp39
    hcb_buf (i := 10) (by decide) (by rw [hr39 .x10 (by decide), hr38 .x10 (by decide), hr37 .x10, hr36 .x10 (by decide), hr35 .x10 (by decide), hr34 .x10 (by decide), hr33 .x10, hr32 .x10 (by decide), hr31 .x10 (by decide), hr30 .x10, hkeep_29 .x10 (by simp), hx10_s7]; exact bv64_add_sext12_nat (by decide))
  have hkeep_40 : ∀ r, r = .x10 ∨ r = .x24 ∨ r = .x26 ∨ r = .x27 → s40.getReg r = s7.getReg r := fun r hr => by
    have hne : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl <;> decide
    exact (hr40 r).trans ((hr39 r hne.1).trans ((hr38 r hne.1).trans ((hr37 r).trans ((hr36 r hne.1).trans
      ((hr35 r hne.2).trans ((hr34 r hne.2).trans ((hr33 r).trans ((hr32 r hne.1).trans ((hr31 r hne.1).trans
        ((hr30 r).trans (hkeep_29 r hr)))))))))))
  -- Step `40..48`: write desc words `11..13` (`D_out = 1p`, `MU_out = 10p`, `scratch = 973p`)
  obtain ⟨s43, r4043, hp43, hw_D, hfr_D, hr4043⟩ := step_lui_add_sd_ex (hf 40 (by decide) s40 hp40) (hf 41 (by decide))
    (hf 42 (by decide)) hp40 (by decide) (by decide) (by decide) (by decide) (by decide)
    hcb_buf (idx := 11) (by decide) rfl (by decide) (by decide)
    ((hkeep_40 .x24 (by simp)).trans hx24_s7) ((hkeep_40 .x10 (by simp)).trans hx10_s7)
  obtain ⟨s46, r4346, hp46, hw_MU, hfr_MU, hr4346⟩ := step_lui_add_sd_ex (hf 43 (by decide) s43 hp43) (hf 44 (by decide))
    (hf 45 (by decide)) hp43 (by decide) (by decide) (by decide) (by decide) (by decide)
    hcb_buf (idx := 12) (by decide) rfl (by decide) (by decide)
    ((hr4043 .x24 (by decide) (by decide)).trans ((hkeep_40 .x24 (by simp)).trans hx24_s7))
    ((hr4043 .x10 (by decide) (by decide)).trans ((hkeep_40 .x10 (by simp)).trans hx10_s7))
  obtain ⟨s49, r4649, hp49, hw_S, hfr_S, hr4649⟩ := step_lui_add_sd_ex (hf 46 (by decide) s46 hp46) (hf 47 (by decide))
    (hf 48 (by decide)) hp46 (by decide) (by decide) (by decide) (by decide) (by decide)
    hcb_buf (idx := 13) (by decide) rfl (by decide) (by decide)
    ((hr4346 .x24 (by decide) (by decide)).trans ((hr4043 .x24 (by decide) (by decide)).trans ((hkeep_40 .x24 (by simp)).trans hx24_s7)))
    ((hr4346 .x10 (by decide) (by decide)).trans ((hr4043 .x10 (by decide) (by decide)).trans ((hkeep_40 .x10 (by simp)).trans hx10_s7)))
  -- Step `49`: `JAL x1, relJalOff 3082 129` → `w14EntryBase + w14OffLib + w14OffBareiss`!
  have hjl49 : pcAt (base + 49) + signExtend21 (relJalOff 3082 129) =
      pcAt (w14EntryBase cfg1 + w14OffLib + w14OffCellBareiss) := by
    have h1 : base + 49 = w14EntryBase cfg1 + 3082 := by unfold base w14OffDualSvp; omega
    have h2 : w14EntryBase cfg1 + w14OffLib + w14OffCellBareiss = w14EntryBase cfg1 + 129 := by
      unfold w14OffLib w14OffCellBareiss; omega
    rw [h1, h2]; exact svp_pcAt_jl (w14EntryBase cfg1) rfl (by decide) (by decide)
  obtain ⟨s50, r49, hp50, hm50, hx1_50, hr50⟩ := step_jal_ex (regions := regs1) (hf 49 (by decide) s49 hp49) hp49 hjl49 (by decide)
  -- Track memory `s0 → s50`: ONLY wrote `w6Base1 + 304` and `ca_desc_cb[0..13]`!
  have hs50_rd_out : ∀ addr, addr < 2 ^ 64 → addr ≠ heap1 + W6_BASE_OFF + 304 →
      (addr < caPtr heap1 0 ∨ caPtr heap1 112 ≤ addr) → rdW s50 addr = rdW s0 addr := fun addr ha hne hdisj => by
    have hne_i : ∀ i < 14, addr ≠ caPtr heap1 CA_DESC_CB_OFF + 8 * i := fun i hi => by
      unfold caPtr CA_DESC_CB_OFF at *; omega
    rw [show rdW s50 addr = rdW s49 addr by unfold rdW MachineState.getMem; rw [hm50],
        hfr_S addr ha (hne_i 13 (by decide)), hfr_MU addr ha (hne_i 12 (by decide)),
        hfr_D addr ha (hne_i 11 (by decide)), hfr_nuS addr ha (hne_i 10 (by decide)),
        show rdW s39 addr = rdW s37 addr by unfold rdW MachineState.getMem; rw [hm39, hm38],
        hfr_nuB addr ha (hne_i 9 (by decide)),
        show rdW s36 addr = rdW s33 addr by unfold rdW MachineState.getMem; rw [hm36, hm35, hm34],
        hfr_detS addr ha (hne_i 8 (by decide)),
        show rdW s32 addr = rdW s30 addr by unfold rdW MachineState.getMem; rw [hm32, hm31],
        hfr_detB addr ha (hne_i 7 (by decide)),
        show rdW s29 addr = rdW s22 addr by unfold rdW MachineState.getMem; rw [hm29, hm28, hm27, hm26, hm25, hm24, hm23],
        hfr_LMU addr ha (hne_i 6 (by decide)), hfr_LD addr ha (hne_i 5 (by decide)),
        hfr_P addr ha (hne_i 4 (by decide)), hfr_Lin addr ha (hne_i 3 (by decide)),
        show rdW s15 addr = rdW s13 addr by unfold rdW MachineState.getMem; rw [hm15, hm14],
        hfr_k addr ha (hne_i 2 (by decide)),
        show rdW s12 addr = rdW s11 addr by unfold rdW MachineState.getMem; rw [hm12],
        hfr_a addr ha (hne_i 1 (by decide)),
        show rdW s10 addr = rdW s9 addr by unfold rdW MachineState.getMem; rw [hm10],
        hfr_n addr ha (hne_i 0 (by decide)),
        show rdW s7 addr = rdW s1 addr by unfold rdW MachineState.getMem; rw [hm7_s1],
        hfr1 addr ha (by omega)]
  have htot_val := w14TotalScratchBytes_val
  have hca_val := ca_base_off_val
  have hsc_val : CellLayout64.scratchBytes = 297132359760 := by decide
  have hex_val := w6_extra_bytes_val
  have hs50_ra_saved : rdW s50 (heap1 + W6_BASE_OFF + 304) = retPC := by
    have hlt64 : heap1 + W6_BASE_OFF + 304 < 2 ^ 64 := by unfold W6_BASE_OFF; omega
    have hne_i : ∀ i < 14, heap1 + W6_BASE_OFF + 304 ≠ caPtr heap1 CA_DESC_CB_OFF + 8 * i := fun i hi => by
      unfold caPtr CA_DESC_CB_OFF W6_BASE_OFF; omega
    rw [show rdW s50 _ = rdW s49 _ by unfold rdW MachineState.getMem; rw [hm50],
        hfr_S _ hlt64 (hne_i 13 (by decide)), hfr_MU _ hlt64 (hne_i 12 (by decide)),
        hfr_D _ hlt64 (hne_i 11 (by decide)), hfr_nuS _ hlt64 (hne_i 10 (by decide)),
        show rdW s39 _ = rdW s37 _ by unfold rdW MachineState.getMem; rw [hm39, hm38],
        hfr_nuB _ hlt64 (hne_i 9 (by decide)),
        show rdW s36 _ = rdW s33 _ by unfold rdW MachineState.getMem; rw [hm36, hm35, hm34],
        hfr_detS _ hlt64 (hne_i 8 (by decide)),
        show rdW s32 _ = rdW s30 _ by unfold rdW MachineState.getMem; rw [hm32, hm31],
        hfr_detB _ hlt64 (hne_i 7 (by decide)),
        show rdW s29 _ = rdW s22 _ by unfold rdW MachineState.getMem; rw [hm29, hm28, hm27, hm26, hm25, hm24, hm23],
        hfr_LMU _ hlt64 (hne_i 6 (by decide)), hfr_LD _ hlt64 (hne_i 5 (by decide)),
        hfr_P _ hlt64 (hne_i 4 (by decide)), hfr_Lin _ hlt64 (hne_i 3 (by decide)),
        show rdW s15 _ = rdW s13 _ by unfold rdW MachineState.getMem; rw [hm15, hm14],
        hfr_k _ hlt64 (hne_i 2 (by decide)),
        show rdW s12 _ = rdW s11 _ by unfold rdW MachineState.getMem; rw [hm12],
        hfr_a _ hlt64 (hne_i 1 (by decide)),
        show rdW s10 _ = rdW s9 _ by unfold rdW MachineState.getMem; rw [hm10],
        hfr_n _ hlt64 (hne_i 0 (by decide)),
        show rdW s7 _ = rdW s1 _ by unfold rdW MachineState.getMem; rw [hm7_s1]]
    simpa only [Nat.mul_zero, Nat.add_zero, hra] using hw1
  -- `Realizes s50 heap1 vals0` holds because `[heap1, w6Base1)` is strictly `< w6Base1 + 304 < caPtr heap1 0`!
  have hs50_real : Realizes s50 heap1 vals0 := by
    intro cell hpl
    have hfr : CellHeap64.Frame s0 s50 heap1 cell := fun i hi => by
      have hlt_sc : cell.offset + 8 * i < CellLayout64.scratchBytes := by
        have h1 := cell.bounds hpl
        unfold Cell.finish Kind.stride at h1
        omega
      have hwa : cell.wordAddress heap1 i = BitVec.ofNat 64 (heap1 + cell.offset + 8 * i) := rfl
      rw [hwa]
      exact hs50_rd_out _ (by omega)
        (by unfold W6_BASE_OFF; omega) (Or.inl (by unfold caPtr; omega))
    have hold := hreal cell hpl
    exact ⟨hfr.valid hold.1, (hfr.value hold.1).trans hold.2⟩
  -- Discharge `c.Ok regs1 (w6Image cfg1) s50` via `w14_cellBareissCfg_ok`!
  obtain ⟨hc_ok, hdet_v, hnu_v⟩ := w14_cellBareissCfg_ok hscr_le (by rw [← hheap_eq]; exact hsp_lt) hn (by omega) hq hposq
    (by rw [← hheap_eq]; exact hs50_real) hview hbdry hred hceil
  have hc_ok1 : c.Ok regs1 (w6Image cfg1) s50 := by rw [hregs_eq]; simpa only [← hheap_eq] using hc_ok
  -- Discharge `c.DescMatches s50` (14 descriptor words)!
  have hlt64_d : ∀ i < 14, caPtr heap1 CA_DESC_CB_OFF + 8 * i < 2 ^ 64 := fun i hi => by
    unfold caPtr CA_DESC_CB_OFF; omega
  have hpos_val : s10.getReg .x5 = BitVec.ofNat 64 pos := by
    rw [hx5_10, Nat.mul_zero, Nat.add_zero]
    rw [hfr_n _ (by unfold W6_BASE_OFF; omega)
          (by unfold caPtr CA_DESC_CB_OFF W6_BASE_OFF; omega),
        show rdW s7 _ = rdW s1 _ by unfold rdW MachineState.getMem; rw [hm7_s1],
        hfr1 _ (by unfold W6_BASE_OFF; omega) (by omega)]
    change s0.getMem (BitVec.ofNat 64 (heap1 + W6_BASE_OFF + 320)) = _
    rw [show BitVec.ofNat 64 (heap1 + W6_BASE_OFF + 320) = w6CtrlAddr heap1 CTRL_DP_A by
      rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_DP_A; rfl]
    exact hctrlA
  have hq_val : s12.getReg .x5 = BitVec.ofNat 64 q := by
    rw [hx5_12, Nat.mul_zero, Nat.add_zero]
    have hlt328 : heap1 + W6_BASE_OFF + 328 < 2 ^ 64 := by unfold W6_BASE_OFF; omega
    rw [hfr_a _ hlt328 (by unfold caPtr CA_DESC_CB_OFF W6_BASE_OFF; omega),
        show rdW s10 _ = rdW s9 _ by unfold rdW MachineState.getMem; rw [hm10],
        hfr_n _ hlt328 (by unfold caPtr CA_DESC_CB_OFF W6_BASE_OFF; omega),
        show rdW s7 _ = rdW s1 _ by unfold rdW MachineState.getMem; rw [hm7_s1],
        hfr1 _ hlt328 (by omega)]
    change s0.getMem (BitVec.ofNat 64 (heap1 + W6_BASE_OFF + 328)) = _
    rw [show BitVec.ofNat 64 (heap1 + W6_BASE_OFF + 328) = w6CtrlAddr heap1 CTRL_DP_Q by
      rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_DP_Q; rfl]
    exact hctrlQ
  have hdesc_s50 : c.DescMatches s50 := by
    unfold CellBareissCfg.DescMatches
    dsimp only [c, w14CellBareissCfg]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show rdW s50 _ = rdW s49 _ by unfold rdW MachineState.getMem; rw [hm50],
          hfr_S _ (hlt64_d 0 (by decide)) (by omega), hfr_MU _ (hlt64_d 0 (by decide)) (by omega),
          hfr_D _ (hlt64_d 0 (by decide)) (by omega), hfr_nuS _ (hlt64_d 0 (by decide)) (by omega),
          show rdW s39 _ = rdW s37 _ by unfold rdW MachineState.getMem; rw [hm39, hm38],
          hfr_nuB _ (hlt64_d 0 (by decide)) (by omega),
          show rdW s36 _ = rdW s33 _ by unfold rdW MachineState.getMem; rw [hm36, hm35, hm34],
          hfr_detS _ (hlt64_d 0 (by decide)) (by omega),
          show rdW s32 _ = rdW s30 _ by unfold rdW MachineState.getMem; rw [hm32, hm31],
          hfr_detB _ (hlt64_d 0 (by decide)) (by omega),
          show rdW s29 _ = rdW s22 _ by unfold rdW MachineState.getMem; rw [hm29, hm28, hm27, hm26, hm25, hm24, hm23],
          hfr_LMU _ (hlt64_d 0 (by decide)) (by omega), hfr_LD _ (hlt64_d 0 (by decide)) (by omega),
          hfr_P _ (hlt64_d 0 (by decide)) (by omega), hfr_Lin _ (hlt64_d 0 (by decide)) (by omega),
          show rdW s15 _ = rdW s13 _ by unfold rdW MachineState.getMem; rw [hm15, hm14],
          hfr_k _ (hlt64_d 0 (by decide)) (by omega),
          show rdW s12 _ = rdW s11 _ by unfold rdW MachineState.getMem; rw [hm12],
          hfr_a _ (hlt64_d 0 (by decide)) (by omega),
          show rdW s10 _ = rdW s9 _ by unfold rdW MachineState.getMem; rw [hm10]]
      exact hw_n
    · rw [show rdW s50 _ = rdW s49 _ by unfold rdW MachineState.getMem; rw [hm50],
          hfr_S _ (hlt64_d 1 (by decide)) (by omega), hfr_MU _ (hlt64_d 1 (by decide)) (by omega),
          hfr_D _ (hlt64_d 1 (by decide)) (by omega), hfr_nuS _ (hlt64_d 1 (by decide)) (by omega),
          show rdW s39 _ = rdW s37 _ by unfold rdW MachineState.getMem; rw [hm39, hm38],
          hfr_nuB _ (hlt64_d 1 (by decide)) (by omega),
          show rdW s36 _ = rdW s33 _ by unfold rdW MachineState.getMem; rw [hm36, hm35, hm34],
          hfr_detS _ (hlt64_d 1 (by decide)) (by omega),
          show rdW s32 _ = rdW s30 _ by unfold rdW MachineState.getMem; rw [hm32, hm31],
          hfr_detB _ (hlt64_d 1 (by decide)) (by omega),
          show rdW s29 _ = rdW s22 _ by unfold rdW MachineState.getMem; rw [hm29, hm28, hm27, hm26, hm25, hm24, hm23],
          hfr_LMU _ (hlt64_d 1 (by decide)) (by omega), hfr_LD _ (hlt64_d 1 (by decide)) (by omega),
          hfr_P _ (hlt64_d 1 (by decide)) (by omega), hfr_Lin _ (hlt64_d 1 (by decide)) (by omega),
          show rdW s15 _ = rdW s13 _ by unfold rdW MachineState.getMem; rw [hm15, hm14],
          hfr_k _ (hlt64_d 1 (by decide)) (by omega),
          show rdW s12 _ = rdW s11 _ by unfold rdW MachineState.getMem; rw [hm12]]
      simpa only [hpos_val] using hw_a
    · rw [show rdW s50 _ = rdW s49 _ by unfold rdW MachineState.getMem; rw [hm50],
          hfr_S _ (hlt64_d 2 (by decide)) (by omega), hfr_MU _ (hlt64_d 2 (by decide)) (by omega),
          hfr_D _ (hlt64_d 2 (by decide)) (by omega), hfr_nuS _ (hlt64_d 2 (by decide)) (by omega),
          show rdW s39 _ = rdW s37 _ by unfold rdW MachineState.getMem; rw [hm39, hm38],
          hfr_nuB _ (hlt64_d 2 (by decide)) (by omega),
          show rdW s36 _ = rdW s33 _ by unfold rdW MachineState.getMem; rw [hm36, hm35, hm34],
          hfr_detS _ (hlt64_d 2 (by decide)) (by omega),
          show rdW s32 _ = rdW s30 _ by unfold rdW MachineState.getMem; rw [hm32, hm31],
          hfr_detB _ (hlt64_d 2 (by decide)) (by omega),
          show rdW s29 _ = rdW s22 _ by unfold rdW MachineState.getMem; rw [hm29, hm28, hm27, hm26, hm25, hm24, hm23],
          hfr_LMU _ (hlt64_d 2 (by decide)) (by omega), hfr_LD _ (hlt64_d 2 (by decide)) (by omega),
          hfr_P _ (hlt64_d 2 (by decide)) (by omega), hfr_Lin _ (hlt64_d 2 (by decide)) (by omega),
          show rdW s15 _ = rdW s13 _ by unfold rdW MachineState.getMem; rw [hm15, hm14]]
      simpa only [hq_val] using hw_k
    · rw [show rdW s50 _ = rdW s49 _ by unfold rdW MachineState.getMem; rw [hm50],
          hfr_S _ (hlt64_d 3 (by decide)) (by omega), hfr_MU _ (hlt64_d 3 (by decide)) (by omega),
          hfr_D _ (hlt64_d 3 (by decide)) (by omega), hfr_nuS _ (hlt64_d 3 (by decide)) (by omega),
          show rdW s39 _ = rdW s37 _ by unfold rdW MachineState.getMem; rw [hm39, hm38],
          hfr_nuB _ (hlt64_d 3 (by decide)) (by omega),
          show rdW s36 _ = rdW s33 _ by unfold rdW MachineState.getMem; rw [hm36, hm35, hm34],
          hfr_detS _ (hlt64_d 3 (by decide)) (by omega),
          show rdW s32 _ = rdW s30 _ by unfold rdW MachineState.getMem; rw [hm32, hm31],
          hfr_detB _ (hlt64_d 3 (by decide)) (by omega),
          show rdW s29 _ = rdW s22 _ by unfold rdW MachineState.getMem; rw [hm29, hm28, hm27, hm26, hm25, hm24, hm23],
          hfr_LMU _ (hlt64_d 3 (by decide)) (by omega), hfr_LD _ (hlt64_d 3 (by decide)) (by omega),
          hfr_P _ (hlt64_d 3 (by decide)) (by omega)]
      rw [hw_Lin, hx5_15, hx5_14]; exact svp_const_L_in
    · rw [show rdW s50 _ = rdW s49 _ by unfold rdW MachineState.getMem; rw [hm50],
          hfr_S _ (hlt64_d 4 (by decide)) (by omega), hfr_MU _ (hlt64_d 4 (by decide)) (by omega),
          hfr_D _ (hlt64_d 4 (by decide)) (by omega), hfr_nuS _ (hlt64_d 4 (by decide)) (by omega),
          show rdW s39 _ = rdW s37 _ by unfold rdW MachineState.getMem; rw [hm39, hm38],
          hfr_nuB _ (hlt64_d 4 (by decide)) (by omega),
          show rdW s36 _ = rdW s33 _ by unfold rdW MachineState.getMem; rw [hm36, hm35, hm34],
          hfr_detS _ (hlt64_d 4 (by decide)) (by omega),
          show rdW s32 _ = rdW s30 _ by unfold rdW MachineState.getMem; rw [hm32, hm31],
          hfr_detB _ (hlt64_d 4 (by decide)) (by omega),
          show rdW s29 _ = rdW s22 _ by unfold rdW MachineState.getMem; rw [hm29, hm28, hm27, hm26, hm25, hm24, hm23],
          hfr_LMU _ (hlt64_d 4 (by decide)) (by omega), hfr_LD _ (hlt64_d 4 (by decide)) (by omega)]
      exact hw_P
    · rw [show rdW s50 _ = rdW s49 _ by unfold rdW MachineState.getMem; rw [hm50],
          hfr_S _ (hlt64_d 5 (by decide)) (by omega), hfr_MU _ (hlt64_d 5 (by decide)) (by omega),
          hfr_D _ (hlt64_d 5 (by decide)) (by omega), hfr_nuS _ (hlt64_d 5 (by decide)) (by omega),
          show rdW s39 _ = rdW s37 _ by unfold rdW MachineState.getMem; rw [hm39, hm38],
          hfr_nuB _ (hlt64_d 5 (by decide)) (by omega),
          show rdW s36 _ = rdW s33 _ by unfold rdW MachineState.getMem; rw [hm36, hm35, hm34],
          hfr_detS _ (hlt64_d 5 (by decide)) (by omega),
          show rdW s32 _ = rdW s30 _ by unfold rdW MachineState.getMem; rw [hm32, hm31],
          hfr_detB _ (hlt64_d 5 (by decide)) (by omega),
          show rdW s29 _ = rdW s22 _ by unfold rdW MachineState.getMem; rw [hm29, hm28, hm27, hm26, hm25, hm24, hm23],
          hfr_LMU _ (hlt64_d 5 (by decide)) (by omega)]
      exact hw_LD
    · rw [show rdW s50 _ = rdW s49 _ by unfold rdW MachineState.getMem; rw [hm50],
          hfr_S _ (hlt64_d 6 (by decide)) (by omega), hfr_MU _ (hlt64_d 6 (by decide)) (by omega),
          hfr_D _ (hlt64_d 6 (by decide)) (by omega), hfr_nuS _ (hlt64_d 6 (by decide)) (by omega),
          show rdW s39 _ = rdW s37 _ by unfold rdW MachineState.getMem; rw [hm39, hm38],
          hfr_nuB _ (hlt64_d 6 (by decide)) (by omega),
          show rdW s36 _ = rdW s33 _ by unfold rdW MachineState.getMem; rw [hm36, hm35, hm34],
          hfr_detS _ (hlt64_d 6 (by decide)) (by omega),
          show rdW s32 _ = rdW s30 _ by unfold rdW MachineState.getMem; rw [hm32, hm31],
          hfr_detB _ (hlt64_d 6 (by decide)) (by omega),
          show rdW s29 _ = rdW s22 _ by unfold rdW MachineState.getMem; rw [hm29, hm28, hm27, hm26, hm25, hm24, hm23]]
      exact hw_LMU
    · rw [show rdW s50 _ = rdW s49 _ by unfold rdW MachineState.getMem; rw [hm50],
          hfr_S _ (hlt64_d 7 (by decide)) (by omega), hfr_MU _ (hlt64_d 7 (by decide)) (by omega),
          hfr_D _ (hlt64_d 7 (by decide)) (by omega), hfr_nuS _ (hlt64_d 7 (by decide)) (by omega),
          show rdW s39 _ = rdW s37 _ by unfold rdW MachineState.getMem; rw [hm39, hm38],
          hfr_nuB _ (hlt64_d 7 (by decide)) (by omega),
          show rdW s36 _ = rdW s33 _ by unfold rdW MachineState.getMem; rw [hm36, hm35, hm34],
          hfr_detS _ (hlt64_d 7 (by decide)) (by omega),
          show rdW s32 _ = rdW s30 _ by unfold rdW MachineState.getMem; rw [hm32, hm31]]
      rw [hw_detB]; exact hx5_detB
    · rw [show rdW s50 _ = rdW s49 _ by unfold rdW MachineState.getMem; rw [hm50],
          hfr_S _ (hlt64_d 8 (by decide)) (by omega), hfr_MU _ (hlt64_d 8 (by decide)) (by omega),
          hfr_D _ (hlt64_d 8 (by decide)) (by omega), hfr_nuS _ (hlt64_d 8 (by decide)) (by omega),
          show rdW s39 _ = rdW s37 _ by unfold rdW MachineState.getMem; rw [hm39, hm38],
          hfr_nuB _ (hlt64_d 8 (by decide)) (by omega),
          show rdW s36 _ = rdW s33 _ by unfold rdW MachineState.getMem; rw [hm36, hm35, hm34]]
      rw [hw_detS, hx5_32, hx5_31]; exact svp_const_detStride
    · rw [show rdW s50 _ = rdW s49 _ by unfold rdW MachineState.getMem; rw [hm50],
          hfr_S _ (hlt64_d 9 (by decide)) (by omega), hfr_MU _ (hlt64_d 9 (by decide)) (by omega),
          hfr_D _ (hlt64_d 9 (by decide)) (by omega), hfr_nuS _ (hlt64_d 9 (by decide)) (by omega),
          show rdW s39 _ = rdW s37 _ by unfold rdW MachineState.getMem; rw [hm39, hm38]]
      rw [hw_nuB]; exact hx5_nuB
    · rw [show rdW s50 _ = rdW s49 _ by unfold rdW MachineState.getMem; rw [hm50],
          hfr_S _ (hlt64_d 10 (by decide)) (by omega), hfr_MU _ (hlt64_d 10 (by decide)) (by omega),
          hfr_D _ (hlt64_d 10 (by decide)) (by omega)]
      rw [hw_nuS, hx5_39, hx5_38]; exact svp_const_detStride
    · rw [show rdW s50 _ = rdW s49 _ by unfold rdW MachineState.getMem; rw [hm50],
          hfr_S _ (hlt64_d 11 (by decide)) (by omega), hfr_MU _ (hlt64_d 11 (by decide)) (by omega), hw_D]
      unfold caPtr CA_D_FP_OFF; congr 1
    · rw [show rdW s50 _ = rdW s49 _ by unfold rdW MachineState.getMem; rw [hm50],
          hfr_S _ (hlt64_d 12 (by decide)) (by omega), hw_MU]
      unfold caPtr CA_MU_FP_OFF; congr 1
    · rw [show rdW s50 _ = rdW s49 _ by unfold rdW MachineState.getMem; rw [hm50], hw_S]
      unfold caPtr CA_COMP_SCR_OFF; congr 1
  -- Call `cellLayout64ToCholesky_spec` (`49 → 50`)!
  have hret50_al : (pcAt (base + 50)).toNat % 4 = 0 := by
    unfold pcAt; rw [bv64_toNat_eq (by unfold base w14EntryBase LBL_w6_entry w14OffDualSvp; omega)]; omega
  obtain ⟨sf, rcb, hpcf, hcsf, hmodf, hD_sf, hMU_sf⟩ :=
    cellLayout64ToCholesky_spec hslCB hc_ok1 hdesc_s50
      (by unfold w14EntryBase LBL_w6_entry w14OffLib w14OffCellBareiss; omega) hret50_al
      hp50 (by rw [hx1_50])
      ((hr50 .x10 (by decide)).trans ((hr4649 .x10 (by decide) (by decide)).trans ((hr4346 .x10 (by decide) (by decide)).trans
        ((hr4043 .x10 (by decide) (by decide)).trans ((hkeep_40 .x10 (by simp)).trans hx10_s7)))))
  have r_pre : GuardedRuns regs1 (w6Image cfg1) s0 s50 50 50 :=
    (((((((((((((((((((((((((hr0_7.thenDo r79).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14).thenDo r15).thenDo r16).thenDo r1618).thenDo r1820).thenDo r2022).thenDo r23).thenDo r24).thenDo r25).thenDo r26).thenDo r27).thenDo r28).thenDo r29).thenDo r30).thenDo r31).thenDo r32).thenDo r33).thenDo r34).thenDo r35).thenDo r36).thenDo r37 |>.thenDo r38 |>.thenDo r39 |>.thenDo r40 |>.thenDo r4043 |>.thenDo r4346 |>.thenDo r4649 |>.thenDo r49
  have hqq : q * q ≤ 180 * 180 := Nat.mul_le_mul (by unfold W14_MAX_Q at hq; omega) (by unfold W14_MAX_Q at hq; omega)
  have hmod_sub : ∀ addr, c.ModRange addr → caPtr heap1 0 ≤ addr ∧ addr < caPtr heap1 COMP_ARENA_BYTES := by
    intro addr hm
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp only [c, w14CellBareissCfg] at h1 h2; unfold caPtr CA_D_FP_OFF W14_L_D COMP_ARENA_BYTES W14_MAX_Q at *; omega
    · dsimp only [c, w14CellBareissCfg] at h1 h2; unfold caPtr CA_MU_FP_OFF W14_L_INV COMP_ARENA_BYTES W14_MAX_Q at *; omega
    · dsimp only [c, w14CellBareissCfg] at h1 h2
      have hscW := w14CellBareissScratch_le
      unfold caPtr CA_COMP_SCR_OFF CA_COMP_SCR_WORDS COMP_ARENA_BYTES at *; omega
  simp only [← hheap_eq] at hdet_v hnu_v
  refine ⟨sf, (GuardedRunsLe.of_exact r_pre).thenDo rcb, hpcf,
    (hcsf .x24 (by right; simp [IsCalleeSaved])).trans
      ((hr50 .x24 (by decide)).trans ((hr4649 .x24 (by decide) (by decide)).trans ((hr4346 .x24 (by decide) (by decide)).trans
        ((hr4043 .x24 (by decide) (by decide)).trans ((hkeep_40 .x24 (by simp)).trans hx24_s7))))),
    (hcsf .x26 (by right; simp [IsCalleeSaved])).trans
      ((hr50 .x26 (by decide)).trans ((hr4649 .x26 (by decide) (by decide)).trans ((hr4346 .x26 (by decide) (by decide)).trans
        ((hr4043 .x26 (by decide) (by decide)).trans ((hkeep_40 .x26 (by simp)).trans hx26_s7))))),
    (hcsf .x27 (by right; simp [IsCalleeSaved])).trans
      ((hr50 .x27 (by decide)).trans ((hr4649 .x27 (by decide) (by decide)).trans ((hr4346 .x27 (by decide) (by decide)).trans
        ((hr4043 .x27 (by decide) (by decide)).trans ((hkeep_40 .x27 (by simp)).trans hx27_s7))))),
    by rw [hmodf.rdW_eq (by unfold W6_BASE_OFF; omega)
          (fun hm => by have := hmod_sub _ hm; unfold caPtr W6_BASE_OFF at *; omega)]; exact hs50_ra_saved,
    fun addr ha hne hdisj => by
      rw [hmodf.rdW_eq ha (fun hm => by have := hmod_sub _ hm; omega)]
      exact hs50_rd_out addr ha hne (by rcases hdisj with h | h; exact Or.inl h; right; unfold caPtr COMP_ARENA_BYTES at *; omega),
    fun i hi => by
      have h1 := hD_sf i hi
      rw [show cellIntVal s50 (c.detPtr (c.a + i + 1)) = _ from hdet_v (i + 1) (by omega),
          show cellIntVal s50 (c.detPtr (c.a + i)) = _ from hdet_v i (by omega)] at h1
      simp only [Int.natAbs_natCast] at h1
      exact h1,
    fun i j hj hi => by
      have h1 := hMU_sf i j hj hi
      rw [show cellIntVal s50 (c.nuPtr (c.a + i) (c.a + j)) = _ from hnu_v i j hj hi,
          show cellIntVal s50 (c.detPtr (c.a + j + 1)) = _ from hdet_v (j + 1) (by omega)] at h1
      simp only [Int.natAbs_natCast] at h1
      exact h1⟩

/-- **Stage 1 Master Theorem (`0..58` → `59` or `343`):**
Runs `CellBareiss` + 1-shift `w14StrimScan`, stores `CTRL_DP_SSTART := s_trim`, `CTRL_DP_KP := q - s_trim`,
and branches to `343` if `q - s_trim < 2` else `59`, preserving host `CellLayout64` bit-for-bit! -/
theorem w14_dual_svp_stage1_at {maxDim S a b p k n pos q : Nat} {cfg1 : W6Config}
    {st0 : Core.State n n} {vals0 : Heap} {s0 : State} {retPC : Word}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hq2 : 2 ≤ q) (hq : q ≤ W14_MAX_Q) (hposq : pos + q ≤ n)
    (hslSvp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualSvp) (w14DualSvpModeBCode (w14EntryBase cfg1)))
    (hslLib : W14LibSlices (w6Image cfg1) (w14EntryBase cfg1 + w14OffLib))
    (hpc : s0.pc = pcAt (w14EntryBase cfg1 + w14OffDualSvp))
    (hra : s0.getReg .x1 = retPC)
    (hx28 : s0.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx29 : s0.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hctrlA : s0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_DP_A) = BitVec.ofNat 64 pos)
    (hctrlQ : s0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_DP_Q) = BitVec.ofNat 64 q)
    (hreal : Realizes s0 (w6Heap cfg1 p k a b) vals0)
    (hview : Controller64.NativeView (project vals0) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hred : PrefixSizeReduced st0.b (pos + q))
    (hceil : ∀ j < n, caBSq st0 0 j ≤ (2 : ℝ) ^ (1020 : Nat)) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    let base := w14EntryBase cfg1 + w14OffDualSvp
    let c := w14CellBareissCfg heap1 pos q
    ∃ sf : State, ∃ s_trim : Nat,
      GuardedRunsLe regs1 (w6Image cfg1) s0 sf
        (70 + cellBareissCyc q W14_L_IN W14_P_WORDS W14_L_D W14_L_INV + q * (10 + 15 * W14_L_D))
        (71 + cellBareissCyc q W14_L_IN W14_P_WORDS W14_L_D W14_L_INV + q * (10 + 15 * W14_L_D)) ∧
      s_trim < q ∧
      sf.pc = (if q - s_trim < 2 then pcAt (base + 343) else pcAt (base + 59)) ∧
      sf.getReg .x10 = BitVec.ofNat 64 s_trim ∧
      sf.getReg .x11 = BitVec.ofNat 64 (q - s_trim) ∧
      sf.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) ∧
      sf.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      sf.getReg .x27 = BitVec.ofNat 64 heap1 ∧
      rdW sf (heap1 + W6_BASE_OFF + 304) = retPC ∧
      rdW sf (heap1 + W6_BASE_OFF + 296) = BitVec.ofNat 64 s_trim ∧
      rdW sf (heap1 + W6_BASE_OFF + 336) = BitVec.ofNat 64 (q - s_trim) ∧
      (∀ addr, addr < 2 ^ 64 →
        addr ≠ heap1 + W6_BASE_OFF + 296 → addr ≠ heap1 + W6_BASE_OFF + 304 → addr ≠ heap1 + W6_BASE_OFF + 336 →
        (addr < caPtr heap1 0 ∨ caPtr heap1 COMP_ARENA_BYTES ≤ addr) →
        rdW sf addr = rdW s0 addr) ∧
      (∀ i (hi : i < q), getU sf (c.dOutPtr i) W14_L_D =
        bareissRoundU W14_P_WORDS (st0.d.get ⟨pos + i + 1, by omega⟩)
          (st0.d.get ⟨pos + i, by omega⟩)) ∧
      (∀ i j (hj : j < i) (hi : i < q),
        getS sf (c.muOutPtr i j) W14_L_INV =
          bareissRoundS W14_P_WORDS ((st0.ν.getRow ⟨pos + i, by omega⟩).get ⟨pos + j, by omega⟩)
            (st0.d.get ⟨pos + j + 1, by omega⟩) ∧
        getS sf (c.muOutPtr j i) W14_L_INV =
          bareissRoundS W14_P_WORDS ((st0.ν.getRow ⟨pos + i, by omega⟩).get ⟨pos + j, by omega⟩)
            (st0.d.get ⟨pos + j + 1, by omega⟩)) ∧
      (∀ i < s_trim, 2 * getU sf (c.dOutPtr i) W14_L_D < getU sf (c.dOutPtr (q - 1)) W14_L_D) ∧
      getU sf (c.dOutPtr (q - 1)) W14_L_D ≤ 2 * getU sf (c.dOutPtr s_trim) W14_L_D := by
  intro heap1 regs1 base c
  have hregs_eq : regs1 = dimensionRegions p k (w6Image cfg1) S a b := w6ExtRegs_zero cfg1 hw.hoff0 p k S a b
  have hheap_eq : heap1 = riscvDimensionOutputBase p k + outputBytes p k a b := by
    unfold heap1 w6Heap; rw [hw.hoff0, Nat.add_zero]
  have hscr_le := hw.w14_scratch_le hkp hp
  have hsp_lt := hw.w14_space_lt hkp hp
  have hbeta180 : cfg1.beta ≤ 180 := hw.hs1.cfg_valid.2.2.2.2.2.2.1
  have hctrl_buf : ∀ off (hoff : off + 8 ≤ W6_EXTRA_BYTES) (hal : off % 8 = 0) (w : Bool),
      BufOk regs1 (w6Image cfg1) (heap1 + W6_BASE_OFF + off) 1 w := fun off hoff hal w => by
    rw [hregs_eq, hheap_eq]
    have heq : riscvDimensionOutputBase p k + outputBytes p k a b + W6_BASE_OFF + off =
        (riscvDimensionOutputBase p k + outputBytes p k a b) + (W6_BASE_OFF + off) := by omega
    rw [heq]
    have hwb8 : W6_BASE_OFF % 8 = 0 := by decide
    have htot := w14TotalScratchBytes_val
    have hsc : CellLayout64.scratchBytes = 297132359760 := by decide
    have hex := w6_extra_bytes_val
    exact w14_scratch_bufOk hscr_le (by omega) (by unfold W6_BASE_OFF; omega) (by rw [← hheap_eq]; exact hsp_lt)
  have hf : ∀ idx (hi : idx < 216) (st : State), st.pc = pcAt (base + idx) →
      fetch (w6Image cfg1) st = some ((w14DualSvpModeBCode 0)[idx]'(by rw [w14DualSvpModeBCode_length]; omega)) :=
    fun idx hi st hp => by rw [← svp_p0_idx_eq (w14EntryBase cfg1) idx hi]; exact fetch_svp_p0 hslSvp hi hp
  obtain ⟨s50, r50, hp50, hx24_50, hx26_50, hx27_50, hra50, hmem50, hD50, hMU50⟩ :=
    w14_svp_stage1a_cb hw hkp hp hn hq2 hq hposq hslSvp hslLib.slCellBareiss hpc hra hx28 hx29 hctrlA hctrlQ hreal hview hbdry hred hceil
  -- `50..54`: call `w14StrimScan(ca_D_fp, q, 24)`!
  obtain ⟨s52, r5052, hp52, hm52, hx10_52, hr5052⟩ := step_lui_add_ex (hf 50 (by decide) s50 hp50) (hf 51 (by decide))
    hp50 (by decide) (by decide) (by decide) hx24_50 (by decide)
  obtain ⟨s53, r53, hp53, hm53, hx11_53, hr53⟩ := step_ld_buf_ex (regions := regs1) (hf 52 (by decide) s52 hp52) hp52
    (hctrl_buf 328 (by decide) (by decide) false) (i := 0) (by decide)
    (by rw [hr5052 .x26 (by decide) (by decide), hx26_50, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨s54, r54, hp54, hm54, hx12_54, hr54⟩ := step_li12_ex (regions := regs1) (hf 53 (by decide) s53 hp53) hp53 (by decide)
  have hjl54 : pcAt (base + 54) + signExtend21 (relJalOff 3087 1) = pcAt (w14EntryBase cfg1 + w14OffLib + w14OffStrim) := by
    have h1 : base + 54 = w14EntryBase cfg1 + 3087 := by unfold base w14OffDualSvp; omega
    have h2 : w14EntryBase cfg1 + w14OffLib + w14OffStrim = w14EntryBase cfg1 + 1 := by unfold w14OffLib w14OffStrim; omega
    rw [h1, h2]; exact svp_pcAt_jl (w14EntryBase cfg1) rfl (by decide) (by decide)
  obtain ⟨s55, r55, hp55, hm55, hx1_55, hr55⟩ := step_jal_ex (regions := regs1) (hf 54 (by decide) s54 hp54) hp54 hjl54 (by decide)
  have hm55_50 : s55.mem = s50.mem := hm55.trans (hm54.trans (hm53.trans hm52))
  have htot_val := w14TotalScratchBytes_val
  have hca_val := ca_base_off_val
  have hsc_val : CellLayout64.scratchBytes = 297132359760 := by decide
  have hex_val := w6_extra_bytes_val
  have hx11_q : s55.getReg .x11 = BitVec.ofNat 64 q := by
    rw [hr55 .x11 (by decide), hr54 .x11 (by decide), hx11_53, Nat.mul_zero, Nat.add_zero]
    rw [show rdW s52 _ = rdW s50 _ by unfold rdW MachineState.getMem; rw [hm52]]
    rw [hmem50 _ (by unfold W6_BASE_OFF; omega) (by omega)
          (Or.inl (by unfold caPtr W6_BASE_OFF; omega))]
    change s0.getMem (BitVec.ofNat 64 (heap1 + W6_BASE_OFF + 328)) = _
    rw [show BitVec.ofNat 64 (heap1 + W6_BASE_OFF + 328) = w6CtrlAddr heap1 CTRL_DP_Q by
      rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_DP_Q; rfl]
    exact hctrlQ
  have hD_buf : BufOk regs1 (w6Image cfg1) (caPtr heap1 CA_D_FP_OFF) (q * W14_L_D) false := by
    rw [hregs_eq, hheap_eq]
    exact w14_arena_bufOk hscr_le (by decide) (by unfold CA_D_FP_OFF W14_L_D COMP_ARENA_BYTES W14_MAX_Q at *; omega)
      (by rw [← hheap_eq]; exact hsp_lt)
  have hret55_al : (pcAt (base + 55)).toNat % 4 = 0 := by
    unfold pcAt; rw [bv64_toNat_eq (by unfold base w14EntryBase LBL_w6_entry w14OffDualSvp; omega)]; omega
  obtain ⟨st, s_trim, rst, hpt, hmt, hcs_t, hx10_t, hx11_t, hst_lt, hst_prev, hst_ge⟩ :=
    w14StrimScan_spec hslLib.slStrim hD_buf (by omega) (by decide) (by unfold W14_MAX_Q at hq; omega) (by decide)
      hret55_al hp55 (by rw [hx1_55])
      (by rw [hr55 .x10 (by decide), hr54 .x10 (by decide), hr53 .x10 (by decide), hx10_52]; unfold caPtr CA_D_FP_OFF; refine congrArg (BitVec.ofNat 64) ?_; omega)
      hx11_q (by rw [hr55 .x12 (by decide), hx12_54]; decide)
  have hmt_50 : st.mem = s50.mem := hmt.trans hm55_50
  have hkeep_t : ∀ r, r = .x24 ∨ r = .x26 ∨ r = .x27 → st.getReg r = s50.getReg r := fun r hr => by
    have hcs : IsFullCalleeSaved r := by rcases hr with rfl|rfl|rfl <;> (right; simp [IsCalleeSaved])
    have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl <;> decide
    exact (hcs_t r hcs).trans ((hr55 r hne.1).trans ((hr54 r hne.2.2.2.2).trans ((hr53 r hne.2.2.2.1).trans (hr5052 r hne.2.1 hne.2.2.1))))
  -- `55..58`: store `CTRL_DP_SSTART := s_trim`, `CTRL_DP_KP := q - s_trim`, `BLTU x11, 2 → 343`!
  obtain ⟨u1, ru1, hpu1, hwu1, hfru1, hru1⟩ := step_sd_buf_ex (regions := regs1) (hf 55 (by decide) st hpt) hpt
    (hctrl_buf 296 (by decide) (by decide) true) (i := 0) (by decide)
    (by rw [hkeep_t .x26 (by simp), hx26_50, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨u2, ru2, hpu2, hwu2, hfru2, hru2⟩ := step_sd_buf_ex (regions := regs1) (hf 56 (by decide) u1 hpu1) hpu1
    (hctrl_buf 336 (by decide) (by decide) true) (i := 0) (by decide)
    (by rw [hru1 .x26, hkeep_t .x26 (by simp), hx26_50, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨u3, ru3, hpu3, hmu3, hx5_u3, hru3⟩ := step_li12_ex (regions := regs1) (hf 57 (by decide) u2 hpu2) hpu2 (by decide)
  have hx11_u3 : u3.getReg .x11 = BitVec.ofNat 64 (q - s_trim) := by
    rw [hru3 .x11 (by decide), hru2 .x11, hru1 .x11, hx11_t]
  have hx5_u3' : u3.getReg .x5 = BitVec.ofNat 64 2 := by rw [hx5_u3]; decide
  have hu3_fin : ∃ sf : State, GuardedRuns regs1 (w6Image cfg1) u3 sf 1 1 ∧ sf.mem = u3.mem ∧
      sf.pc = (if q - s_trim < 2 then pcAt (base + 343) else pcAt (base + 59)) ∧
      ∀ r, sf.getReg r = u3.getReg r := by
    by_cases hlt : q - s_trim < 2
    · obtain ⟨sf, rf, hpf, hmf, hrf⟩ := step_bltu_taken_ex (regions := regs1) (hf 58 (by decide) u3 hpu3) hpu3
        (by rw [hx11_u3, hx5_u3', bv64_toNat_eq (by unfold W14_MAX_Q at hq; omega), bv64_toNat_eq (by decide)]; exact hlt)
        (svp_pcAt_br base rfl (by decide) (by decide))
      exact ⟨sf, rf, hmf, by rw [if_pos hlt]; exact hpf, hrf⟩
    · obtain ⟨sf, rf, hpf, hmf, hrf⟩ := step_bltu_nt_ex (regions := regs1) (hf 58 (by decide) u3 hpu3) hpu3
        (by rw [hx11_u3, hx5_u3', bv64_toNat_eq (by unfold W14_MAX_Q at hq; omega), bv64_toNat_eq (by unfold W14_MAX_Q at hq; omega)]; omega)
      exact ⟨sf, rf, hmf, by rw [if_neg hlt]; simpa only [Nat.add_assoc] using hpf, hrf⟩
  obtain ⟨sf, rbr, hmf_u3, hpcf, hrf⟩ := hu3_fin
  have r_tot := ((r50.thenDo (GuardedRunsLe.of_exact (((r5052.thenDo r53).thenDo r54).thenDo r55))).thenDo rst).thenDo
    (GuardedRunsLe.of_exact (((ru1.thenDo ru2).thenDo ru3).thenDo rbr))
  have hmem_sf_50 : ∀ addr, addr < 2 ^ 64 → addr ≠ heap1 + W6_BASE_OFF + 296 → addr ≠ heap1 + W6_BASE_OFF + 336 →
      rdW sf addr = rdW s50 addr := fun addr ha h1 h2 => by
    rw [show rdW sf addr = rdW u2 addr by unfold rdW MachineState.getMem; rw [hmf_u3, hmu3],
        hfru2 addr ha (by omega), hfru1 addr ha (by omega)]
    unfold rdW MachineState.getMem; rw [hmt_50]
  have hD_sf : ∀ i < q, getU sf (c.dOutPtr i) W14_L_D = getU s50 (c.dOutPtr i) W14_L_D := fun i hi =>
    getU_congr fun l hl => hmem_sf_50 _ (by dsimp only [c, w14CellBareissCfg, CellBareissCfg.dOutPtr]; unfold caPtr CA_D_FP_OFF W14_L_D W14_MAX_Q at *; omega)
      (by dsimp only [c, w14CellBareissCfg, CellBareissCfg.dOutPtr]; unfold caPtr CA_D_FP_OFF W6_BASE_OFF; omega)
      (by dsimp only [c, w14CellBareissCfg, CellBareissCfg.dOutPtr]; unfold caPtr CA_D_FP_OFF W6_BASE_OFF; omega)
  have hMU_sf : ∀ r col, r < q → col < q → getS sf (c.muOutPtr r col) W14_L_INV = getS s50 (c.muOutPtr r col) W14_L_INV := fun r col hr hcol =>
    getS_congr fun l hl => hmem_sf_50 _ (by dsimp only [c, w14CellBareissCfg, CellBareissCfg.muOutPtr]; have hq180 : q ≤ 180 := hq; have hmul : r * q ≤ 180 * 180 := Nat.mul_le_mul (by omega) hq180; unfold caPtr CA_MU_FP_OFF W14_L_INV at *; omega)
      (by dsimp only [c, w14CellBareissCfg, CellBareissCfg.muOutPtr]; unfold caPtr CA_MU_FP_OFF W6_BASE_OFF; omega)
      (by dsimp only [c, w14CellBareissCfg, CellBareissCfg.muOutPtr]; unfold caPtr CA_MU_FP_OFF W6_BASE_OFF; omega)
  refine ⟨sf, s_trim, r_tot.mono (by omega) (by omega), hst_lt, hpcf,
    by rw [hrf .x10, hru3 .x10 (by decide), hru2 .x10, hru1 .x10, hx10_t],
    by rw [hrf .x11, hx11_u3],
    by rw [hrf .x24, hru3 .x24 (by decide), hru2 .x24, hru1 .x24, hkeep_t .x24 (by simp), hx24_50],
    by rw [hrf .x26, hru3 .x26 (by decide), hru2 .x26, hru1 .x26, hkeep_t .x26 (by simp), hx26_50],
    by rw [hrf .x27, hru3 .x27 (by decide), hru2 .x27, hru1 .x27, hkeep_t .x27 (by simp), hx27_50],
    by rw [hmem_sf_50 _ (by unfold W6_BASE_OFF; omega) (by omega) (by omega)]; exact hra50,
    by rw [show rdW sf _ = rdW u2 _ by unfold rdW MachineState.getMem; rw [hmf_u3, hmu3],
           hfru2 _ (by unfold W6_BASE_OFF; omega) (by omega)]
       simpa only [Nat.mul_zero, Nat.add_zero, hx10_t] using hwu1,
    by rw [show rdW sf _ = rdW u2 _ by unfold rdW MachineState.getMem; rw [hmf_u3, hmu3]]
       simpa only [Nat.mul_zero, Nat.add_zero, hru1 .x11, hx11_t] using hwu2,
    fun addr ha h1 h2 h3 hdisj => (hmem_sf_50 addr ha h1 h3).trans (hmem50 addr ha h2 hdisj),
    fun i hi => (hD_sf i hi).trans (hD50 i hi),
    fun i j hj hi => ⟨(hMU_sf i j hi (by omega)).trans (hMU50 i j hj hi).1,
                      (hMU_sf j i (by omega) hi).trans (hMU50 i j hj hi).2⟩,
    fun i hi => by
      have h1 := hst_prev i hi
      have heq_i : getU s55 (caPtr heap1 CA_D_FP_OFF + 8 * (i * W14_L_D)) W14_L_D = getU sf (c.dOutPtr i) W14_L_D := by
        rw [hD_sf i (by omega)]; exact getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm55_50]
      have heq_l : getU s55 (caPtr heap1 CA_D_FP_OFF + 8 * ((q - 1) * W14_L_D)) W14_L_D = getU sf (c.dOutPtr (q - 1)) W14_L_D := by
        rw [hD_sf (q - 1) (by omega)]; exact getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm55_50]
      rwa [heq_i, heq_l] at h1,
    by
      have h1 := hst_ge
      have heq_s : getU s55 (caPtr heap1 CA_D_FP_OFF + 8 * (s_trim * W14_L_D)) W14_L_D = getU sf (c.dOutPtr s_trim) W14_L_D := by
        rw [hD_sf s_trim hst_lt]; exact getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm55_50]
      have heq_l : getU s55 (caPtr heap1 CA_D_FP_OFF + 8 * ((q - 1) * W14_L_D)) W14_L_D = getU sf (c.dOutPtr (q - 1)) W14_L_D := by
        rw [hD_sf (q - 1) (by omega)]; exact getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm55_50]
      rwa [heq_s, heq_l] at h1⟩

/-! ## Section 3: Pure-Math Mode B Perturbation Certificate (`2 ≤ k' ≤ q ≤ 64`, `W14_P_WORDS = 5`) -/

/-- Exact arithmetic helper: `roundShiftWords x sh` error is `≤ 1 / 2` in shifted units, and
`|roundShiftWords x sh| ≤ |x| / 2^(64*sh) + 1`. -/
theorem roundShiftWords_abs_le (x : Int) (sh : Nat) :
    |(roundShiftWords x sh : ℝ) - (x : ℝ) / (2 : ℝ) ^ (64 * sh)| ≤ 1 / 2 :=
  roundShiftWords_real_err x sh

/-- `CompRoundFit` + `Z'.det ≠ 0` + `|Z' i j| < 2^56` + `‖action E_fp‖ ≤ 2^{-73}` +
`‖action F_eff‖ ≤ 2^{-31}` + `((1+η_tot)/(1-η_tot))^2 * (1 + 1/16384) ≤ exp(4096 / D24)`
for ALL `2 ≤ k' ≤ q ≤ 64` on a `99/100`-LLL block with `caBSq ∈ [2^{-245}, 2^{1000}]`! -/
theorem w14_modeB_perturbation_bounds {k' : Nat} (hk2 : 2 ≤ k') (hk64 : k' ≤ 64)
    {r_rev d_real : Fin k' → ℝ} {D_fp_rev : Fin k' → Nat} {d_min_fp : Nat}
    {T_hat G_inv M_rev R F_round E_acc : Square k'} {Z' : IntMat k'}
    {d_fn : Nat → Int} {uhi_fn ulo_fn : Nat → Nat → Int}
    (hr_pos : ∀ i, 0 < r_rev i)
    (hspread : ∀ i j : Fin k', (r_rev i) ^ 2 / (r_rev j) ^ 2 ≤ (2 : ℝ) ^ (32 : Nat))
    (hD_pos : ∀ i, 0 < D_fp_rev i) (hdmin_pos : 0 < d_min_fp)
    (hdmin_le : ∀ i, d_min_fp ≤ D_fp_rev i)
    (hD_rel : ∀ i, (1 - (2 : ℝ) ^ (-76 : Int)) * (r_rev i) ^ 2 ≤ (D_fp_rev i : ℝ) / (2 : ℝ) ^ (320 : Nat) ∧
      (D_fp_rev i : ℝ) / (2 : ℝ) ^ (320 : Nat) ≤ (1 + (2 : ℝ) ^ (-76 : Int)) * (r_rev i) ^ 2)
    (hdmin_ex : ∃ i0 : Fin k', D_fp_rev i0 = d_min_fp)
    (hd_fn_eq : ∀ i : Fin k', d_real i = (d_fn i.val : ℝ) / (2 : ℝ) ^ (128 : Nat))
    (hd_scale : ∀ i : Fin k',
      let d_ideal := ((W14_H_MAG : Nat) : ℝ) * Real.sqrt ((d_min_fp : ℝ) / (D_fp_rev i : ℝ))
      d_real i ≤ d_ideal ∧ |d_real i / d_ideal - 1| ≤ Real.sqrt ((D_fp_rev i : ℝ) / (d_min_fp : ℝ)) / (2 : ℝ) ^ (128 : Nat))
    (hTtri : T_hat.IsUpperTriangular) (hTdiag : ∀ i, T_hat i i = 1)
    (hTsize : ∀ i j : Fin k', i < j → |T_hat i j| ≤ 1 / 2)
    (huhi_eq : ∀ i j : Fin k', i < j → T_hat i j = (uhi_fn i.val j.val : ℝ) / (2 : ℝ) ^ (320 : Nat))
    (hulo_eq : ∀ i j, i < k' → j < k' → i < j → ulo_fn i j = roundShiftWords (uhi_fn i j) 4)
    (hG_strict : ∀ a b : Fin k', b ≤ a → G_inv a b = 0)
    (hG_def : G_inv = Matrix.diagonal (fun i => (r_rev i)⁻¹) * (M_rev⁻¹ * R * T_hat⁻¹) * Matrix.diagonal r_rev)
    (hconv : ∀ a b : Fin k', a < b →
      let d := b.val - a.val
      |(M_rev⁻¹ * R * T_hat⁻¹) a b| ≤
        (((k' : ℝ) / 2) * (1 / (2 * (2 : ℝ) ^ (320 : Nat))) + (1 / 2) / (2 : ℝ) ^ (320 : Nat)) *
          (((d * (d + 1) : Nat) : ℝ) / 2) * ((3 : ℝ) / 2) ^ (d - 1))
    (hFtri : F_round.IsUpperTriangular)
    (hFbd : ∀ i j : Fin k', |F_round i j| ≤ 1 / (2 * d_real j))
    (hEstrict : ∀ i j : Fin k', j ≤ i → E_acc i j = 0)
    (hEbd : ∀ i j : Fin k', i < j →
      |E_acc i j| ≤ 1 / (2 : ℝ) ^ (128 : Nat) +
        (1 / 2) * ∑ l ∈ Finset.Ico i.val j.val,
          |(ulo_fn l j.val : ℝ) / (2 : ℝ) ^ (64 : Nat) - (uhi_fn l j.val : ℝ) / (2 : ℝ) ^ (320 : Nat)|)
    (hZ'_eq : castBasis Z' = (1 + F_round) * (Matrix.diagonal d_real * T_hat) + E_acc)
    (hZ'_tri : Z'.IsUpperTriangular) :
    let s_sc : ℝ := ((W14_H_MAG : Nat) : ℝ) * Real.sqrt ((d_min_fp : ℝ) / (2 : ℝ) ^ (320 : Nat))
    let δ : Fin k' → ℝ := fun i => d_real i / (s_sc * (r_rev i)⁻¹) - 1
    let D'_hat : Square k' := s_sc⁻¹ • (Matrix.diagonal d_real * T_hat)
    let E_fp : Square k' := (1 + Matrix.diagonal δ) * (1 - G_inv)⁻¹ - 1
    let F_eff : Square k' := castBasis Z' * (s_sc • D'_hat)⁻¹ - 1
    0 < s_sc ∧
    (∀ i : Fin k', (2 : ℝ) ^ (37 : Nat) ≤ d_real i ∧ d_real i ≤ ((W14_H_MAG : Nat) : ℝ)) ∧
    (∀ i : Fin k', 0 < d_fn i.val) ∧
    Z'.det ≠ 0 ∧
    (∀ i j : Fin k', |Z' i j| < (2 : Int) ^ 56) ∧
    (∀ i : Fin k', (2 : ℝ) ^ (35 : Nat) ≤ (Z' i i : ℝ)) ∧
    (∀ i j : Fin k', i < j → |(Z' i j : ℝ)| ≤ (3 / 4 : ℝ) * (Z' i i : ℝ)) ∧
    ‖action E_fp‖ ≤ (2 : ℝ) ^ (-73 : Int) ∧
    ‖action F_eff‖ ≤ (2 : ℝ) ^ (-31 : Int) ∧
    let η_tot : ℝ := (2 : ℝ) ^ (-31 : Int) + (2 : ℝ) ^ (-73 : Int) + (2 : ℝ) ^ (-31 : Int) * (2 : ℝ) ^ (-73 : Int)
    η_tot < 1 ∧
    ((1 + η_tot) / (1 - η_tot)) ^ 2 * (1 + (1 : ℝ) / 16384) ≤ Real.exp ((4096 : ℝ) / (D24 : ℝ)) := by
  intro s_sc δ D'_hat E_fp F_eff
  have hH_val : ((W14_H_MAG : Nat) : ℝ) = (2 : ℝ) ^ (56 : Nat) - 1 := by
    unfold W14_H_MAG; norm_num
  have hH_pos : (0 : ℝ) < ((W14_H_MAG : Nat) : ℝ) := by rw [hH_val]; norm_num
  have hdmin_R : (0 : ℝ) < (d_min_fp : ℝ) := Nat.cast_pos.mpr hdmin_pos
  have hs_pos : 0 < s_sc := mul_pos hH_pos (Real.sqrt_pos.mpr (div_pos hdmin_R (by positivity)))
  -- 1. Ratio bound `D_fp_rev i / d_min_fp ≤ 2^33` and `sqrt ≤ 2^17`!
  obtain ⟨i0, hi0⟩ := hdmin_ex
  have hD_ratio : ∀ i : Fin k', (D_fp_rev i : ℝ) / (d_min_fp : ℝ) ≤ (2 : ℝ) ^ (33 : Nat) := fun i => by
    have h1 := (hD_rel i).2
    have h2 := (hD_rel i0).1
    rw [hi0] at h2
    have h3 := hspread i i0
    have hr0_sq : 0 < (r_rev i0) ^ 2 := sq_pos_of_pos (hr_pos i0)
    have h4 : (r_rev i) ^ 2 ≤ (2 : ℝ) ^ (32 : Nat) * (r_rev i0) ^ 2 := (div_le_iff₀ hr0_sq).mp h3
    rw [div_le_iff₀ hdmin_R]
    have hsc : (0 : ℝ) < (2 : ℝ) ^ (320 : Nat) := by positivity
    have h5 : (D_fp_rev i : ℝ) ≤ (1 + (2 : ℝ) ^ (-76 : Int)) * (r_rev i) ^ 2 * (2 : ℝ) ^ (320 : Nat) :=
      (div_le_iff₀ hsc).mp h1
    have h6 : (1 - (2 : ℝ) ^ (-76 : Int)) * (r_rev i0) ^ 2 * (2 : ℝ) ^ (320 : Nat) ≤ (d_min_fp : ℝ) :=
      (le_div_iff₀ hsc).mp h2
    have hc : (1 + (2 : ℝ) ^ (-76 : Int)) * (2 : ℝ) ^ (32 : Nat) ≤ (2 : ℝ) ^ (33 : Nat) * (1 - (2 : ℝ) ^ (-76 : Int)) := by norm_num
    calc (D_fp_rev i : ℝ)
        ≤ (1 + (2 : ℝ) ^ (-76 : Int)) * (r_rev i) ^ 2 * (2 : ℝ) ^ (320 : Nat) := h5
      _ ≤ (1 + (2 : ℝ) ^ (-76 : Int)) * ((2 : ℝ) ^ (32 : Nat) * (r_rev i0) ^ 2) * (2 : ℝ) ^ (320 : Nat) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num)) hsc.le
      _ = ((1 + (2 : ℝ) ^ (-76 : Int)) * (2 : ℝ) ^ (32 : Nat)) * ((r_rev i0) ^ 2 * (2 : ℝ) ^ (320 : Nat)) := by ring
      _ ≤ ((2 : ℝ) ^ (33 : Nat) * (1 - (2 : ℝ) ^ (-76 : Int))) * ((r_rev i0) ^ 2 * (2 : ℝ) ^ (320 : Nat)) :=
            mul_le_mul_of_nonneg_right hc (mul_nonneg hr0_sq.le hsc.le)
      _ = (2 : ℝ) ^ (33 : Nat) * ((1 - (2 : ℝ) ^ (-76 : Int)) * (r_rev i0) ^ 2 * (2 : ℝ) ^ (320 : Nat)) := by ring
      _ ≤ (2 : ℝ) ^ (33 : Nat) * (d_min_fp : ℝ) := mul_le_mul_of_nonneg_left h6 (by positivity)
  have hsqrt_le : ∀ i : Fin k', Real.sqrt ((D_fp_rev i : ℝ) / (d_min_fp : ℝ)) ≤ (2 : ℝ) ^ (17 : Nat) := fun i => by
    calc Real.sqrt ((D_fp_rev i : ℝ) / (d_min_fp : ℝ))
        ≤ Real.sqrt ((2 : ℝ) ^ (33 : Nat)) := Real.sqrt_le_sqrt (hD_ratio i)
      _ ≤ Real.sqrt (((2 : ℝ) ^ (17 : Nat)) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = (2 : ℝ) ^ (17 : Nat) := Real.sqrt_sq (by positivity)
  -- 2. `2^37 ≤ d_real i ≤ H` and `0 < d_fn i`!
  have hd_bounds : ∀ i : Fin k', (2 : ℝ) ^ (37 : Nat) ≤ d_real i ∧ d_real i ≤ ((W14_H_MAG : Nat) : ℝ) := fun i => by
    have hsc := hd_scale i
    have hDi_pos : (0 : ℝ) < (D_fp_rev i : ℝ) := Nat.cast_pos.mpr (hD_pos i)
    have hfrac_le1 : (d_min_fp : ℝ) / (D_fp_rev i : ℝ) ≤ 1 := (div_le_one hDi_pos).mpr (by exact_mod_cast hdmin_le i)
    have hideal_le : ((W14_H_MAG : Nat) : ℝ) * Real.sqrt ((d_min_fp : ℝ) / (D_fp_rev i : ℝ)) ≤ ((W14_H_MAG : Nat) : ℝ) := by
      have : Real.sqrt ((d_min_fp : ℝ) / (D_fp_rev i : ℝ)) ≤ 1 := by
        calc _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hfrac_le1
          _ = 1 := Real.sqrt_one
      nlinarith
    have hideal_ge : (2 : ℝ) ^ (38 : Nat) ≤ ((W14_H_MAG : Nat) : ℝ) * Real.sqrt ((d_min_fp : ℝ) / (D_fp_rev i : ℝ)) := by
      have hsq_inv : (2 : ℝ) ^ (-17 : Int) ≤ Real.sqrt ((d_min_fp : ℝ) / (D_fp_rev i : ℝ)) := by
        have h1 : (2 : ℝ) ^ (-34 : Int) ≤ (d_min_fp : ℝ) / (D_fp_rev i : ℝ) := by
          rw [le_div_iff₀ hDi_pos]
          have h2 := (div_le_iff₀ hdmin_R).mp (hD_ratio i)
          have h3 : (2 : ℝ) ^ (-34 : Int) * (2 : ℝ) ^ (33 : Nat) ≤ 1 := by norm_num
          nlinarith
        calc (2 : ℝ) ^ (-17 : Int) = Real.sqrt (((2 : ℝ) ^ (-17 : Int)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ = Real.sqrt ((2 : ℝ) ^ (-34 : Int)) := by norm_num
          _ ≤ Real.sqrt ((d_min_fp : ℝ) / (D_fp_rev i : ℝ)) := Real.sqrt_le_sqrt h1
      have hH_ge : (2 : ℝ) ^ (55 : Nat) ≤ ((W14_H_MAG : Nat) : ℝ) := by rw [hH_val]; norm_num
      have hmul := mul_le_mul hH_ge hsq_inv (by positivity) (by positivity)
      have hp : (2 : ℝ) ^ (55 : Nat) * (2 : ℝ) ^ (-17 : Int) = (2 : ℝ) ^ (38 : Nat) := by norm_num
      linarith
    have herr_le : |d_real i / (((W14_H_MAG : Nat) : ℝ) * Real.sqrt ((d_min_fp : ℝ) / (D_fp_rev i : ℝ))) - 1| ≤
        (2 : ℝ) ^ (-111 : Int) := by
      calc _ ≤ Real.sqrt ((D_fp_rev i : ℝ) / (d_min_fp : ℝ)) / (2 : ℝ) ^ (128 : Nat) := hsc.2
        _ ≤ (2 : ℝ) ^ (17 : Nat) / (2 : ℝ) ^ (128 : Nat) := div_le_div_of_nonneg_right (hsqrt_le i) (by positivity)
        _ = (2 : ℝ) ^ (-111 : Int) := by norm_num
    have hlow := (abs_le.mp herr_le).1
    have hideal_pos : 0 < ((W14_H_MAG : Nat) : ℝ) * Real.sqrt ((d_min_fp : ℝ) / (D_fp_rev i : ℝ)) := by linarith
    have hd_ge_ide : (1 - (2 : ℝ) ^ (-111 : Int)) * (((W14_H_MAG : Nat) : ℝ) * Real.sqrt ((d_min_fp : ℝ) / (D_fp_rev i : ℝ))) ≤ d_real i := by
      have h1 : 1 - (2 : ℝ) ^ (-111 : Int) ≤ d_real i / (((W14_H_MAG : Nat) : ℝ) * Real.sqrt ((d_min_fp : ℝ) / (D_fp_rev i : ℝ))) := by
        linarith only [hlow]
      exact (le_div_iff₀ hideal_pos).mp h1
    have h37 : (2 : ℝ) ^ (37 : Nat) ≤ (1 - (2 : ℝ) ^ (-111 : Int)) * (2 : ℝ) ^ (38 : Nat) := by norm_num
    exact ⟨by nlinarith, hsc.1.trans hideal_le⟩
  have hd_fn_pos : ∀ i : Fin k', 0 < d_fn i.val := fun i => by
    have h1 := (hd_bounds i).1
    rw [hd_fn_eq i] at h1
    have h2 : (0 : ℝ) < (d_fn i.val : ℝ) := by
      have hsc : (0 : ℝ) < (2 : ℝ) ^ (128 : Nat) := by positivity
      have := (le_div_iff₀ hsc).mp h1
      linarith [show (0 : ℝ) < (2 : ℝ) ^ (37 : Nat) * (2 : ℝ) ^ (128 : Nat) by positivity]
    exact_mod_cast h2
  -- 3. `|δ i| ≤ 2^{-74}`!
  have hδ_bd : ∀ i : Fin k', |δ i| ≤ (2 : ℝ) ^ (-74 : Int) := fun i => by
    have hDi_pos : (0 : ℝ) < (D_fp_rev i : ℝ) := Nat.cast_pos.mpr (hD_pos i)
    set d_id := ((W14_H_MAG : Nat) : ℝ) * Real.sqrt ((d_min_fp : ℝ) / (D_fp_rev i : ℝ))
    have hd_id_pos : 0 < d_id := mul_pos hH_pos (Real.sqrt_pos.mpr (div_pos hdmin_R hDi_pos))
    have hratio_eq : d_id / (s_sc * (r_rev i)⁻¹) = Real.sqrt ((r_rev i) ^ 2 / ((D_fp_rev i : ℝ) / (2 : ℝ) ^ (320 : Nat))) := by
      dsimp only [d_id, s_sc]
      have hsc_pos : (0 : ℝ) < (2 : ℝ) ^ (320 : Nat) := by positivity
      rw [Real.sqrt_div hdmin_R.le, Real.sqrt_div hdmin_R.le, Real.sqrt_div (sq_nonneg _), Real.sqrt_div hDi_pos.le,
          Real.sqrt_sq (hr_pos i).le]
      field_simp [hH_pos.ne', (hr_pos i).ne', (Real.sqrt_pos.mpr hdmin_R).ne', (Real.sqrt_pos.mpr hDi_pos).ne',
        (Real.sqrt_pos.mpr hsc_pos).ne']
    have hr_rel := hD_rel i
    have hD_sc_pos : 0 < (D_fp_rev i : ℝ) / (2 : ℝ) ^ (320 : Nat) := div_pos hDi_pos (by positivity)
    have hsq_lo : (1 + (2 : ℝ) ^ (-76 : Int))⁻¹ ≤ (r_rev i) ^ 2 / ((D_fp_rev i : ℝ) / (2 : ℝ) ^ (320 : Nat)) := by
      rw [le_div_iff₀ hD_sc_pos, inv_mul_le_iff₀ (by positivity)]
      linarith [hr_rel.2]
    have hsq_hi : (r_rev i) ^ 2 / ((D_fp_rev i : ℝ) / (2 : ℝ) ^ (320 : Nat)) ≤ (1 - (2 : ℝ) ^ (-76 : Int))⁻¹ := by
      rw [div_le_iff₀ hD_sc_pos, inv_mul_eq_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 1 - (2 : ℝ) ^ (-76 : Int))]
      linarith [hr_rel.1]
    have hsqrt_lo : 1 - (2 : ℝ) ^ (-75 : Int) ≤ d_id / (s_sc * (r_rev i)⁻¹) := by
      rw [hratio_eq]
      calc 1 - (2 : ℝ) ^ (-75 : Int) = Real.sqrt ((1 - (2 : ℝ) ^ (-75 : Int)) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt ((1 + (2 : ℝ) ^ (-76 : Int))⁻¹) := Real.sqrt_le_sqrt (by norm_num)
        _ ≤ _ := Real.sqrt_le_sqrt hsq_lo
    have hsqrt_hi : d_id / (s_sc * (r_rev i)⁻¹) ≤ 1 + (2 : ℝ) ^ (-75 : Int) := by
      rw [hratio_eq]
      calc _ ≤ Real.sqrt ((1 - (2 : ℝ) ^ (-76 : Int))⁻¹) := Real.sqrt_le_sqrt hsq_hi
        _ ≤ Real.sqrt ((1 + (2 : ℝ) ^ (-75 : Int)) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 1 + (2 : ℝ) ^ (-75 : Int) := Real.sqrt_sq (by norm_num)
    have hsc_e : |d_real i / d_id - 1| ≤ (2 : ℝ) ^ (-111 : Int) := by
      calc _ ≤ Real.sqrt ((D_fp_rev i : ℝ) / (d_min_fp : ℝ)) / (2 : ℝ) ^ (128 : Nat) := (hd_scale i).2
        _ ≤ (2 : ℝ) ^ (17 : Nat) / (2 : ℝ) ^ (128 : Nat) := div_le_div_of_nonneg_right (hsqrt_le i) (by positivity)
        _ = (2 : ℝ) ^ (-111 : Int) := by norm_num
    have hprod : d_real i / (s_sc * (r_rev i)⁻¹) = (d_real i / d_id) * (d_id / (s_sc * (r_rev i)⁻¹)) := by
      field_simp [hd_id_pos.ne', hs_pos.ne', (hr_pos i).ne']
    dsimp only [δ]; rw [hprod]
    have ha := abs_le.mp hsc_e
    rw [abs_le]
    constructor <;> nlinarith
  -- 4. `‖action E_fp‖ ≤ 2^{-73}` via `unitUpperTriangular_inv_entry_bound` on `1 - G_inv`!
  have hG_bd : ∀ a b : Fin k', a < b → |G_inv a b| ≤ (2 : ℝ) ^ (-251 : Int) := fun a b hab => by
    rw [hG_def]
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    have h1 := hconv a b hab
    have hd_le : b.val - a.val ≤ 63 := by have := b.isLt; omega
    have hdd : (((b.val - a.val) * (b.val - a.val + 1) : Nat) : ℝ) / 2 ≤ 2016 := by
      have : (b.val - a.val) * (b.val - a.val + 1) ≤ 63 * 64 := Nat.mul_le_mul hd_le (by omega)
      have hR : (((b.val - a.val) * (b.val - a.val + 1) : Nat) : ℝ) ≤ 4032 := by exact_mod_cast this
      linarith
    have hpow32 : ((3 : ℝ) / 2) ^ (b.val - a.val - 1) ≤ (2 : ℝ) ^ (37 : Nat) := by
      calc ((3 : ℝ) / 2) ^ (b.val - a.val - 1) ≤ ((3 : ℝ) / 2) ^ (62 : Nat) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (2 : ℝ) ^ (37 : Nat) := by norm_num
    have hεR : (((k' : ℝ) / 2) * (1 / (2 * (2 : ℝ) ^ (320 : Nat))) + (1 / 2) / (2 : ℝ) ^ (320 : Nat)) ≤
        (2 : ℝ) ^ (-315 : Int) := by
      have hkR : (k' : ℝ) ≤ 64 := by exact_mod_cast hk64
      have hsc : (0 : ℝ) < (2 : ℝ) ^ (320 : Nat) := by positivity
      have hpow : (2 : ℝ) ^ (-315 : Int) = (2 : ℝ) ^ (5 : Nat) / (2 : ℝ) ^ (320 : Nat) := by norm_num
      rw [hpow, le_div_iff₀ hsc]
      have hrew : (((k' : ℝ) / 2) * (1 / (2 * (2 : ℝ) ^ (320 : Nat))) + (1 / 2) / (2 : ℝ) ^ (320 : Nat)) * (2 : ℝ) ^ (320 : Nat) =
          (k' : ℝ) / 4 + 1 / 2 := by
        generalize (2 : ℝ) ^ (320 : Nat) = X at hsc ⊢
        field_simp
        try ring
      rw [hrew]; linarith
    have hconv_le : |(M_rev⁻¹ * R * T_hat⁻¹) a b| ≤ (2 : ℝ) ^ (-267 : Int) := by
      have h2 := h1.trans (mul_le_mul (mul_le_mul hεR hdd (by positivity) (by positivity)) hpow32 (by positivity) (by positivity))
      have h3 : (2 : ℝ) ^ (-315 : Int) * 2016 * (2 : ℝ) ^ (37 : Nat) ≤ (2 : ℝ) ^ (-267 : Int) := by
        have h2016 : (2016 : ℝ) ≤ (2 : ℝ) ^ (11 : Nat) := by norm_num
        have hmul : (2 : ℝ) ^ (-315 : Int) * 2016 * (2 : ℝ) ^ (37 : Nat) ≤ (2 : ℝ) ^ (-315 : Int) * (2 : ℝ) ^ (11 : Nat) * (2 : ℝ) ^ (37 : Nat) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2016 (by positivity)) (by positivity)
        have heq : (2 : ℝ) ^ (-315 : Int) * (2 : ℝ) ^ (11 : Nat) * (2 : ℝ) ^ (37 : Nat) = (2 : ℝ) ^ (-267 : Int) := by
          rw [← zpow_natCast (2 : ℝ) 11, ← zpow_natCast (2 : ℝ) 37, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
          norm_num
        exact hmul.trans (le_of_eq heq)
      linarith
    have hr_rat : r_rev b / r_rev a ≤ (2 : ℝ) ^ (16 : Nat) := by
      have hsp := hspread b a
      have hsq : (r_rev b / r_rev a) ^ 2 ≤ ((2 : ℝ) ^ (16 : Nat)) ^ 2 := by
        rw [div_pow]; exact hsp.trans (by norm_num)
      nlinarith [div_nonneg (hr_pos b).le (hr_pos a).le, show (0 : ℝ) ≤ (2 : ℝ) ^ (16 : Nat) by positivity]
    rw [abs_mul, abs_mul, abs_inv, abs_of_pos (hr_pos a), abs_of_pos (hr_pos b)]
    have hrew : (r_rev a)⁻¹ * |(M_rev⁻¹ * R * T_hat⁻¹) a b| * r_rev b =
        (r_rev b / r_rev a) * |(M_rev⁻¹ * R * T_hat⁻¹) a b| := by ring
    rw [hrew]
    calc (r_rev b / r_rev a) * |(M_rev⁻¹ * R * T_hat⁻¹) a b|
        ≤ (2 : ℝ) ^ (16 : Nat) * (2 : ℝ) ^ (-267 : Int) :=
          mul_le_mul hr_rat hconv_le (abs_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (-251 : Int) := by
          rw [← zpow_natCast (2 : ℝ) 16, ← zpow_add₀ (by norm_num)]
          norm_num
  have h1G_tri : (1 - G_inv).IsUpperTriangular := fun i j hij => by
    have hij' : j < i := hij
    rw [Matrix.sub_apply, Matrix.one_apply, if_neg hij'.ne', hG_strict i j hij'.le, sub_zero]
  have h1G_diag : ∀ i, (1 - G_inv) i i = 1 := fun i => by
    rw [Matrix.sub_apply, Matrix.one_apply_eq, hG_strict i i le_rfl, sub_zero]
  have h1G_inv_tri := inv_isUpperTriangular_and_diag (1 - G_inv) h1G_tri (fun i => by rw [h1G_diag i]; exact one_ne_zero)
  have h1G_inv_off := unitUpperTriangular_inv_entry_bound (1 - G_inv) h1G_tri h1G_diag
    (c := (2 : ℝ) ^ (-251 : Int)) (by positivity) (fun i j hij => by
      rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_lt hij), zero_sub, abs_neg]
      exact hG_bd i j hij)
  have hInvSub_bd : ‖action ((1 - G_inv)⁻¹ - 1)‖ ≤ (2 : ℝ) ^ (-244 : Int) := by
    have h1 := opNorm_le_of_entry_bound ((1 - G_inv)⁻¹ - 1) (c := (2 : ℝ) ^ (-250 : Int)) (by positivity) fun i j => by
      by_cases hlt : i < j
      · rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_lt hlt), sub_zero]
        have h2 := h1G_inv_off i j hlt
        have h3 : (1 + (2 : ℝ) ^ (-251 : Int)) ^ (j.val - i.val - 1) ≤ (1 + (2 : ℝ) ^ (-251 : Int)) ^ (62 : Nat) :=
          pow_le_pow_right₀ (by norm_num) (by have := j.isLt; omega)
        have h4 : (2 : ℝ) ^ (-251 : Int) * (1 + (2 : ℝ) ^ (-251 : Int)) ^ (62 : Nat) ≤ (2 : ℝ) ^ (-250 : Int) := by norm_num
        exact h2.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans h4)
      · by_cases heq : i = j
        · subst heq; rw [Matrix.sub_apply, Matrix.one_apply_eq, h1G_inv_tri.2 i, h1G_diag i, inv_one, sub_self, abs_zero]; positivity
        · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt hgt), h1G_inv_tri.1 hgt, sub_zero, abs_zero]; positivity
    have hkR : (k' : ℝ) ≤ 64 := by exact_mod_cast hk64
    calc ‖action ((1 - G_inv)⁻¹ - 1)‖ ≤ (k' : ℝ) * (2 : ℝ) ^ (-250 : Int) := h1
      _ ≤ 64 * (2 : ℝ) ^ (-250 : Int) := mul_le_mul_of_nonneg_right hkR (by positivity)
      _ = (2 : ℝ) ^ (-244 : Int) := by norm_num
  have hEfp_norm : ‖action E_fp‖ ≤ (2 : ℝ) ^ (-73 : Int) := by
    have hdecomp : E_fp = Matrix.diagonal δ + (1 + Matrix.diagonal δ) * ((1 - G_inv)⁻¹ - 1) := by
      dsimp only [E_fp]; noncomm_ring
    rw [hdecomp, w14_action_add, w14_action_mul]
    have hdiag_n : ‖action (Matrix.diagonal δ)‖ ≤ (2 : ℝ) ^ (-74 : Int) :=
      opNorm_diagonal_le δ (by positivity) hδ_bd
    have h1d_n : ‖action (1 + Matrix.diagonal δ)‖ ≤ 2 := by
      rw [w14_action_add, show action (1 : Square k') = 1 from ContinuousLinearMap.ext (fun x => action_one x)]
      have h1 : ‖(1 : Space k' →L[ℝ] Space k')‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have h2 := norm_add_le (1 : Space k' →L[ℝ] Space k') (action (Matrix.diagonal δ))
      have h3 : (1 : ℝ) + (2 : ℝ) ^ (-74 : Int) ≤ 2 := by norm_num
      exact h2.trans ((add_le_add h1 hdiag_n).trans h3)
    have hprod_n : ‖(action (1 + Matrix.diagonal δ)).comp (action ((1 - G_inv)⁻¹ - 1))‖ ≤ 2 * (2 : ℝ) ^ (-244 : Int) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul h1d_n hInvSub_bd (norm_nonneg _) (by norm_num))
    have hadd := norm_add_le (action (Matrix.diagonal δ)) ((action (1 + Matrix.diagonal δ)).comp (action ((1 - G_inv)⁻¹ - 1)))
    have hfin : (2 : ℝ) ^ (-74 : Int) + 2 * (2 : ℝ) ^ (-244 : Int) ≤ (2 : ℝ) ^ (-73 : Int) := by norm_num
    exact hadd.trans ((add_le_add hdiag_n hprod_n).trans hfin)
  -- 5. `‖action F_eff‖ ≤ 2^{-31}`!
  have hsD_eq : s_sc • D'_hat = Matrix.diagonal d_real * T_hat := by
    dsimp only [D'_hat]; rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
  have hd_pos_real : ∀ i, 0 < d_real i := fun i => lt_of_lt_of_le (by positivity) (hd_bounds i).1
  have hsD_tri : (s_sc • D'_hat).IsUpperTriangular := by
    rw [hsD_eq]; intro i j hij; rw [Matrix.diagonal_mul, hTtri hij, mul_zero]
  have hsD_diag : ∀ i, (s_sc • D'_hat) i i ≠ 0 := fun i => by
    rw [hsD_eq, Matrix.diagonal_mul, hTdiag i, mul_one]; exact (hd_pos_real i).ne'
  have hsD_det : (s_sc • D'_hat).det ≠ 0 := hsD_tri.det_ne_zero_iff.mpr hsD_diag
  have hFeff_eq : F_eff = F_round + E_acc * (T_hat⁻¹ * Matrix.diagonal (fun i => (d_real i)⁻¹)) := by
    have hinv : (s_sc • D'_hat)⁻¹ = T_hat⁻¹ * Matrix.diagonal (fun i => (d_real i)⁻¹) := by
      have hTdet : T_hat.det ≠ 0 := hTtri.det_ne_zero_iff.mpr fun i => by rw [Matrix.diag_apply, hTdiag i]; exact one_ne_zero
      have hmul : (s_sc • D'_hat) * (T_hat⁻¹ * Matrix.diagonal (fun i => (d_real i)⁻¹)) = 1 := by
        rw [hsD_eq]
        calc Matrix.diagonal d_real * T_hat * (T_hat⁻¹ * Matrix.diagonal (fun i => (d_real i)⁻¹))
            = Matrix.diagonal d_real * (T_hat * T_hat⁻¹) * Matrix.diagonal (fun i => (d_real i)⁻¹) := by simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal d_real * Matrix.diagonal (fun i => (d_real i)⁻¹) := by
                rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hTdet), Matrix.mul_one]
          _ = 1 := by
                rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
                exact congrArg Matrix.diagonal (funext fun i => mul_inv_cancel₀ (hd_pos_real i).ne')
      calc (s_sc • D'_hat)⁻¹ = (s_sc • D'_hat)⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = (s_sc • D'_hat)⁻¹ * ((s_sc • D'_hat) * (T_hat⁻¹ * Matrix.diagonal (fun i => (d_real i)⁻¹))) := by rw [hmul]
        _ = ((s_sc • D'_hat)⁻¹ * (s_sc • D'_hat)) * (T_hat⁻¹ * Matrix.diagonal (fun i => (d_real i)⁻¹)) := by rw [Matrix.mul_assoc]
        _ = T_hat⁻¹ * Matrix.diagonal (fun i => (d_real i)⁻¹) := by
              rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hsD_det), Matrix.one_mul]
    dsimp only [F_eff]; rw [hZ'_eq, ← hsD_eq, add_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hsD_det), Matrix.mul_one, hinv]; abel
  have hFround_norm : ‖action F_round‖ ≤ (2 : ℝ) ^ (-32 : Int) := by
    have h1 := opNorm_le_of_entry_bound F_round (c := (2 : ℝ) ^ (-38 : Int)) (by positivity) fun i j => by
      calc |F_round i j| ≤ 1 / (2 * d_real j) := hFbd i j
        _ ≤ 1 / (2 * (2 : ℝ) ^ (37 : Nat)) := one_div_le_one_div_of_le (by positivity) (by linarith [(hd_bounds j).1])
        _ = (2 : ℝ) ^ (-38 : Int) := by norm_num
    have hkR : (k' : ℝ) ≤ 64 := by exact_mod_cast hk64
    calc ‖action F_round‖ ≤ (k' : ℝ) * (2 : ℝ) ^ (-38 : Int) := h1
      _ ≤ 64 * (2 : ℝ) ^ (-38 : Int) := mul_le_mul_of_nonneg_right hkR (by positivity)
      _ = (2 : ℝ) ^ (-32 : Int) := by norm_num
  have hEacc_entry : ∀ i j : Fin k', |E_acc i j| ≤ (2 : ℝ) ^ (-58 : Int) := fun i j => by
    by_cases hlt : i < j
    · have h1 := hEbd i j hlt
      have hterm : ∀ l ∈ Finset.Ico i.val j.val,
          |(ulo_fn l j.val : ℝ) / (2 : ℝ) ^ (64 : Nat) - (uhi_fn l j.val : ℝ) / (2 : ℝ) ^ (320 : Nat)| ≤
            (2 : ℝ) ^ (-65 : Int) := fun l hl => by
        have hli : l < j.val := (Finset.mem_Ico.mp hl).2
        rw [hulo_eq l j.val (by omega) j.isLt hli]
        have hrr := roundShiftWords_abs_le (uhi_fn l j.val) 4
        have hdiv : ((roundShiftWords (uhi_fn l j.val) 4 : ℝ) / (2 : ℝ) ^ (64 : Nat)) -
            (uhi_fn l j.val : ℝ) / (2 : ℝ) ^ (320 : Nat) =
            ((roundShiftWords (uhi_fn l j.val) 4 : ℝ) - (uhi_fn l j.val : ℝ) / (2 : ℝ) ^ (64 * 4)) / (2 : ℝ) ^ (64 : Nat) := by
          have : (2 : ℝ) ^ (320 : Nat) = (2 : ℝ) ^ (64 * 4) * (2 : ℝ) ^ (64 : Nat) := by rw [← pow_add]
          rw [this]; field_simp
        rw [hdiv, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (64 : Nat))]
        calc _ ≤ (1 / 2) / (2 : ℝ) ^ (64 : Nat) := div_le_div_of_nonneg_right hrr (by positivity)
          _ = (2 : ℝ) ^ (-65 : Int) := by norm_num
      have hsum_le : ∑ l ∈ Finset.Ico i.val j.val,
            |(ulo_fn l j.val : ℝ) / (2 : ℝ) ^ (64 : Nat) - (uhi_fn l j.val : ℝ) / (2 : ℝ) ^ (320 : Nat)| ≤
          64 * (2 : ℝ) ^ (-65 : Int) := by
        calc _ ≤ ∑ _l ∈ Finset.Ico i.val j.val, (2 : ℝ) ^ (-65 : Int) := Finset.sum_le_sum hterm
          _ = ((j.val - i.val : Nat) : ℝ) * (2 : ℝ) ^ (-65 : Int) := by simp [Nat.card_Ico]
          _ ≤ 64 * (2 : ℝ) ^ (-65 : Int) := mul_le_mul_of_nonneg_right (by exact_mod_cast (show j.val - i.val ≤ 64 by have := j.isLt; omega)) (by positivity)
      have hfin : 1 / (2 : ℝ) ^ (128 : Nat) + (1 / 2) * (64 * (2 : ℝ) ^ (-65 : Int)) ≤ (2 : ℝ) ^ (-58 : Int) := by norm_num
      exact h1.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 1 / 2))).trans hfin)
    · rw [hEstrict i j (not_lt.mp hlt), abs_zero]; positivity
  have hEacc_norm : ‖action E_acc‖ ≤ (2 : ℝ) ^ (-52 : Int) := by
    have hkR : (k' : ℝ) ≤ 64 := by exact_mod_cast hk64
    exact (opNorm_le_of_entry_bound E_acc (by positivity) hEacc_entry).trans
      ((mul_le_mul_of_nonneg_right hkR (by positivity)).trans (by norm_num))
  have hTinvD_norm : ‖action (T_hat⁻¹ * Matrix.diagonal (fun i => (d_real i)⁻¹))‖ ≤ 64 := by
    have hTinv_tri := inv_isUpperTriangular_and_diag T_hat hTtri (fun i => by rw [hTdiag i]; exact one_ne_zero)
    have hTinv_off := unitUpperTriangular_inv_entry_bound T_hat hTtri hTdiag (c := 1 / 2) (by norm_num) hTsize
    have h1 := opNorm_le_of_entry_bound (T_hat⁻¹ * Matrix.diagonal (fun i => (d_real i)⁻¹)) (c := 1) (by norm_num) fun i j => by
      rw [Matrix.mul_diagonal, abs_mul, abs_inv, abs_of_pos (hd_pos_real j)]
      have hd_inv : (d_real j)⁻¹ ≤ (2 : ℝ) ^ (-37 : Int) := by
        rw [show (2 : ℝ) ^ (-37 : Int) = ((2 : ℝ) ^ (37 : Nat))⁻¹ by norm_num]
        exact inv_anti₀ (by positivity) (hd_bounds j).1
      have hTij : |T_hat⁻¹ i j| ≤ (2 : ℝ) ^ (37 : Nat) := by
        by_cases hlt : i < j
        · have h2 := hTinv_off i j hlt
          have h3 : (1 + (1 : ℝ) / 2) ^ (j.val - i.val - 1) ≤ (3 / 2 : ℝ) ^ (62 : Nat) := by
            rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
            exact pow_le_pow_right₀ (by norm_num) (by have := j.isLt; omega)
          have h4 : (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (62 : Nat) ≤ (2 : ℝ) ^ (37 : Nat) := by norm_num
          exact h2.trans ((mul_le_mul_of_nonneg_left h3 (by norm_num)).trans h4)
        · by_cases heq : i = j
          · subst heq; rw [hTinv_tri.2 i, hTdiag i, inv_one, abs_one]; norm_num
          · rw [hTinv_tri.1 (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)), abs_zero]; positivity
      calc |T_hat⁻¹ i j| * (d_real j)⁻¹ ≤ (2 : ℝ) ^ (37 : Nat) * (2 : ℝ) ^ (-37 : Int) :=
            mul_le_mul hTij hd_inv (inv_nonneg.mpr (hd_pos_real j).le) (by positivity)
        _ = 1 := by norm_num
    have hkR : (k' : ℝ) ≤ 64 := by exact_mod_cast hk64
    linarith
  have hFeff_norm : ‖action F_eff‖ ≤ (2 : ℝ) ^ (-31 : Int) := by
    rw [hFeff_eq, w14_action_add, w14_action_mul]
    have hprod : ‖(action E_acc).comp (action (T_hat⁻¹ * Matrix.diagonal (fun i => (d_real i)⁻¹)))‖ ≤
        (2 : ℝ) ^ (-52 : Int) * 64 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hEacc_norm hTinvD_norm (norm_nonneg _) (by positivity))
    have hadd := norm_add_le (action F_round)
      ((action E_acc).comp (action (T_hat⁻¹ * Matrix.diagonal (fun i => (d_real i)⁻¹))))
    have hfin : (2 : ℝ) ^ (-32 : Int) + (2 : ℝ) ^ (-52 : Int) * 64 ≤ (2 : ℝ) ^ (-31 : Int) := by norm_num
    exact hadd.trans ((add_le_add hFround_norm hprod).trans hfin)
  -- 6. `Z'.det ≠ 0`, `|Z' i j| < 2^56`, `Z' i i ≥ 2^35`, and `|Z' i j| ≤ (3/4) * Z' i i`!
  have hZ_diag_ge : ∀ i : Fin k', d_real i - 1 / 2 ≤ (Z' i i : ℝ) := fun i => by
    have h1 := congrArg (fun M : Square k' => M i i) hZ'_eq
    simp only [castBasis, Matrix.map_apply, Matrix.add_apply, hEstrict i i le_rfl, add_zero] at h1
    have hmul_ii : ((1 + F_round) * (Matrix.diagonal d_real * T_hat)) i i = (1 + F_round i i) * d_real i := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp [Matrix.diagonal_mul, hTdiag i]
      · intro r _ hri
        by_cases hlt : r < i
        · rw [Matrix.add_apply, Matrix.one_apply_ne hri.symm, hFtri hlt, zero_add, zero_mul]
        · have hgt : i < r := lt_of_le_of_ne (not_lt.mp hlt) hri.symm
          rw [Matrix.diagonal_mul, hTtri hgt, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmul_ii] at h1
    have hFi_lo := (abs_le.mp (hFbd i i)).1
    rw [h1]
    have : (1 - 1 / (2 * d_real i)) * d_real i = d_real i - 1 / 2 := by field_simp [(hd_pos_real i).ne']
    nlinarith [hd_pos_real i]
  have hZ_diag_35 : ∀ i : Fin k', (2 : ℝ) ^ (35 : Nat) ≤ (Z' i i : ℝ) := fun i => by
    have h1 := hZ_diag_ge i; have h2 := (hd_bounds i).1; norm_num at h2 ⊢; linarith
  have hZ_diag_pos : ∀ i : Fin k', 0 < Z' i i := fun i => by
    have h1 := hZ_diag_35 i
    exact_mod_cast (lt_of_lt_of_le (by positivity) h1 : (0 : ℝ) < (Z' i i : ℝ))
  have hZ_det : Z'.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hZ'_tri]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (hZ_diag_pos i).ne'
  have hZ_off_le : ∀ i j : Fin k', i < j → |(Z' i j : ℝ)| ≤ d_real i / 2 + 64 + (2 : ℝ) ^ (-58 : Int) := fun i j hlt => by
    have h1 := congrArg (fun M : Square k' => M i j) hZ'_eq
    simp only [castBasis, Matrix.map_apply, Matrix.add_apply] at h1
    rw [h1]
    have hsplit : ((1 + F_round) * (Matrix.diagonal d_real * T_hat)) i j =
        d_real i * T_hat i j + ∑ r : Fin k', F_round i r * (d_real r * T_hat r j) := by
      rw [Matrix.mul_apply]; simp only [Matrix.add_apply, Matrix.diagonal_mul]
      have h1' : ∑ r : Fin k', ((1 : Square k') i r + F_round i r) * (d_real r * T_hat r j) =
          ∑ r : Fin k', (1 : Square k') i r * (d_real r * T_hat r j) +
          ∑ r : Fin k', F_round i r * (d_real r * T_hat r j) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h1', Finset.sum_eq_single i]
      · simp
      · intro r _ hri; rw [Matrix.one_apply_ne hri.symm, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsplit]
    have ht1 : |d_real i * T_hat i j| ≤ d_real i / 2 := by
      rw [abs_mul, abs_of_pos (hd_pos_real i)]
      calc d_real i * |T_hat i j| ≤ d_real i * (1 / 2) := mul_le_mul_of_nonneg_left (hTsize i j hlt) (hd_pos_real i).le
        _ = d_real i / 2 := by ring
    have ht2 : |∑ r : Fin k', F_round i r * (d_real r * T_hat r j)| ≤ 64 := by
      calc _ ≤ ∑ r : Fin k', |F_round i r * (d_real r * T_hat r j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r : Fin k', (1 : ℝ) := Finset.sum_le_sum fun r _ => by
              rw [abs_mul, abs_mul, abs_of_pos (hd_pos_real r)]
              have hT_le1 : |T_hat r j| ≤ 1 := by
                by_cases hrj : r < j
                · exact (hTsize r j hrj).trans (by norm_num)
                · by_cases hre : r = j
                  · subst hre; rw [hTdiag r, abs_one]
                  · rw [hTtri (lt_of_le_of_ne (not_lt.mp hrj) (Ne.symm hre)), abs_zero]; norm_num
              have h1' : |F_round i r| * d_real r ≤ 1 / 2 := by
                have h2 := mul_le_mul_of_nonneg_right (hFbd i r) (hd_pos_real r).le
                have h3 : 1 / (2 * d_real r) * d_real r = 1 / 2 := by field_simp [(hd_pos_real r).ne']
                linarith
              nlinarith [abs_nonneg (T_hat r j), abs_nonneg (F_round i r)]
        _ = (k' : ℝ) := by simp
        _ ≤ 64 := by exact_mod_cast hk64
    have ht3 := hEacc_entry i j
    have htri1 := abs_add_le (d_real i * T_hat i j + ∑ r : Fin k', F_round i r * (d_real r * T_hat r j)) (E_acc i j)
    have htri2 := abs_add_le (d_real i * T_hat i j) (∑ r : Fin k', F_round i r * (d_real r * T_hat r j))
    generalize (2 : ℝ) ^ (-58 : Int) = ε at ht3 ⊢
    linarith
  have hZ_off_34 : ∀ i j : Fin k', i < j → |(Z' i j : ℝ)| ≤ (3 / 4 : ℝ) * (Z' i i : ℝ) := fun i j hlt => by
    have h1 := hZ_off_le i j hlt
    have h2 := hZ_diag_ge i
    have h3 := (hd_bounds i).1
    have hnum : (64 : ℝ) + (2 : ℝ) ^ (-58 : Int) + 3 / 8 ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (37 : Nat) := by norm_num
    linarith
  have hZ_bd : ∀ i j : Fin k', |Z' i j| < (2 : Int) ^ 56 := fun i j => by
    by_cases hgt : j < i
    · rw [hZ'_tri hgt, abs_zero]; norm_num
    · have hle : i ≤ j := not_lt.mp hgt
      have hZ_abs : |(Z' i j : ℝ)| < (2 : ℝ) ^ (56 : Nat) := by
        by_cases heq : i = j
        · subst heq
          have h1 := congrArg (fun M : Square k' => M i i) hZ'_eq
          simp only [castBasis, Matrix.map_apply, Matrix.add_apply, hEstrict i i le_rfl, add_zero] at h1
          have hmul_ii : ((1 + F_round) * (Matrix.diagonal d_real * T_hat)) i i = (1 + F_round i i) * d_real i := by
            rw [Matrix.mul_apply, Finset.sum_eq_single i]
            · simp [Matrix.diagonal_mul, hTdiag i]
            · intro r _ hri
              by_cases hlt : r < i
              · rw [Matrix.add_apply, Matrix.one_apply_ne hri.symm, hFtri hlt, zero_add, zero_mul]
              · rw [Matrix.diagonal_mul, hTtri (lt_of_le_of_ne (not_lt.mp hlt) hri.symm), mul_zero, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [h1, hmul_ii]
          have hFi := (abs_le.mp (hFbd i i)).2
          have hFi_lo := (abs_le.mp (hFbd i i)).1
          have hd_le := (hd_bounds i).2
          have hd_ge := (hd_bounds i).1
          rw [hH_val] at hd_le
          have hprod_hi : (1 + F_round i i) * d_real i ≤ d_real i + 1 / 2 := by
            have : (1 + 1 / (2 * d_real i)) * d_real i = d_real i + 1 / 2 := by field_simp [(hd_pos_real i).ne']
            nlinarith
          have hprod_lo : 0 ≤ (1 + F_round i i) * d_real i := by
            have : (1 - 1 / (2 * d_real i)) * d_real i = d_real i - 1 / 2 := by field_simp [(hd_pos_real i).ne']
            nlinarith
          rw [abs_of_nonneg hprod_lo]; linarith
        · have hlt : i < j := lt_of_le_of_ne hle heq
          have h1 := hZ_off_le i j hlt
          have hd_le := (hd_bounds i).2; rw [hH_val] at hd_le
          have hnum : ((2 : ℝ) ^ (56 : Nat) - 1) / 2 + 64 + (2 : ℝ) ^ (-58 : Int) < (2 : ℝ) ^ (56 : Nat) := by norm_num
          linarith
      exact_mod_cast (by rw [← Int.cast_abs]; simpa using hZ_abs : (|Z' i j| : ℝ) < ((2 : Int) ^ 56 : ℝ))
  -- 7. Total perturbation constant `< exp(4096 / D24)` via `Real.add_one_le_exp`!
  refine ⟨hs_pos, hd_bounds, hd_fn_pos, hZ_det, hZ_bd, hZ_diag_35, hZ_off_34, hEfp_norm, hFeff_norm, by norm_num, ?_⟩
  have h1 : ((1 + ((2 : ℝ) ^ (-31 : Int) + (2 : ℝ) ^ (-73 : Int) + (2 : ℝ) ^ (-31 : Int) * (2 : ℝ) ^ (-73 : Int))) /
      (1 - ((2 : ℝ) ^ (-31 : Int) + (2 : ℝ) ^ (-73 : Int) + (2 : ℝ) ^ (-31 : Int) * (2 : ℝ) ^ (-73 : Int)))) ^ 2 *
      (1 + (1 : ℝ) / 16384) ≤ 1 + (4096 : ℝ) / (D24 : ℝ) := by
    unfold D24; norm_num
  exact h1.trans (by linarith [Real.add_one_le_exp ((4096 : ℝ) / (D24 : ℝ))])

/-- Pure-math `CompRoundFit` discharge for `w14CompRoundCfg k'` (`k' ≤ 64`, `|d_fn i| ≤ H * 2^{128}`,
`|uhi_fn i j| ≤ 2^{319}`, `ulo_fn = roundShiftWords uhi_fn 4`). -/
theorem w14_compRoundFit_of_bounds {k' : Nat} (hk64 : k' ≤ 64)
    {d_fn : Nat → Int} {uhi_fn ulo_fn : Nat → Nat → Int}
    (hd_bd : ∀ i < k', 0 ≤ d_fn i ∧ d_fn i ≤ (W14_H_MAG : Int) * 2 ^ 128)
    (huhi_bd : ∀ i < k', ∀ j < k', i < j → |uhi_fn i j| ≤ 2 ^ 319)
    (hulo_eq : ∀ i < k', ∀ j < k', i < j → ulo_fn i j = roundShiftWords (uhi_fn i j) 4) :
    CompRoundFit (w14CompRoundCfg k') d_fn uhi_fn ulo_fn := by
  have hH : (W14_H_MAG : Int) = 2 ^ 56 - 1 := rfl
  have hround : ∀ (x : Int) (sh : Nat) (B : ℝ), |(x : ℝ) / (2 : ℝ) ^ (64 * sh)| ≤ B →
      |(roundShiftWords x sh : ℝ)| ≤ B + 1 / 2 := fun x sh B hB => by
    have herr := roundShiftWords_abs_le x sh
    have htri := abs_sub_abs_le_abs_sub (roundShiftWords x sh : ℝ) ((x : ℝ) / (2 : ℝ) ^ (64 * sh))
    linarith
  have herr2 : ∀ u : Int, |roundSplitENeg u 2| ≤ 2 ^ 127 := fun u => by
    unfold roundSplitENeg
    have ⟨hlo, hhi⟩ := roundShiftWords_err u 2 (by decide)
    rw [abs_le]; constructor <;> omega
  have hulo_bd : ∀ i < k', ∀ j < k', i < j → |ulo_fn i j| ≤ 2 ^ 63 + 1 := fun i hi j hj hij => by
    rw [hulo_eq i hi j hj hij]
    have herr := roundShiftWords_abs_le (uhi_fn i j) 4
    have huR : |(uhi_fn i j : ℝ)| ≤ (2 : ℝ) ^ (319 : Nat) := by exact_mod_cast huhi_bd i hi j hj hij
    have hdiv : |(uhi_fn i j : ℝ) / (2 : ℝ) ^ (64 * 4)| ≤ (2 : ℝ) ^ (63 : Nat) := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (64 * 4))]
      calc |(uhi_fn i j : ℝ)| / (2 : ℝ) ^ (64 * 4) ≤ (2 : ℝ) ^ (319 : Nat) / (2 : ℝ) ^ (64 * 4) :=
            div_le_div_of_nonneg_right huR (by positivity)
        _ = (2 : ℝ) ^ (63 : Nat) := by rw [show (319 : Nat) = 63 + 64 * 4 by rfl, pow_add, mul_div_cancel_right₀ _ (by positivity)]
    have htri : |(roundShiftWords (uhi_fn i j) 4 : ℝ)| ≤ (2 : ℝ) ^ (63 : Nat) + 1 / 2 := by
      have := abs_sub_abs_le_abs_sub (roundShiftWords (uhi_fn i j) 4 : ℝ) ((uhi_fn i j : ℝ) / (2 : ℝ) ^ (64 * 4))
      linarith
    have hle : ((|roundShiftWords (uhi_fn i j) 4| : Int) : ℝ) ≤ ((2 ^ 63 + 1 : Int) : ℝ) := by
      rw [Int.cast_abs]; push_cast; linarith
    exact_mod_cast hle
  have haux_bd : ∀ i < k', ∀ j < k', i < j → ∀ l ∈ Finset.Ico i j,
      |(compRoundRowAux 2 5 1 (d_fn i) (uhi_fn i) ulo_fn i j).2 l| ≤ 2 ^ 127 := fun i hi j hj hij l hl => by
    have hli : i ≤ l := (Finset.mem_Ico.mp hl).1
    have hlj : l < j := (Finset.mem_Ico.mp hl).2
    have hst := (compRoundRowAux_stable 2 5 1 (d_fn i) (uhi_fn i) ulo_fn i
      (m := l + 1) (n := j) (c := l) (Nat.lt_succ_self l) hlj).2
    rw [hst]; dsimp only [compRoundRowAux]
    have hne_lt : ¬ l < i := not_lt.mpr hli
    simp only [hne_lt, ↓reduceIte]
    split_ifs with heq
    · dsimp only; simp only [↓reduceIte]; unfold roundSplitENeg
      have ⟨hlo, hhi⟩ := roundShiftWords_err (d_fn i) 2 (by decide)
      rw [abs_le]; constructor <;> omega
    · dsimp only; simp only [↓reduceIte]
      exact herr2 _
  have hsum_bd : ∀ i < k', ∀ j < k', i < j → ∀ m, i ≤ m → m ≤ j →
      |∑ l ∈ Finset.Ico i m, (compRoundRowAux 2 5 1 (d_fn i) (uhi_fn i) ulo_fn i j).2 l * ulo_fn l j| ≤
        64 * (2 ^ 127 * (2 ^ 63 + 1)) := fun i hi j hj hij m him hmj => by
    calc _ ≤ ∑ l ∈ Finset.Ico i m, |(compRoundRowAux 2 5 1 (d_fn i) (uhi_fn i) ulo_fn i j).2 l * ulo_fn l j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l ∈ Finset.Ico i m, ((2 : Int) ^ 127 * (2 ^ 63 + 1)) := Finset.sum_le_sum fun l hl => by
            have hlm : l < j := lt_of_lt_of_le (Finset.mem_Ico.mp hl).2 hmj
            rw [abs_mul]
            exact mul_le_mul (haux_bd i hi j hj hij l (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hl).1, hlm⟩))
              (hulo_bd l (by omega) j hj hlm) (abs_nonneg _) (by positivity)
      _ = ((m - i : Nat) : Int) * ((2 : Int) ^ 127 * (2 ^ 63 + 1)) := by simp [Nat.card_Ico]
      _ ≤ 64 * ((2 : Int) ^ 127 * (2 ^ 63 + 1)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (show m - i ≤ 64 by omega)) (by positivity)
  have hu0_bd : ∀ i < k', ∀ j < k', i < j →
      |roundShiftWords (d_fn i * uhi_fn i j) 5| ≤ 2 ^ 183 := fun i hi j hj hij => by
    have herr := roundShiftWords_abs_le (d_fn i * uhi_fn i j) 5
    have hprod : |(d_fn i * uhi_fn i j : ℝ)| ≤ ((2 : ℝ) ^ (56 : Nat) - 1) * (2 : ℝ) ^ (128 : Nat) * (2 : ℝ) ^ (319 : Nat) := by
      rw [abs_mul]
      have h1 : |(d_fn i : ℝ)| ≤ ((2 : ℝ) ^ (56 : Nat) - 1) * (2 : ℝ) ^ (128 : Nat) := by
        rw [abs_of_nonneg (by exact_mod_cast (hd_bd i hi).1)]
        have := (hd_bd i hi).2; rw [hH] at this; exact_mod_cast this
      have h2 : |(uhi_fn i j : ℝ)| ≤ (2 : ℝ) ^ (319 : Nat) := by exact_mod_cast huhi_bd i hi j hj hij
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have hdiv : |((d_fn i * uhi_fn i j : Int) : ℝ) / (2 : ℝ) ^ (64 * 5)| ≤ ((2 : ℝ) ^ (56 : Nat) - 1) * (2 : ℝ) ^ (127 : Nat) := by
      rw [Int.cast_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (64 * 5))]
      calc _ ≤ (((2 : ℝ) ^ (56 : Nat) - 1) * (2 : ℝ) ^ (128 : Nat) * (2 : ℝ) ^ (319 : Nat)) / (2 : ℝ) ^ (64 * 5) :=
            div_le_div_of_nonneg_right hprod (by positivity)
        _ = ((2 : ℝ) ^ (56 : Nat) - 1) * (2 : ℝ) ^ (127 : Nat) := by
            rw [mul_assoc, ← pow_add, show 128 + 319 = 127 + 64 * 5 by rfl, pow_add, mul_div_assoc, mul_div_cancel_right₀ _ (by positivity)]
    have hroundb := hround (d_fn i * uhi_fn i j) 5 _ hdiv
    have hnum : ((2 : ℝ) ^ (56 : Nat) - 1) * (2 : ℝ) ^ (127 : Nat) + 1 / 2 ≤ (2 : ℝ) ^ (183 : Nat) := by norm_num
    have hle : ((|roundShiftWords (d_fn i * uhi_fn i j) 5| : Int) : ℝ) ≤ ((2 ^ 183 : Int) : ℝ) := by
      rw [Int.cast_abs]; push_cast; linarith
    exact_mod_cast hle
  have hcorr_bd : ∀ i < k', ∀ j < k', i < j →
      |roundShiftWords (∑ l ∈ Finset.Ico i j, (compRoundRowAux 2 5 1 (d_fn i) (uhi_fn i) ulo_fn i j).2 l * ulo_fn l j) 1| ≤
        2 ^ 134 := fun i hi j hj hij => by
    set S := ∑ l ∈ Finset.Ico i j, (compRoundRowAux 2 5 1 (d_fn i) (uhi_fn i) ulo_fn i j).2 l * ulo_fn l j
    have herr := roundShiftWords_abs_le S 1
    have hS : |(S : ℝ)| ≤ 64 * ((2 : ℝ) ^ (127 : Nat) * ((2 : ℝ) ^ (63 : Nat) + 1)) := by
      exact_mod_cast hsum_bd i hi j hj hij j (le_of_lt hij) le_rfl
    have hdiv : |(S : ℝ) / (2 : ℝ) ^ (64 * 1)| ≤ 64 * (2 : ℝ) ^ (127 : Nat) := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (64 * 1))]
      calc _ ≤ (64 * ((2 : ℝ) ^ (127 : Nat) * ((2 : ℝ) ^ (63 : Nat) + 1))) / (2 : ℝ) ^ (64 * 1) :=
            div_le_div_of_nonneg_right hS (by positivity)
        _ ≤ 64 * (2 : ℝ) ^ (127 : Nat) := by norm_num
    have htri := abs_sub_abs_le_abs_sub (roundShiftWords S 1 : ℝ) ((S : ℝ) / (2 : ℝ) ^ (64 * 1))
    have hle : ((|roundShiftWords S 1| : Int) : ℝ) ≤ ((2 ^ 134 : Int) : ℝ) := by
      rw [Int.cast_abs]; push_cast; norm_num at hdiv ⊢; linarith
    exact_mod_cast hle
  refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_, fun i hi j hj hij m him hmj => ?_,
    fun i hi j hj hij => ?_, fun i hi j hj hij => ?_⟩
  · -- `hdiag_z`: `|roundShiftWords (d_fn i) 2| < 2^63`
    dsimp only [w14CompRoundCfg, W14_L_Z, W14_L_RES]
    have herr := roundShiftWords_abs_le (d_fn i) 2
    have h1 : |(d_fn i : ℝ)| ≤ ((2 : ℝ) ^ (56 : Nat) - 1) * (2 : ℝ) ^ (128 : Nat) := by
      rw [abs_of_nonneg (by exact_mod_cast (hd_bd i hi).1)]
      have := (hd_bd i hi).2; rw [hH] at this; exact_mod_cast this
    have hdiv : |(d_fn i : ℝ) / (2 : ℝ) ^ (64 * 2)| ≤ (2 : ℝ) ^ (56 : Nat) - 1 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (64 * 2))]
      calc _ ≤ (((2 : ℝ) ^ (56 : Nat) - 1) * (2 : ℝ) ^ (128 : Nat)) / (2 : ℝ) ^ (64 * 2) :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ = (2 : ℝ) ^ (56 : Nat) - 1 := by norm_num
    have htri := abs_sub_abs_le_abs_sub (roundShiftWords (d_fn i) 2 : ℝ) ((d_fn i : ℝ) / (2 : ℝ) ^ (64 * 2))
    have habs : ((|roundShiftWords (d_fn i) 2| : Int) : ℝ) < ((2 : Int) ^ 63 : ℝ) := by rw [Int.cast_abs]; push_cast; norm_num at hdiv ⊢; linarith
    have habsZ : |roundShiftWords (d_fn i) 2| < 2 ^ 63 := by exact_mod_cast habs
    have := abs_lt.mp habsZ; omega
  · dsimp only [w14CompRoundCfg, CompRoundCfg.L_u0, W14_L_Z, W14_L_RES, W14_W_INV]
    have := abs_le.mp (hu0_bd i hi j hj hij)
    have : (2 : Int) ^ 183 < 2 ^ (64 * (1 + 2) - 1) := by norm_num
    omega
  · dsimp only [w14CompRoundCfg, W14_L_ACC, W14_L_RES, W14_W_INV, W14_W_LO]
    have := abs_le.mp (hsum_bd i hi j hj hij m him hmj)
    have : (64 : Int) * (2 ^ 127 * (2 ^ 63 + 1)) < 2 ^ (64 * 4 - 1) := by norm_num
    omega
  · dsimp only [w14CompRoundCfg, CompRoundCfg.L_u0, W14_L_Z, W14_L_RES, W14_W_INV, W14_W_LO]
    have := abs_le.mp (hcorr_bd i hi j hj hij)
    have : (2 : Int) ^ 134 < 2 ^ (64 * (1 + 2) - 1) := by norm_num
    omega
  · dsimp only [w14CompRoundCfg, CompRoundCfg.L_u0, W14_L_Z, W14_L_RES, W14_W_INV, W14_W_LO]
    set u0 := roundShiftWords (d_fn i * uhi_fn i j) 5
    set co := roundShiftWords (∑ l ∈ Finset.Ico i j, (compRoundRowAux 2 5 1 (d_fn i) (uhi_fn i) ulo_fn i j).2 l * ulo_fn l j) 1
    have hu := abs_le.mp (hu0_bd i hi j hj hij)
    have hc := abs_le.mp (hcorr_bd i hi j hj hij)
    have hdiff_bd : |u0 - co| ≤ 2 ^ 183 + 2 ^ 134 := by rw [abs_le]; omega
    have hlt191 : (2 : Int) ^ 183 + 2 ^ 134 < 2 ^ (64 * (1 + 2) - 1) := by norm_num
    have herr := roundShiftWords_abs_le (u0 - co) 2
    have hdR : |((u0 - co : Int) : ℝ)| ≤ (2 : ℝ) ^ (183 : Nat) + (2 : ℝ) ^ (134 : Nat) := by exact_mod_cast hdiff_bd
    have hdiv : |((u0 - co : Int) : ℝ) / (2 : ℝ) ^ (64 * 2)| ≤ (2 : ℝ) ^ (55 : Nat) + (2 : ℝ) ^ (6 : Nat) := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (64 * 2))]
      calc _ ≤ ((2 : ℝ) ^ (183 : Nat) + (2 : ℝ) ^ (134 : Nat)) / (2 : ℝ) ^ (64 * 2) :=
            div_le_div_of_nonneg_right hdR (by positivity)
        _ = (2 : ℝ) ^ (55 : Nat) + (2 : ℝ) ^ (6 : Nat) := by norm_num
    have hroundb := hround (u0 - co) 2 _ hdiv
    have hnum : (2 : ℝ) ^ (55 : Nat) + (2 : ℝ) ^ (6 : Nat) + 1 / 2 < (2 : ℝ) ^ (63 : Nat) := by norm_num
    have habs : ((|roundShiftWords (u0 - co) 2| : Int) : ℝ) < ((2 : Int) ^ 63 : ℝ) := by
      rw [Int.cast_abs]; push_cast; linarith
    have habsZ : |roundShiftWords (u0 - co) 2| < 2 ^ 63 := by exact_mod_cast habs
    have hlt63 := abs_lt.mp habsZ
    refine ⟨by omega, by omega, by omega, by omega⟩

/-! ## Section 4: Stage 2 Execution (`59..189` → `190`: Mode B + `formatYukonInput`) -/

/-- Exact reversed upper-triangular factor `M_rev` and reversed diagonal `r_rev` of `hostBlockR` suffix
`[s_trim, q)` (`k' = q - s_trim`): `reversedTranspose A_suf = M_rev * diag(r_rev)`! -/
theorem hostBlockR_suffix_rev_decomp {n pos q s_trim : Nat} {st0 : Core.State n n}
    (hbdry : TargetBounds.Boundary st0) (hposq : pos + q ≤ n) (hs_lt : s_trim < q)
    (hred : PrefixSizeReduced st0.b (pos + q)) :
    let k' := q - s_trim
    let A_full := hostBlockR st0 pos q hposq
    let A_suf := suffixBlock A_full s_trim (le_of_lt hs_lt)
    let r_rev : Fin k' → ℝ := fun i => Real.sqrt (caBSq st0 pos (q - 1 - i.val))
    let M_rev : Square k' := Matrix.of fun i j =>
      if i.val = j.val then 1
      else if i.val < j.val then
        (((st0.ν.getRow ⟨pos + (q - 1 - i.val), by omega⟩).get ⟨pos + (q - 1 - j.val), by omega⟩ : Int) : ℝ) /
          (st0.d.get ⟨pos + (q - 1 - j.val) + 1, by omega⟩ : ℝ)
      else 0
    (∀ i, 0 < r_rev i) ∧
    M_rev.IsUpperTriangular ∧ (∀ i, M_rev i i = 1) ∧
    (∀ i j : Fin k', i < j → |M_rev i j| ≤ 1 / 2) ∧
    reversedTranspose A_suf = M_rev * Matrix.diagonal r_rev := by
  intro k' A_full A_suf r_rev M_rev
  have hr_pos : ∀ i : Fin k', 0 < r_rev i := fun i => by
    dsimp only [r_rev]; apply Real.sqrt_pos.mpr
    unfold caBSq; rw [dif_pos (by omega)]
    exact div_pos (by exact_mod_cast (hbdry.determinant ⟨pos + (q - 1 - i.val) + 1, by omega⟩).1)
      (by exact_mod_cast (hbdry.determinant ⟨pos + (q - 1 - i.val), by omega⟩).1)
  have hMtri : M_rev.IsUpperTriangular := fun i j hij => by
    have hij' : j.val < i.val := hij
    dsimp only [M_rev, Matrix.of_apply]
    rw [if_neg (show ¬ (i.val = j.val) by omega),
      if_neg (show ¬ (i.val < j.val) by omega)]
  have hMdiag : ∀ i, M_rev i i = 1 := fun i => by dsimp only [M_rev, Matrix.of_apply]; rw [if_pos rfl]
  have hMsize : ∀ i j : Fin k', i < j → |M_rev i j| ≤ 1 / 2 := fun i j hij => by
    dsimp only [M_rev, Matrix.of_apply]
    rw [if_neg (show ¬ (i.val = j.val) by have := Fin.lt_def.mp hij; omega), if_pos (Fin.lt_def.mp hij)]
    have hsr := hred (pos + (q - 1 - i.val)) (pos + (q - 1 - j.val)) (by omega) (by omega) (by omega)
    have hmu := HexLLLTheory.lllState_ν_eq_coeffs st0 hbdry.valid (pos + (q - 1 - i.val)) (pos + (q - 1 - j.val)) (by omega) (by omega) (by omega)
    have hd_pos : 0 < (st0.d.get ⟨pos + (q - 1 - j.val) + 1, by omega⟩ : Rat) := by
      exact_mod_cast (hbdry.determinant ⟨pos + (q - 1 - j.val) + 1, by omega⟩).1
    have hmu_eq : Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b)
        ⟨pos + (q - 1 - i.val), by omega⟩ ⟨pos + (q - 1 - j.val), by omega⟩ =
        ((st0.ν.getRow ⟨pos + (q - 1 - i.val), by omega⟩).get ⟨pos + (q - 1 - j.val), by omega⟩ : Rat) /
          (st0.d.get ⟨pos + (q - 1 - j.val) + 1, by omega⟩ : Rat) := by
      rw [eq_div_iff hd_pos.ne']; exact (hmu.trans (mul_comm _ _)).symm
    rw [hmu_eq] at hsr
    have hsrR' : (4 : ℝ) * (((((st0.ν.getRow ⟨pos + (q - 1 - i.val), by omega⟩).get ⟨pos + (q - 1 - j.val), by omega⟩ : Int) : ℝ) /
        (st0.d.get ⟨pos + (q - 1 - j.val) + 1, by omega⟩ : ℝ)) ^ 2) ≤ 1 := by
      have : (4 * (((st0.ν.getRow ⟨pos + (q - 1 - i.val), by omega⟩).get ⟨pos + (q - 1 - j.val), by omega⟩ : Rat) /
          (st0.d.get ⟨pos + (q - 1 - j.val) + 1, by omega⟩ : Rat)) ^ 2 : Rat) ≤ 1 := by linarith
      exact_mod_cast this
    have hsq : |(((st0.ν.getRow ⟨pos + (q - 1 - i.val), by omega⟩).get ⟨pos + (q - 1 - j.val), by omega⟩ : Int) : ℝ) /
        (st0.d.get ⟨pos + (q - 1 - j.val) + 1, by omega⟩ : ℝ)| ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [sq_abs]; linarith
    nlinarith [abs_nonneg ((((st0.ν.getRow ⟨pos + (q - 1 - i.val), by omega⟩).get ⟨pos + (q - 1 - j.val), by omega⟩ : Int) : ℝ) /
        (st0.d.get ⟨pos + (q - 1 - j.val) + 1, by omega⟩ : ℝ))]
  have hrev : reversedTranspose A_suf = M_rev * Matrix.diagonal r_rev := by
    ext i j
    rw [Matrix.mul_diagonal]
    -- `revMat` is the permutation `r ↦ k' - 1 - r`
    have hrevM : revMat k' = Matrix.of (fun r c : Fin k' => if r.val + c.val + 1 = k' then (1 : ℝ) else 0) := by
      ext r c
      rw [revMat_apply, Matrix.of_apply]
      exact if_congr (by simp only [Fin.ext_iff, Fin.val_rev]; omega) rfl rfl
    have hsum1 : ∀ (X : Square k') (i j : Fin k'), (revMat k' * X) i j = X ⟨k' - 1 - i.val, by omega⟩ j := fun X i j => by
      rw [hrevM, Matrix.mul_apply, Finset.sum_eq_single ⟨k' - 1 - i.val, by omega⟩]
      · simp [show i.val + (k' - 1 - i.val) + 1 = k' by omega]
      · intro r _ hne; rw [Matrix.of_apply, if_neg (by intro h; apply hne; ext; dsimp; omega), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum2 : ∀ (X : Square k') (i j : Fin k'), (X * revMat k') i j = X i ⟨k' - 1 - j.val, by omega⟩ := fun X i j => by
      rw [hrevM, Matrix.mul_apply, Finset.sum_eq_single ⟨k' - 1 - j.val, by omega⟩]
      · simp [show (k' - 1 - j.val) + j.val + 1 = k' by omega]
      · intro r _ hne; rw [Matrix.of_apply, if_neg (by intro h; apply hne; ext; dsimp; omega), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    unfold reversedTranspose
    rw [hsum2, hsum1]
    simp only [A_suf, A_full, suffixBlock, hostBlockR, Matrix.submatrix_apply, suffixIdx,
      Matrix.transpose_apply, Matrix.of_apply]
    have idx_j : s_trim + (k' - 1 - j.val) = q - 1 - j.val := by omega
    have idx_i : s_trim + (k' - 1 - i.val) = q - 1 - i.val := by omega
    simp only [Fin.mk_le_mk, idx_j, idx_i]
    dsimp only [M_rev, r_rev, Matrix.of_apply]
    by_cases heq : i.val = j.val
    · have hxj : pos + (q - 1 - j.val) < n := by omega
      have hdiag : caMu st0 pos (q - 1 - j.val) (q - 1 - j.val) = 1 := by
        unfold caMu
        rw [dif_pos hxj, dif_pos hxj, Hex.GramSchmidt.Int.coeffs_diag, Rat.cast_one]
      rw [if_pos heq, one_mul, if_pos (show q - 1 - j.val ≤ q - 1 - i.val by omega), heq, hdiag, mul_one]
    · by_cases hlt : i.val < j.val
      · have hxi : pos + (q - 1 - i.val) < n := by omega
        have hxj : pos + (q - 1 - j.val) < n := by omega
        rw [if_neg heq, if_pos hlt, if_pos (show q - 1 - j.val ≤ q - 1 - i.val by omega)]
        have hmu := HexLLLTheory.lllState_ν_eq_coeffs st0 hbdry.valid (pos + (q - 1 - i.val)) (pos + (q - 1 - j.val)) (by omega) (by omega) (by omega)
        have hd_pos : 0 < (st0.d.get ⟨pos + (q - 1 - j.val) + 1, by omega⟩ : Rat) := by
          exact_mod_cast (hbdry.determinant ⟨pos + (q - 1 - j.val) + 1, by omega⟩).1
        have hmu_eq : Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b)
            ⟨pos + (q - 1 - i.val), hxi⟩ ⟨pos + (q - 1 - j.val), hxj⟩ =
            ((st0.ν.getRow ⟨pos + (q - 1 - i.val), hxi⟩).get ⟨pos + (q - 1 - j.val), hxj⟩ : Rat) /
              (st0.d.get ⟨pos + (q - 1 - j.val) + 1, by omega⟩ : Rat) := by
          rw [eq_div_iff hd_pos.ne']; exact (hmu.trans (mul_comm _ _)).symm
        unfold caMu
        rw [dif_pos hxi, dif_pos hxj, hmu_eq]
        push_cast; ring
      · rw [if_neg heq, if_neg hlt, zero_mul, if_neg (show ¬ (q - 1 - j.val ≤ q - 1 - i.val) by omega)]
  exact ⟨hr_pos, hMtri, hMdiag, hMsize, hrev⟩

private theorem svpA_alignToDword_ofNat {a : Nat} (_ha : a < 2 ^ 64) :
    alignToDword (BitVec.ofNat 64 a) = BitVec.ofNat 64 ((a / 8) * 8) := by
  unfold alignToDword
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
      BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h3 : i < 3
  · have ht7 : Nat.testBit 7 i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    rw [ht7, Bool.not_true, Bool.and_false, Nat.testBit_eq_decide_div_mod_eq]
    have hmul : ((a / 8) * 8) / 2 ^ i % 2 = 0 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    exact (decide_eq_false (by omega)).symm
  · have ht7 : Nat.testBit 7 i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 8 ≤ 2 ^ i := by
        calc 8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.div_eq_of_lt (by omega)]; decide
    rw [ht7, Bool.not_false, Bool.and_true,
        Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 8 * 2 ^ (i - 3) := by
      rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add, show 3 + (i - 3) = i by omega]
    have hd1 : a / 2 ^ i = (a / 8) / 2 ^ (i - 3) := by rw [hpow, Nat.div_div_eq_div_mul]
    have hd2 : ((a / 8) * 8) / 2 ^ i = (a / 8) / 2 ^ (i - 3) := by
      rw [hpow, Nat.mul_comm (a / 8) 8, Nat.mul_div_mul_left _ _ (by decide : 0 < 8)]
    rw [hd1, hd2]

private theorem svpA_byteOffset_ofNat {a : Nat} (_ha : a < 2 ^ 64) :
    byteOffset (BitVec.ofNat 64 a) = a % 8 := by
  unfold byteOffset
  have h : BitVec.ofNat 64 a &&& 7#64 = BitVec.ofNat 64 (a % 8) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
    simp only [hi, decide_true, Bool.true_and]
    by_cases h3 : i < 3
    · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl
      · simp only [Nat.testBit_zero, decide_true, Bool.and_true]; exact decide_eq_decide.mpr (by omega)
      · simp only [Nat.testBit_eq_decide_div_mod_eq, decide_true, Bool.and_true]; exact decide_eq_decide.mpr (by omega)
      · simp only [Nat.testBit_eq_decide_div_mod_eq, decide_true, Bool.and_true]; exact decide_eq_decide.mpr (by omega)
    · have hpow : 8 ≤ 2 ^ i := by
        calc 8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have h7 : Nat.testBit 7 i = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega)]; decide
      have hm : Nat.testBit (a % 8) i = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega)]; decide
      rw [h7, hm, Bool.and_false]
  rw [h, bv64_toNat_eq (by omega)]

theorem w14A_s2_readU_eq {s s' : State} {ptr k : Nat}
    (hlt : ptr + 8 * halfWordsFor (colUpperCount k) < 2 ^ 64) (hal : ptr % 8 = 0)
    (h : ∀ dw, dw < halfWordsFor (colUpperCount k) → rdW s' (ptr + 8 * dw) = rdW s (ptr + 8 * dw)) :
    readUnitUpperH16Mat s' ptr k = readUnitUpperH16Mat s ptr k := by
  ext i j
  unfold readUnitUpperH16Mat
  dsimp only [Matrix.of_apply]
  by_cases hij : i.val = j.val
  · rw [if_pos hij, if_pos hij]
  rw [if_neg hij, if_neg hij]
  by_cases hl : i.val < j.val
  · rw [if_pos hl, if_pos hl]
    have hidx := colUpperIdx_lt hl j.isLt
    have h64 : ptr + 2 * colUpperIdx i.val j.val < 2 ^ 64 := by unfold halfWordsFor at hlt; omega
    unfold getH16
    refine congrArg BitVec.toInt ?_
    have hw0 := h ((2 * colUpperIdx i.val j.val) / 8) (by unfold halfWordsFor; omega)
    have hal2 : (ptr + 2 * colUpperIdx i.val j.val) / 8 * 8 =
        ptr + 8 * ((2 * colUpperIdx i.val j.val) / 8) := by omega
    have hw : rdW s' ((ptr + 2 * colUpperIdx i.val j.val) / 8 * 8) =
        rdW s ((ptr + 2 * colUpperIdx i.val j.val) / 8 * 8) := by rw [hal2]; exact hw0
    unfold rdW at hw
    unfold rdH MachineState.getHalfword
    rw [svpA_alignToDword_ofNat h64, svpA_byteOffset_ofNat h64, hw]
  · rw [if_neg hl, if_neg hl]

/-- `D_fp` at `u133` agrees with `D_fp` at `e97` (the state right after `dualFindExtremum`'s call setup). -/
private theorem w14A_s2_dsuf_eq {heap1 pos q s_trim j : Nat} {u133 e97 s98 s87 : State}
    (hsp : heap1 + w14TotalScratchBytes ≤ 2 ^ 64) (hj : s_trim + j < q) (hq : q ≤ 64)
    (hmu : ∀ addr, addr < 2 ^ 64 → addr ≠ caPtr heap1 CA_H_VAL_OFF →
      (addr < caPtr heap1 CA_DESC_SCALE_OFF ∨ caPtr heap1 (CA_DESC_SCALE_OFF + 88) ≤ addr) →
      rdW u133 addr = rdW s98 addr)
    (h98 : s98.mem = s87.mem) (h97 : e97.mem = s87.mem) :
    getU u133 ((w14CellBareissCfg heap1 pos q).dOutPtr (s_trim + j)) W14_L_D =
      getU e97 (caPtr heap1 CA_D_FP_OFF + 8 * (s_trim * W14_L_D) + 8 * W14_L_D * j) W14_L_D :=
  getU_congr_ptr fun l hl => by
    have heqA : (w14CellBareissCfg heap1 pos q).dOutPtr (s_trim + j) + 8 * l =
        caPtr heap1 CA_D_FP_OFF + 8 * (s_trim * W14_L_D) + 8 * W14_L_D * j + 8 * l := by
      unfold w14CellBareissCfg CellBareissCfg.dOutPtr; dsimp only; ring
    have hTot := w14TotalScratchBytes_val
    have hCA := ca_base_off_val
    have hlt : caPtr heap1 CA_D_FP_OFF + 8 * (s_trim * W14_L_D) + 8 * W14_L_D * j + 8 * l < 2 ^ 64 := by
      unfold W14_L_D at hl; unfold caPtr CA_D_FP_OFF W14_L_D; omega
    rw [heqA]
    exact (hmu _ hlt (by unfold caPtr CA_D_FP_OFF CA_H_VAL_OFF; omega)
      (Or.inr (by unfold caPtr CA_D_FP_OFF CA_DESC_SCALE_OFF; omega))).trans
      (by unfold rdW MachineState.getMem; rw [h98, h97])

private theorem w14A_s2_lt64 {heap1 off y : Nat} (hsp : heap1 + w14TotalScratchBytes ≤ 2 ^ 64)
    (h : off + y < COMP_ARENA_BYTES) : caPtr heap1 off + y < 2 ^ 64 := by
  have hTot := w14TotalScratchBytes_val
  have hCA := ca_base_off_val
  have hCAB : COMP_ARENA_BYTES = 92274688 := rfl
  unfold caPtr; omega

private theorem w14A_s2_lt64' {heap1 off y1 y2 : Nat} (hsp : heap1 + w14TotalScratchBytes ≤ 2 ^ 64)
    (h : off + y1 + y2 < COMP_ARENA_BYTES) : caPtr heap1 off + y1 + y2 < 2 ^ 64 := by
  have hTot := w14TotalScratchBytes_val
  have hCA := ca_base_off_val
  have hCAB : COMP_ARENA_BYTES = 92274688 := rfl
  unfold caPtr; omega

private theorem w14A_s2_abs_div {x : Int}
    (h : |(x : ℝ) / (2 : ℝ) ^ (64 * W14_W_INV)| ≤ 1 / 2) : |x| ≤ 2 ^ 319 := by
  have hW : (2 : ℝ) ^ (64 * W14_W_INV) = 2 ^ 320 := by unfold W14_W_INV; norm_num
  rw [hW, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 320), div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ 320)] at h
  have h3 : ((|x| : Int) : ℝ) ≤ (((2 : Int) ^ 319 : Int) : ℝ) := by
    rw [Int.cast_abs]; push_cast; linarith [show (1 / 2 : ℝ) * 2 ^ 320 = 2 ^ 319 by norm_num]
  exact_mod_cast h3

private theorem w14A_s2_hp_fit {x : Int} (hx : |x| ≤ 2 ^ 319) :
    -(2 ^ (64 * W14_L_MU_LO - 1) : Int) ≤ roundShiftWords x 4 ∧
    roundShiftWords x 4 < (2 ^ (64 * W14_L_MU_LO - 1) : Int) := by
  have herr := roundShiftWords_abs_le x 4
  have huR : |(x : ℝ)| ≤ (2 : ℝ) ^ (319 : Nat) := by exact_mod_cast hx
  have hdiv : |(x : ℝ) / (2 : ℝ) ^ (64 * 4)| ≤ (2 : ℝ) ^ (63 : Nat) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (64 * 4))]
    exact (div_le_div_of_nonneg_right huR (by positivity)).trans (by norm_num)
  have htri := abs_sub_abs_le_abs_sub (roundShiftWords x 4 : ℝ) ((x : ℝ) / (2 : ℝ) ^ (64 * 4))
  have habs : |(roundShiftWords x 4 : ℝ)| < ((2 : Int) ^ 127 : ℝ) := by
    push_cast; norm_num at hdiv ⊢; linarith
  have habsZ : |roundShiftWords x 4| < 2 ^ 127 := by
    have h3 : ((|roundShiftWords x 4| : Int) : ℝ) < (((2 : Int) ^ 127 : Int) : ℝ) := by
      rw [Int.cast_abs]; exact_mod_cast habs
    exact_mod_cast h3
  have := abs_lt.mp habsZ; unfold W14_L_MU_LO; omega

private theorem w14A_s2_ratio {Dq Dm rq r0 : ℝ} (hDm : 0 < Dm) (hr0 : 0 < r0)
    (h1 : Dq / (2 : ℝ) ^ (320 : Nat) ≤ (1 + (2 : ℝ) ^ (-76 : Int)) * rq)
    (h2 : (1 - (2 : ℝ) ^ (-76 : Int)) * r0 ≤ Dm / (2 : ℝ) ^ (320 : Nat))
    (hsp : rq / r0 ≤ (2 : ℝ) ^ (32 : Nat)) : Dq / Dm ≤ (2 : ℝ) ^ (33 : Nat) := by
  have hsc : (0 : ℝ) < (2 : ℝ) ^ (320 : Nat) := by positivity
  have ha := (div_le_iff₀ hsc).mp h1
  have hb := (le_div_iff₀ hsc).mp h2
  have hc := (div_le_iff₀ hr0).mp hsp
  have hε : (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-76 : Int) := by positivity
  have hcc : (1 + (2 : ℝ) ^ (-76 : Int)) * (2 : ℝ) ^ (32 : Nat) ≤
      (2 : ℝ) ^ (33 : Nat) * (1 - (2 : ℝ) ^ (-76 : Int)) := by norm_num
  rw [div_le_iff₀ hDm]
  calc Dq ≤ (1 + (2 : ℝ) ^ (-76 : Int)) * rq * (2 : ℝ) ^ (320 : Nat) := ha
    _ ≤ (1 + (2 : ℝ) ^ (-76 : Int)) * ((2 : ℝ) ^ (32 : Nat) * r0) * (2 : ℝ) ^ (320 : Nat) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hε) hsc.le
    _ = ((1 + (2 : ℝ) ^ (-76 : Int)) * (2 : ℝ) ^ (32 : Nat)) * (r0 * (2 : ℝ) ^ (320 : Nat)) := by ring
    _ ≤ ((2 : ℝ) ^ (33 : Nat) * (1 - (2 : ℝ) ^ (-76 : Int))) * (r0 * (2 : ℝ) ^ (320 : Nat)) :=
        mul_le_mul_of_nonneg_right hcc (by positivity)
    _ = (2 : ℝ) ^ (33 : Nat) * ((1 - (2 : ℝ) ^ (-76 : Int)) * r0 * (2 : ℝ) ^ (320 : Nat)) := by ring
    _ ≤ (2 : ℝ) ^ (33 : Nat) * Dm := mul_le_mul_of_nonneg_left hb (by positivity)

private theorem w14A_s2_dpos {dS : Int} {Dq Dm Hm : Nat} (hHm : 0 < Hm)
    (hDq : 0 < Dq) (hDm : 0 < Dm) (hmin : Dm ≤ Dq) (hratio : (Dq : ℝ) / (Dm : ℝ) ≤ (2 : ℝ) ^ (33 : Nat))
    (hs1 : (dS : ℝ) / (2 : ℝ) ^ (128 : Nat) ≤ (Hm : ℝ) * Real.sqrt ((Dm : ℝ) / (Dq : ℝ)))
    (hs2 : |(dS : ℝ) / (2 : ℝ) ^ (128 : Nat) / ((Hm : ℝ) * Real.sqrt ((Dm : ℝ) / (Dq : ℝ))) - 1| ≤
      Real.sqrt ((Dq : ℝ) / (Dm : ℝ)) / (2 : ℝ) ^ (128 : Nat)) :
    0 < dS ∧ dS ≤ (Hm : Int) * 2 ^ 128 := by
  have hDqR : (0 : ℝ) < Dq := Nat.cast_pos.mpr hDq
  have hDmR : (0 : ℝ) < Dm := Nat.cast_pos.mpr hDm
  have hHmR : (0 : ℝ) < Hm := Nat.cast_pos.mpr hHm
  have h128 : (0 : ℝ) < (2 : ℝ) ^ (128 : Nat) := by positivity
  have hsqrt_le : Real.sqrt ((Dq : ℝ) / (Dm : ℝ)) ≤ (2 : ℝ) ^ (17 : Nat) := by
    calc _ ≤ Real.sqrt ((2 : ℝ) ^ (33 : Nat)) := Real.sqrt_le_sqrt hratio
      _ ≤ Real.sqrt (((2 : ℝ) ^ (17 : Nat)) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = (2 : ℝ) ^ (17 : Nat) := Real.sqrt_sq (by positivity)
  have hle1 : (Dm : ℝ) / (Dq : ℝ) ≤ 1 := (div_le_one hDqR).mpr (by exact_mod_cast hmin)
  have hs1' : Real.sqrt ((Dm : ℝ) / (Dq : ℝ)) ≤ 1 := (Real.sqrt_le_sqrt hle1).trans_eq Real.sqrt_one
  have hid_pos : 0 < (Hm : ℝ) * Real.sqrt ((Dm : ℝ) / (Dq : ℝ)) :=
    mul_pos hHmR (Real.sqrt_pos.mpr (div_pos hDmR hDqR))
  constructor
  · have herr_lt : Real.sqrt ((Dq : ℝ) / (Dm : ℝ)) / (2 : ℝ) ^ (128 : Nat) < 1 := by
      calc _ ≤ (2 : ℝ) ^ (17 : Nat) / (2 : ℝ) ^ (128 : Nat) := div_le_div_of_nonneg_right hsqrt_le h128.le
        _ < 1 := by norm_num
    have hq : 0 < (dS : ℝ) / (2 : ℝ) ^ (128 : Nat) / ((Hm : ℝ) * Real.sqrt ((Dm : ℝ) / (Dq : ℝ))) := by
      have := (abs_le.mp hs2).1; linarith
    have hq2 : 0 < (dS : ℝ) / (2 : ℝ) ^ (128 : Nat) := (div_pos_iff_of_pos_right hid_pos).mp hq
    have hq3 : (0 : ℝ) < dS := (div_pos_iff_of_pos_right h128).mp hq2
    exact_mod_cast hq3
  · have h3 := (div_le_iff₀ h128).mp hs1
    have h4 : (dS : ℝ) ≤ (Hm : ℝ) * (2 : ℝ) ^ (128 : Nat) := by
      calc (dS : ℝ) ≤ (Hm : ℝ) * Real.sqrt ((Dm : ℝ) / (Dq : ℝ)) * (2 : ℝ) ^ (128 : Nat) := h3
        _ ≤ (Hm : ℝ) * 1 * (2 : ℝ) ^ (128 : Nat) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1' hHmR.le) h128.le
        _ = (Hm : ℝ) * (2 : ℝ) ^ (128 : Nat) := by ring
    exact_mod_cast h4

private theorem ptr_off8_ne {p i j : Nat} (h : i ≠ j) : p + 8 * i ≠ p + 8 * j := by omega
private theorem ptr_off8_ne0 {p j : Nat} (h : j ≠ 0) : p ≠ p + 8 * j := by omega

private theorem caPtr_zero_add (heap1 off : Nat) : caPtr heap1 0 + off = caPtr heap1 off := by
  unfold caPtr; rw [Nat.add_zero]

private theorem caPtr_add_eq {heap1 a b : Nat} (h : a = b) :
    BitVec.ofNat 64 (caPtr heap1 0 + a) = BitVec.ofNat 64 (caPtr heap1 b) := by
  rw [caPtr_zero_add, h]

private theorem w14A_s2_buf_ca {maxDim S a b p k : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (off words : Nat) (hal : off % 8 = 0) (hle : off + 8 * words ≤ COMP_ARENA_BYTES) (w : Bool) :
    BufOk (w6ExtRegs cfg1 p k S a b) (w6Image cfg1) (caPtr (w6Heap cfg1 p k a b) off) words w := by
  have hregs_eq := w6ExtRegs_zero cfg1 hw.hoff0 p k S a b
  have hheap_eq : w6Heap cfg1 p k a b = riscvDimensionOutputBase p k + outputBytes p k a b := by
    unfold w6Heap; rw [hw.hoff0, Nat.add_zero]
  rw [hregs_eq, hheap_eq]
  exact w14_arena_bufOk (hw.w14_scratch_le hkp hp) hal hle (by rw [← hheap_eq]; exact hw.w14_space_lt hkp hp)

private theorem w14A_s2_ctrl_buf {maxDim S a b p k : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (off : Nat) (hoff : off + 8 ≤ W6_EXTRA_BYTES) (hal : off % 8 = 0) (w : Bool) :
    BufOk (w6ExtRegs cfg1 p k S a b) (w6Image cfg1) (w6Heap cfg1 p k a b + W6_BASE_OFF + off) 1 w := by
  have hregs_eq := w6ExtRegs_zero cfg1 hw.hoff0 p k S a b
  have hheap_eq : w6Heap cfg1 p k a b = riscvDimensionOutputBase p k + outputBytes p k a b := by
    unfold w6Heap; rw [hw.hoff0, Nat.add_zero]
  rw [hregs_eq, hheap_eq]
  have heq : riscvDimensionOutputBase p k + outputBytes p k a b + W6_BASE_OFF + off =
      (riscvDimensionOutputBase p k + outputBytes p k a b) + (W6_BASE_OFF + off) := by omega
  rw [heq]
  have hwb8 : W6_BASE_OFF % 8 = 0 := by decide
  have htot := w14TotalScratchBytes_val
  have hsc : CellLayout64.scratchBytes = 297132359760 := by decide
  have hex := w6_extra_bytes_val
  exact w14_scratch_bufOk (hw.w14_scratch_le hkp hp) (by omega) (by unfold W6_BASE_OFF; omega)
    (by rw [← hheap_eq]; exact hw.w14_space_lt hkp hp)

private theorem w14A_s2_fetch {cfg1 : W6Config}
    (hslSvp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualSvp) (w14DualSvpModeBCode (w14EntryBase cfg1)))
    (idx : Nat) (hi : idx < 216) (st : State)
    (hp : st.pc = pcAt (w14EntryBase cfg1 + w14OffDualSvp + idx)) :
    fetch (w6Image cfg1) st = some ((w14DualSvpModeBCode 0)[idx]'(by rw [w14DualSvpModeBCode_length]; omega)) := by
  rw [← svp_p0_idx_eq (w14EntryBase cfg1) idx hi]; exact fetch_svp_p0 hslSvp hi hp

/-- Stage 2a (`59..86` → `87`): `dualReverseW` + `dualWtuSolve`. -/
private theorem w14_dual_svp_stage2a_at {maxDim S a b p k n pos q s_trim : Nat} {cfg1 : W6Config}
    {st0 : Core.State n n} {s59 : State}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hq64 : q ≤ 64) (hposq : pos + q ≤ n)
    (hs_lt : s_trim < q) (hk2 : 2 ≤ q - s_trim)
    (hslSvp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualSvp) (w14DualSvpModeBCode (w14EntryBase cfg1)))
    (hslLib : W14LibSlices (w6Image cfg1) (w14EntryBase cfg1 + w14OffLib))
    (hbdry : TargetBounds.Boundary st0)
    (hred : PrefixSizeReduced st0.b (pos + q))
    (hpc : s59.pc = pcAt (w14EntryBase cfg1 + w14OffDualSvp + 59))
    (hx10 : s59.getReg .x10 = BitVec.ofNat 64 s_trim)
    (hx11 : s59.getReg .x11 = BitVec.ofNat 64 (q - s_trim))
    (hx24 : s59.getReg .x24 = BitVec.ofNat 64 (caPtr (w6Heap cfg1 p k a b) 0))
    (hx26 : s59.getReg .x26 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx27 : s59.getReg .x27 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hctrlQ : rdW s59 (w6Heap cfg1 p k a b + W6_BASE_OFF + 328) = BitVec.ofNat 64 q)
    (hD59 : ∀ i (hiq : i < q), getU s59 ((w14CellBareissCfg (w6Heap cfg1 p k a b) pos q).dOutPtr i) W14_L_D =
      bareissRoundU W14_P_WORDS (st0.d.get ⟨pos + i + 1, by omega⟩)
        (st0.d.get ⟨pos + i, by omega⟩))
    (hMU59 : ∀ i j (hji : j < i) (hiq : i < q),
      getS s59 ((w14CellBareissCfg (w6Heap cfg1 p k a b) pos q).muOutPtr i j) W14_L_INV =
        bareissRoundS W14_P_WORDS ((st0.ν.getRow ⟨pos + i, by omega⟩).get ⟨pos + j, by omega⟩)
          (st0.d.get ⟨pos + j + 1, by omega⟩) ∧
      getS s59 ((w14CellBareissCfg (w6Heap cfg1 p k a b) pos q).muOutPtr j i) W14_L_INV =
        bareissRoundS W14_P_WORDS ((st0.ν.getRow ⟨pos + i, by omega⟩).get ⟨pos + j, by omega⟩)
          (st0.d.get ⟨pos + j + 1, by omega⟩)) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    let base := w14EntryBase cfg1 + w14OffDualSvp
    let k' := q - s_trim
    let A_suf := suffixBlock (hostBlockR st0 pos q hposq) s_trim (le_of_lt hs_lt)
    let r_rev : Fin k' → ℝ := fun i => Real.sqrt (caBSq st0 pos (q - 1 - i.val))
    let M_rev : Square k' := Matrix.of fun i j =>
      if i.val = j.val then 1
      else if i.val < j.val then
        (((st0.ν.getRow ⟨pos + (q - 1 - i.val), by omega⟩).get ⟨pos + (q - 1 - j.val), by omega⟩ : Int) : ℝ) /
          (st0.d.get ⟨pos + (q - 1 - j.val) + 1, by omega⟩ : ℝ)
      else 0
    ∃ s87 : State,
      GuardedRunsLe regs1 (w6Image cfg1) s59 s87
        (28 + reverseWCyc k' W14_L_INV + wtuTotalCyc (w14WtuCfg k'))
        (28 + reverseWCyc k' W14_L_INV + wtuTotalCyc (w14WtuCfg k')) ∧
      s87.pc = pcAt (base + 87) ∧
      s87.getReg .x8 = BitVec.ofNat 64 s_trim ∧
      s87.getReg .x9 = BitVec.ofNat 64 k' ∧
      s87.getReg .x18 = BitVec.ofNat 64 q ∧
      s87.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) ∧
      s87.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      s87.getReg .x27 = BitVec.ofNat 64 heap1 ∧
      MemOnlyIn s59 s87 (caPtr heap1 0) (caPtr heap1 COMP_ARENA_BYTES) ∧
      (∀ i (hiq : i < q), getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr i) W14_L_D =
        bareissRoundU W14_P_WORDS (st0.d.get ⟨pos + i + 1, by omega⟩) (st0.d.get ⟨pos + i, by omega⟩)) ∧
      let T_hat : Square k' := Matrix.of fun i j =>
        if i.val ≤ j.val then (getS s87 ((w14WtuMem heap1).tEntry (w14WtuCfg k') i.val j.val) W14_L_INV : ℝ) / ((2 : ℝ) ^ (64 * W14_W_INV)) else 0
      let U_87 : IntMat k' := readUnitUpperH16Mat s87 (caPtr heap1 CA_U_H16_OFF) k'
      let R_87 : Square k' := M_rev * T_hat - castBasis U_87
      let G_inv : Square k' := Matrix.diagonal (fun i => (r_rev i)⁻¹) * (M_rev⁻¹ * R_87 * T_hat⁻¹) * Matrix.diagonal r_rev
      (∀ i, 0 < r_rev i) ∧
      T_hat.IsUpperTriangular ∧ (∀ i, T_hat i i = 1) ∧
      (∀ i j : Fin k', i < j → |T_hat i j| ≤ 1 / 2) ∧
      U_87.det = 1 ∧
      reversedDual A_suf * castBasis U_87 = (1 - G_inv) * (Matrix.diagonal (fun i => (r_rev i)⁻¹) * T_hat) ∧
      (∀ a b : Fin k', b ≤ a → G_inv a b = 0) ∧ (1 - G_inv).det = 1 ∧
      (∀ a b : Fin k', a < b →
        let d := b.val - a.val
        |(M_rev⁻¹ * R_87 * T_hat⁻¹) a b| ≤
          (((k' : ℝ) / 2) * (1 / (2 * (2 : ℝ) ^ (320 : Nat))) + (1 / 2) / (2 : ℝ) ^ (320 : Nat)) *
            (((d * (d + 1) : Nat) : ℝ) / 2) * ((3 : ℝ) / 2) ^ (d - 1)) := by
  intro heap1 regs1 base k' A_suf r_rev M_rev
  change s59.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) at hx24
  change s59.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) at hx26
  change s59.getReg .x27 = BitVec.ofNat 64 heap1 at hx27
  have hregs_eq : regs1 = dimensionRegions p k (w6Image cfg1) S a b := w6ExtRegs_zero cfg1 hw.hoff0 p k S a b
  have hheap_eq : heap1 = riscvDimensionOutputBase p k + outputBytes p k a b := by
    unfold heap1 w6Heap; rw [hw.hoff0, Nat.add_zero]
  have hscr_le := hw.w14_scratch_le hkp hp
  have hsp_lt := hw.w14_space_lt hkp hp
  have hbeta180 : cfg1.beta ≤ 180 := hw.hs1.cfg_valid.2.2.2.2.2.2.1
  have hkQ : k' ≤ W14_MAX_Q := by unfold W14_MAX_Q; omega
  have hq64' : k' ≤ 64 := by omega
  have hf : ∀ idx (hi : idx < 216) (st : State), st.pc = pcAt (base + idx) →
      fetch (w6Image cfg1) st = some ((w14DualSvpModeBCode 0)[idx]'(by rw [w14DualSvpModeBCode_length]; omega)) :=
    w14A_s2_fetch hslSvp
  have hbuf_ca : ∀ off words (hal : off % 8 = 0) (hle : off + 8 * words ≤ COMP_ARENA_BYTES) (w : Bool),
      BufOk regs1 (w6Image cfg1) (caPtr heap1 off) words w :=
    w14A_s2_buf_ca hw hkp hp
  have hctrl_buf : ∀ off (hoff : off + 8 ≤ W6_EXTRA_BYTES) (hal : off % 8 = 0) (w : Bool),
      BufOk regs1 (w6Image cfg1) (heap1 + W6_BASE_OFF + off) 1 w :=
    w14A_s2_ctrl_buf hw hkp hp
  -- `59..69` (`dualReverseW`)
  obtain ⟨p60, r59, hp60, hm60, hx8_60, hr60⟩ := step_mv_ex (regions := regs1) (hf 59 (by decide) s59 hpc) hpc (by decide)
  obtain ⟨p61, r60, hp61, hm61, hx9_61, hr61⟩ := step_mv_ex (regions := regs1) (hf 60 (by decide) p60 hp60) hp60 (by decide)
  obtain ⟨p62, r61, hp62, hm62, hx18_62, hr62⟩ := step_ld_buf_ex (regions := regs1) (hf 61 (by decide) p61 hp61) hp61
    (hctrl_buf 328 (by decide) (by decide) false) (i := 0) (by decide)
    (by rw [hr61 .x26 (by decide), hr60 .x26 (by decide), hx26, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨p64, r6264, hp64, hm64, hx10_64, hr6264⟩ := step_lui_add_ex (regs := regs1) (hf 62 (by decide) p62 hp62) (hf 63 (by decide))
    hp62 (by decide) (by decide) (by decide) ((hr62 .x24 (by decide)).trans ((hr61 .x24 (by decide)).trans ((hr60 .x24 (by decide)).trans hx24))) (by decide)
  obtain ⟨p66, r6466, hp66, hm66, hx11_66, hr6466⟩ := step_lui_add_ex (regs := regs1) (hf 64 (by decide) p64 hp64) (hf 65 (by decide))
    hp64 (by decide) (by decide) (by decide) ((hr6264 .x24 (by decide) (by decide)).trans ((hr62 .x24 (by decide)).trans ((hr61 .x24 (by decide)).trans ((hr60 .x24 (by decide)).trans hx24)))) (by decide)
  obtain ⟨p67, r66, hp67, hm67, hx12_67, hr67⟩ := step_mv_ex (regions := regs1) (hf 66 (by decide) p66 hp66) hp66 (by decide)
  obtain ⟨p68, r67, hp68, hm68, hx13_68, hr68⟩ := step_mv_ex (regions := regs1) (hf 67 (by decide) p67 hp67) hp67 (by decide)
  obtain ⟨p69, r68, hp69, hm69, hx14_69, hr69⟩ := step_li12_ex (regions := regs1) (hf 68 (by decide) p68 hp68) hp68 (by decide)
  have hjl69 : pcAt (base + 69) + signExtend21 (relJalOff 3102 717) = pcAt (w14EntryBase cfg1 + w14OffLib + w14OffModeB + modeBOffRevW) := by
    have h1 : base + 69 = w14EntryBase cfg1 + 3102 := by unfold base w14OffDualSvp; omega
    have h2 : w14EntryBase cfg1 + w14OffLib + w14OffModeB + modeBOffRevW = w14EntryBase cfg1 + 717 := by
      unfold w14OffLib w14OffModeB modeBOffRevW; omega
    rw [h1, h2]; exact svp_pcAt_jl (w14EntryBase cfg1) rfl (by decide) (by decide)
  obtain ⟨p70, r69, hp70, hm70, hx1_70, hr70⟩ := step_jal_ex (regions := regs1) (hf 69 (by decide) p69 hp69) hp69 hjl69 (by decide)
  have hmp70 : p70.mem = s59.mem := hm70.trans (hm69.trans (hm68.trans (hm67.trans (hm66.trans (hm64.trans (hm62.trans (hm61.trans hm60)))))))
  have hx8_70 : p70.getReg .x8 = BitVec.ofNat 64 s_trim := by
    rw [hr70 .x8 (by decide), hr69 .x8 (by decide), hr68 .x8 (by decide), hr67 .x8 (by decide),
        hr6466 .x8 (by decide) (by decide), hr6264 .x8 (by decide) (by decide), hr62 .x8 (by decide),
        hr61 .x8 (by decide), hx8_60, hx10]
  have hx9_70 : p70.getReg .x9 = BitVec.ofNat 64 k' := by
    rw [hr70 .x9 (by decide), hr69 .x9 (by decide), hr68 .x9 (by decide), hr67 .x9 (by decide),
        hr6466 .x9 (by decide) (by decide), hr6264 .x9 (by decide) (by decide), hr62 .x9 (by decide),
        hx9_61, hr60 .x11 (by decide), hx11]
  have hx18_70 : p70.getReg .x18 = BitVec.ofNat 64 q := by
    rw [hr70 .x18 (by decide), hr69 .x18 (by decide), hr68 .x18 (by decide), hr67 .x18 (by decide),
        hr6466 .x18 (by decide) (by decide), hr6264 .x18 (by decide) (by decide), hx18_62, Nat.mul_zero, Nat.add_zero]
    rw [show rdW p61 _ = rdW s59 _ by unfold rdW MachineState.getMem; rw [hm61, hm60]]; exact hctrlQ
  have hx24_70 : p70.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) := by
    rw [hr70 .x24 (by decide), hr69 .x24 (by decide), hr68 .x24 (by decide), hr67 .x24 (by decide),
        hr6466 .x24 (by decide) (by decide), hr6264 .x24 (by decide) (by decide), hr62 .x24 (by decide),
        hr61 .x24 (by decide), hr60 .x24 (by decide), hx24]
  have hx26_70 : p70.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) := by
    rw [hr70 .x26 (by decide), hr69 .x26 (by decide), hr68 .x26 (by decide), hr67 .x26 (by decide),
        hr6466 .x26 (by decide) (by decide), hr6264 .x26 (by decide) (by decide), hr62 .x26 (by decide),
        hr61 .x26 (by decide), hr60 .x26 (by decide), hx26]
  have hx27_70 : p70.getReg .x27 = BitVec.ofNat 64 heap1 := by
    rw [hr70 .x27 (by decide), hr69 .x27 (by decide), hr68 .x27 (by decide), hr67 .x27 (by decide),
        hr6466 .x27 (by decide) (by decide), hr6264 .x27 (by decide) (by decide), hr62 .x27 (by decide),
        hr61 .x27 (by decide), hr60 .x27 (by decide), hx27]
  -- Call `dualReverseW_spec` (`69 → 70`)
  have hW_buf : BufOk regs1 (w6Image cfg1) (caPtr heap1 CA_W_FP_OFF) (k' * k' * W14_L_INV) true :=
    hbuf_ca CA_W_FP_OFF (k' * k' * W14_L_INV) (by decide)
      (by have : k' * k' * 6 ≤ 64 * 64 * 6 := Nat.mul_le_mul_right 6 (Nat.mul_le_mul hq64' hq64'); unfold CA_W_FP_OFF W14_L_INV COMP_ARENA_BYTES; omega) true
  have hMU_buf : BufOk regs1 (w6Image cfg1) (caPtr heap1 CA_MU_FP_OFF) (q * q * W14_L_INV) false :=
    hbuf_ca CA_MU_FP_OFF (q * q * W14_L_INV) (by decide)
      (by have : q * q * 6 ≤ 64 * 64 * 6 := Nat.mul_le_mul_right 6 (Nat.mul_le_mul hq64 hq64); unfold CA_MU_FP_OFF W14_L_INV COMP_ARENA_BYTES; omega) false
  obtain ⟨s70, rRW, hp70', hcs70, hm70_rw, hW_eq⟩ :=
    dualReverseW_spec hslLib.modeB.slRevW hW_buf hMU_buf
      (Or.inr (by have : q * q * 6 ≤ 64 * 64 * 6 := Nat.mul_le_mul_right 6 (Nat.mul_le_mul hq64 hq64); unfold caPtr CA_MU_FP_OFF CA_W_FP_OFF W14_L_INV; omega))
      hs_lt (by omega) (by decide) (by decide) (by unfold base w14EntryBase LBL_w6_entry w14OffDualSvp; omega)
      hp70 hx1_70
      (by rw [hr70 .x10 (by decide), hr69 .x10 (by decide), hr68 .x10 (by decide), hr67 .x10 (by decide), hr6466 .x10 (by decide) (by decide), hx10_64]; exact caPtr_add_eq (by unfold CA_W_FP_OFF; decide))
      (by rw [hr70 .x11 (by decide), hr69 .x11 (by decide), hr68 .x11 (by decide), hr67 .x11 (by decide), hx11_66]; exact caPtr_add_eq (by unfold CA_MU_FP_OFF; decide))
      (by rw [hr70 .x12 (by decide), hr69 .x12 (by decide), hr68 .x12 (by decide), hx12_67, hr6466 .x18 (by decide) (by decide), hr6264 .x18 (by decide) (by decide), hx18_62, Nat.mul_zero, Nat.add_zero]
          rw [show rdW p61 _ = rdW s59 _ by unfold rdW MachineState.getMem; rw [hm61, hm60]]; exact hctrlQ)
      (by rw [hr70 .x13 (by decide), hr69 .x13 (by decide), hx13_68, hr67 .x8 (by decide), hr6466 .x8 (by decide) (by decide), hr6264 .x8 (by decide) (by decide), hr62 .x8 (by decide), hr61 .x8 (by decide), hx8_60, hx10])
      (by rw [hr70 .x14 (by decide), hx14_69]; decide)
  have hm70_ca : MemOnlyIn s59 s70 (caPtr heap1 0) (caPtr heap1 COMP_ARENA_BYTES) :=
    (MemOnlyIn.of_mem_eq hmp70 _ _).trans (hm70_rw.mono (by unfold caPtr CA_W_FP_OFF; omega)
      (by have hkk : (q - s_trim) * (q - s_trim) ≤ 64 * 64 := Nat.mul_le_mul hq64' hq64'; simp only [caPtr, CA_W_FP_OFF, W14_L_INV, COMP_ARENA_BYTES]; omega))
  -- Exact reversed factor `M_rev` & `r_rev` of `A_suf`
  obtain ⟨hr_pos, hMtri, hMdiag, hMsize, hB_rev⟩ := hostBlockR_suffix_rev_decomp hbdry hposq hs_lt hred
  -- `70..86`: fill `w14WtuMem` descriptor + call `dualWtuSolve_matrix_spec` (`86 → 87`)
  have hwtu_desc_buf := hbuf_ca CA_DESC_WTU_OFF 6 (by decide) (by decide) true
  have hcs70_keep : ∀ r, r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x24 ∨ r = .x26 ∨ r = .x27 → s70.getReg r = p70.getReg r := fun r hr =>
    hcs70 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [IsCalleeSaved])
  obtain ⟨q71, rq70, hq71, hmq71, hx10_71, hrq70⟩ := step_addi_nat_ex (regions := regs1) (hf 70 (by decide) s70 hp70') hp70' (by decide) ((hcs70_keep .x24 (by simp)).trans hx24_70) (by decide)
  obtain ⟨q72, rq71, hq72, hw_wk, hfr_wk, hrq71⟩ := step_sd_buf_ex (regions := regs1) (hf 71 (by decide) q71 hq71) hq71 hwtu_desc_buf (i := 0) (by decide)
    (by rw [hx10_71, Nat.mul_zero, Nat.add_zero]; rw [caPtr_zero_add, sext12_zero, BitVec.add_zero]; rfl)
  obtain ⟨q74, rq7274, hq74, hw_ww, hfr_ww, hrq7274⟩ := step_li_sd_ex (regs := regs1) (hf 72 (by decide) q72 hq72) (hf 73 (by decide)) hq72 (by decide) (by decide)
    hwtu_desc_buf (idx := 1) (by decide) rfl (by decide) (by decide) (by rw [hrq71 .x10, hx10_71]; rw [caPtr_zero_add]; rfl)
  obtain ⟨q77, rq7477, hq77, hw_wW, hfr_wW, hrq7477⟩ := step_lui_add_sd_ex (regs := regs1) (hf 74 (by decide) q74 hq74) (hf 75 (by decide)) (hf 76 (by decide)) hq74
    (by decide) (by decide) (by decide) (by decide) (by decide) hwtu_desc_buf (idx := 2) (by decide) rfl (by decide) (by decide)
    ((hrq7274 .x24 (by decide)).trans ((hrq71 .x24).trans ((hrq70 .x24 (by decide)).trans ((hcs70_keep .x24 (by simp)).trans hx24_70))))
    (by rw [hrq7274 .x10 (by decide), hrq71 .x10, hx10_71]; rw [caPtr_zero_add]; rfl)
  obtain ⟨q80, rq7780, hq80, hw_wT, hfr_wT, hrq7780⟩ := step_lui_add_sd_ex (regs := regs1) (hf 77 (by decide) q77 hq77) (hf 78 (by decide)) (hf 79 (by decide)) hq77
    (by decide) (by decide) (by decide) (by decide) (by decide) hwtu_desc_buf (idx := 3) (by decide) rfl (by decide) (by decide)
    ((hrq7477 .x24 (by decide) (by decide)).trans ((hrq7274 .x24 (by decide)).trans ((hrq71 .x24).trans ((hrq70 .x24 (by decide)).trans ((hcs70_keep .x24 (by simp)).trans hx24_70)))))
    (by rw [hrq7477 .x10 (by decide) (by decide), hrq7274 .x10 (by decide), hrq71 .x10, hx10_71]; rw [caPtr_zero_add]; rfl)
  obtain ⟨q83, rq8083, hq83, hw_wU, hfr_wU, hrq8083⟩ := step_lui_add_sd_ex (regs := regs1) (hf 80 (by decide) q80 hq80) (hf 81 (by decide)) (hf 82 (by decide)) hq80
    (by decide) (by decide) (by decide) (by decide) (by decide) hwtu_desc_buf (idx := 4) (by decide) rfl (by decide) (by decide)
    ((hrq7780 .x24 (by decide) (by decide)).trans ((hrq7477 .x24 (by decide) (by decide)).trans ((hrq7274 .x24 (by decide)).trans ((hrq71 .x24).trans ((hrq70 .x24 (by decide)).trans ((hcs70_keep .x24 (by simp)).trans hx24_70))))))
    (by rw [hrq7780 .x10 (by decide) (by decide), hrq7477 .x10 (by decide) (by decide), hrq7274 .x10 (by decide), hrq71 .x10, hx10_71]; rw [caPtr_zero_add]; rfl)
  obtain ⟨q86, rq8386, hq86, hw_wS, hfr_wS, hrq8386⟩ := step_lui_add_sd_ex (regs := regs1) (hf 83 (by decide) q83 hq83) (hf 84 (by decide)) (hf 85 (by decide)) hq83
    (by decide) (by decide) (by decide) (by decide) (by decide) hwtu_desc_buf (idx := 5) (by decide) rfl (by decide) (by decide)
    ((hrq8083 .x24 (by decide) (by decide)).trans ((hrq7780 .x24 (by decide) (by decide)).trans ((hrq7477 .x24 (by decide) (by decide)).trans ((hrq7274 .x24 (by decide)).trans ((hrq71 .x24).trans ((hrq70 .x24 (by decide)).trans ((hcs70_keep .x24 (by simp)).trans hx24_70)))))))
    (by rw [hrq8083 .x10 (by decide) (by decide), hrq7780 .x10 (by decide) (by decide), hrq7477 .x10 (by decide) (by decide), hrq7274 .x10 (by decide), hrq71 .x10, hx10_71]; rw [caPtr_zero_add]; rfl)
  have hjl86 : pcAt (base + 86) + signExtend21 (relJalOff 3119 749) = pcAt (w14EntryBase cfg1 + w14OffLib + w14OffModeB + modeBOffWtu) := by
    have h1 : base + 86 = w14EntryBase cfg1 + 3119 := by unfold base w14OffDualSvp; omega
    have h2 : w14EntryBase cfg1 + w14OffLib + w14OffModeB + modeBOffWtu = w14EntryBase cfg1 + 749 := by unfold w14OffLib w14OffModeB modeBOffWtu; omega
    rw [h1, h2]; exact svp_pcAt_jl (w14EntryBase cfg1) rfl (by decide) (by decide)
  obtain ⟨q87, rq86, hq87, hmq87, hx1_87, hrq86⟩ := step_jal_ex (regions := regs1) (hf 86 (by decide) q86 hq86) hq86 hjl86 (by decide)
  have hmq87_70 : MemOnlyIn s70 q87 (caPtr heap1 CA_DESC_WTU_OFF) (caPtr heap1 (CA_DESC_WTU_OFF + 48)) := fun addr ha hdisj => by
    have hne : ∀ i < 6, addr ≠ caPtr heap1 CA_DESC_WTU_OFF + 8 * i := fun i hi => by unfold caPtr CA_DESC_WTU_OFF at hdisj ⊢; omega
    rw [show rdW q87 addr = rdW q86 addr by unfold rdW MachineState.getMem; rw [hmq87],
        hfr_wS addr ha (hne 5 (by decide)), hfr_wU addr ha (hne 4 (by decide)),
        hfr_wT addr ha (hne 3 (by decide)), hfr_wW addr ha (hne 2 (by decide)),
        hfr_ww addr ha (hne 1 (by decide)), hfr_wk addr ha (hne 0 (by decide))]
    unfold rdW MachineState.getMem; rw [hmq71]
  have hwm_ok : (w14WtuMem heap1).Ok regs1 (w6Image cfg1) (w14WtuCfg k') := by
    rw [hregs_eq, hheap_eq]; exact w14WtuMem_ok hscr_le (by rw [← hheap_eq]; exact hsp_lt) hkQ
  have hwm_desc : (w14WtuMem heap1).DescMatches (w14WtuCfg k') q87 := by
    unfold WtuMem.DescMatches w14WtuMem w14WtuCfg; dsimp only
    have hl : ∀ i < 6, caPtr heap1 CA_DESC_WTU_OFF + 8 * i < 2 ^ 64 := fun i hi =>
      w14A_s2_lt64 hsp_lt (by unfold CA_DESC_WTU_OFF COMP_ARENA_BYTES; omega)
    have hq87_eq : ∀ a, rdW q87 a = rdW q86 a := fun _ => by unfold rdW MachineState.getMem; rw [hmq87]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hq87_eq, hfr_wS _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide)), hfr_wU _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide)),
          hfr_wT _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide)), hfr_wW _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide)),
          hfr_ww _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide))]
      simpa only [Nat.mul_zero, Nat.add_zero, hrq70 .x9 (by decide), hcs70_keep .x9 (by simp), hx9_70] using hw_wk
    · rw [hq87_eq, hfr_wS _ (hl 1 (by decide)) (ptr_off8_ne (by decide)), hfr_wU _ (hl 1 (by decide)) (ptr_off8_ne (by decide)),
          hfr_wT _ (hl 1 (by decide)) (ptr_off8_ne (by decide)), hfr_wW _ (hl 1 (by decide)) (ptr_off8_ne (by decide))]; exact hw_ww
    · rw [hq87_eq, hfr_wS _ (hl 2 (by decide)) (ptr_off8_ne (by decide)), hfr_wU _ (hl 2 (by decide)) (ptr_off8_ne (by decide)),
          hfr_wT _ (hl 2 (by decide)) (ptr_off8_ne (by decide)), hw_wW]; exact caPtr_add_eq (by unfold CA_W_FP_OFF; decide)
    · rw [hq87_eq, hfr_wS _ (hl 3 (by decide)) (ptr_off8_ne (by decide)), hfr_wU _ (hl 3 (by decide)) (ptr_off8_ne (by decide)),
          hw_wT]; exact caPtr_add_eq (by unfold CA_T_HAT_OFF; decide)
    · rw [hq87_eq, hfr_wS _ (hl 4 (by decide)) (ptr_off8_ne (by decide)), hw_wU]; exact caPtr_add_eq (by unfold CA_U_H16_OFF; decide)
    · rw [hq87_eq, hw_wS]; exact caPtr_add_eq (by unfold CA_COMP_SCR_OFF; decide)
  have hW_val_87 : ∀ r col, r < col → col < k' →
      getS q87 ((w14WtuMem heap1).wEntry (w14WtuCfg k') r col) W14_L_INV =
        bareissRoundS W14_P_WORDS ((st0.ν.getRow ⟨pos + (q - 1 - r), by omega⟩).get ⟨pos + (q - 1 - col), by omega⟩)
          (st0.d.get ⟨pos + (q - 1 - col) + 1, by omega⟩) := fun r col hrc hcol => by
    have heq1 : getS q87 ((w14WtuMem heap1).wEntry (w14WtuCfg k') r col) W14_L_INV =
        getS s70 (caPtr heap1 CA_W_FP_OFF + 8 * ((r * k' + col) * W14_L_INV)) W14_L_INV :=
      getS_congr_ptr fun l hl => hmq87_70.rdW_eq (by
        have h1 : r * k' ≤ 63 * 64 := Nat.mul_le_mul (by omega) hq64'
        exact w14A_s2_lt64' hsp_lt (by dsimp only [w14WtuCfg, WtuCfg.L_inv]; unfold W14_W_INV; unfold W14_L_INV at hl; unfold CA_W_FP_OFF COMP_ARENA_BYTES; omega))
        (Or.inr (by simp only [WtuMem.wEntry, w14WtuMem, caPtr, CA_DESC_WTU_OFF, CA_W_FP_OFF]; omega))
    rw [heq1, hW_eq r (by omega) col hcol hrc]
    have hmu_eq : getS p70 (caPtr heap1 CA_MU_FP_OFF + 8 * (((s_trim + (k' - 1 - col)) * q + (s_trim + (k' - 1 - r))) * W14_L_INV)) W14_L_INV =
        getS s59 ((w14CellBareissCfg heap1 pos q).muOutPtr (q - 1 - col) (q - 1 - r)) W14_L_INV := by
      have hi1 : s_trim + (k' - 1 - col) = q - 1 - col := by omega
      have hi2 : s_trim + (k' - 1 - r) = q - 1 - r := by omega
      rw [hi1, hi2]
      exact getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmp70]; rfl
    rw [hmu_eq]
    exact (hMU59 (q - 1 - r) (q - 1 - col) (by omega) (by omega)).2
  have hW_bnd_87 : ∀ r col, r < col → col < k' →
      -(2 ^ (64 * W14_W_INV - 1) : Int) ≤ getS q87 ((w14WtuMem heap1).wEntry (w14WtuCfg k') r col) W14_L_INV ∧
      getS q87 ((w14WtuMem heap1).wEntry (w14WtuCfg k') r col) W14_L_INV ≤ (2 ^ (64 * W14_W_INV - 1) : Int) := fun r col hrc hcol => by
    rw [hW_val_87 r col hrc hcol]
    have hsr := hMsize ⟨r, by omega⟩ ⟨col, hcol⟩ hrc
    dsimp only [M_rev, Matrix.of_apply] at hsr
    rw [if_neg (by omega), if_pos hrc] at hsr
    have hd_pos : 0 < st0.d.get ⟨pos + (q - 1 - col) + 1, by omega⟩ := by
      exact_mod_cast (hbdry.determinant ⟨pos + (q - 1 - col) + 1, by omega⟩).1
    have hsrN : 2 * ((st0.ν.getRow ⟨pos + (q - 1 - r), by omega⟩).get ⟨pos + (q - 1 - col), by omega⟩).natAbs ≤
        st0.d.get ⟨pos + (q - 1 - col) + 1, by omega⟩ := by
      have hposR : (0 : ℝ) < (st0.d.get ⟨pos + (q - 1 - col) + 1, by omega⟩ : ℝ) := by exact_mod_cast hd_pos
      rw [abs_div, abs_of_pos hposR, div_le_iff₀ hposR] at hsr
      have h1 : (2 : ℝ) * ((((st0.ν.getRow ⟨pos + (q - 1 - r), by omega⟩).get ⟨pos + (q - 1 - col), by omega⟩).natAbs : ℕ) : ℝ) ≤
          (st0.d.get ⟨pos + (q - 1 - col) + 1, by omega⟩ : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs]; linarith
      exact_mod_cast h1
    have hb := bareissRoundS_bounds_of_size_reduced (P_words := W14_P_WORDS) (by decide) hd_pos hsrN
    simpa only [W14_P_WORDS, W14_W_INV] using hb
  have hW_err_87 : ∀ i j : Fin k', i < j →
      |M_rev i j - (getS q87 ((w14WtuMem heap1).wEntry (w14WtuCfg k') i.val j.val) W14_L_INV : ℝ) / ((2 : ℝ) ^ (64 * W14_W_INV))| ≤
        1 / (2 * (2 : ℝ) ^ (320 : Nat)) := fun i j hij => by
    rw [hW_val_87 i.val j.val hij j.isLt]
    dsimp only [M_rev, Matrix.of_apply]
    rw [if_neg (show ¬ (i.val = j.val) by have := Fin.lt_def.mp hij; omega), if_pos (Fin.lt_def.mp hij)]
    have hd_posN : 0 < st0.d.get ⟨pos + (q - 1 - j.val) + 1, by omega⟩ := by
      exact_mod_cast (hbdry.determinant ⟨pos + (q - 1 - j.val) + 1, by omega⟩).1
    have herr := bareissRoundS_err_le W14_P_WORDS ((st0.ν.getRow ⟨pos + (q - 1 - i.val), by omega⟩).get ⟨pos + (q - 1 - j.val), by omega⟩) hd_posN
    rw [abs_sub_comm]; simpa only [W14_P_WORDS, W14_W_INV] using herr
  obtain ⟨s87, rWtu, hp87, hcs87, hm87_wtu, hTtri, hTdiag, hTsize, hUdet, hback, hG_strict, hG_det, hconv⟩ :=
    dualWtuSolve_matrix_spec hslLib.modeB.slWtu (w14WtuCfg_valid (by omega) hkQ) hwm_ok hwm_desc
      (by simp only [w14EntryBase, LBL_w6_entry, w14OffLib, w14OffModeB, modeBOffWtu, dualWtuSolveCode_length, Compressor.Dual.ModeBBases.fromBundle]; omega)
      (by unfold base w14EntryBase LBL_w6_entry w14OffDualSvp; omega)
      hq87 hx1_87
      (by rw [hrq86 .x10 (by decide), hrq8386 .x10 (by decide) (by decide), hrq8083 .x10 (by decide) (by decide),
              hrq7780 .x10 (by decide) (by decide), hrq7477 .x10 (by decide) (by decide), hrq7274 .x10 (by decide),
              hrq71 .x10, hx10_71]; unfold w14WtuMem caPtr CA_DESC_WTU_OFF; rfl)
      hW_bnd_87 A_suf M_rev r_rev (fun i => (hr_pos i).ne') hMtri hMdiag hMsize hB_rev (by positivity) hW_err_87
  have hm87_ca : MemOnlyIn s59 s87 (caPtr heap1 0) (caPtr heap1 COMP_ARENA_BYTES) :=
    (hm70_ca.trans (hmq87_70.mono (by unfold caPtr CA_DESC_WTU_OFF; omega) (by unfold caPtr CA_DESC_WTU_OFF COMP_ARENA_BYTES; omega))).trans
      (fun addr ha hdisj => hm87_wtu.rdW_eq ha (fun hm => by
        rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · dsimp only [w14WtuMem, w14WtuCfg] at h1 h2; have : k' * k' ≤ 64 * 64 := Nat.mul_le_mul hq64' hq64'
          simp only [caPtr, CA_T_HAT_OFF, W14_L_INV, COMP_ARENA_BYTES, Compressor.Dual.WtuCfg.L_inv, W14_W_INV] at h1 h2 hdisj; omega
        · dsimp only [w14WtuMem] at h1 h2; have := w14A_halfWordsFor_colUpper_le hkQ
          simp only [w14WtuCfg, caPtr, CA_U_H16_OFF, COMP_ARENA_BYTES] at h1 h2 hdisj; omega
        · dsimp only [w14WtuMem, w14WtuCfg] at h1 h2
          simp only [caPtr, CA_COMP_SCR_OFF, COMP_ARENA_BYTES, WtuCfg.scratchWords, Compressor.Dual.WtuCfg.L_inv, W14_W_INV] at h1 h2 hdisj; omega))
  have hkeep87 : ∀ r, r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x24 ∨ r = .x26 ∨ r = .x27 → s87.getReg r = p70.getReg r := fun r hr => by
    have hcs : IsCalleeSaved r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [IsCalleeSaved]
    have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hcs87 r hcs).trans ((hrq86 r hne.1).trans ((hrq8386 r hne.2.2.1 hne.2.1).trans ((hrq8083 r hne.2.2.1 hne.2.1).trans
      ((hrq7780 r hne.2.2.1 hne.2.1).trans ((hrq7477 r hne.2.2.1 hne.2.1).trans ((hrq7274 r hne.2.1).trans
        ((hrq71 r).trans ((hrq70 r hne.2.2.2).trans (hcs70_keep r hr)))))))))
  have hD87 : ∀ i (hiq : i < q), getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr i) W14_L_D =
      bareissRoundU W14_P_WORDS (st0.d.get ⟨pos + i + 1, by omega⟩) (st0.d.get ⟨pos + i, by omega⟩) := fun i hi => by
    have heq : getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr i) W14_L_D = getU s59 ((w14CellBareissCfg heap1 pos q).dOutPtr i) W14_L_D :=
      getU_congr fun l hl => by
        have hlt : (w14CellBareissCfg heap1 pos q).dOutPtr i + 8 * l < 2 ^ 64 :=
          w14A_s2_lt64' hsp_lt (by dsimp only [w14CellBareissCfg]; unfold W14_L_D at hl ⊢; unfold CA_D_FP_OFF COMP_ARENA_BYTES; omega)
        rw [hm87_wtu.rdW_eq hlt (fun hm => by
              rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                (dsimp only [w14CellBareissCfg, CellBareissCfg.dOutPtr, w14WtuMem] at h1 h2;
                 unfold W14_L_D at hl;
                 simp only [caPtr, CA_D_FP_OFF, CA_T_HAT_OFF, CA_U_H16_OFF, CA_COMP_SCR_OFF, W14_L_D] at h1 h2; omega)),
            hmq87_70.rdW_eq hlt (Or.inr (by dsimp only [w14CellBareissCfg, CellBareissCfg.dOutPtr]; unfold caPtr CA_D_FP_OFF CA_DESC_WTU_OFF; omega)),
            hm70_rw.rdW_eq hlt (Or.inl (by dsimp only [w14CellBareissCfg, CellBareissCfg.dOutPtr]; unfold W14_L_D at hl ⊢; unfold caPtr CA_D_FP_OFF CA_W_FP_OFF; omega))]
        unfold rdW MachineState.getMem; rw [hmp70]
    exact heq.trans (hD59 i hi)
  have r_pre1 : GuardedRuns regs1 (w6Image cfg1) s59 p70 11 11 :=
    (((((((r59.thenDo r60).thenDo r61).thenDo r6264).thenDo r6466).thenDo r66).thenDo r67).thenDo r68).thenDo r69
  have r_pre2 : GuardedRuns regs1 (w6Image cfg1) s70 q87 17 17 :=
    ((((((rq70.thenDo rq71).thenDo rq7274).thenDo rq7477).thenDo rq7780).thenDo rq8083).thenDo rq8386).thenDo rq86
  have r2a : GuardedRunsLe regs1 (w6Image cfg1) s59 s87 (11 + reverseWCyc k' W14_L_INV + 17 + wtuTotalCyc (w14WtuCfg k')) (11 + reverseWCyc k' W14_L_INV + 17 + wtuTotalCyc (w14WtuCfg k')) :=
    (((GuardedRunsLe.of_exact r_pre1).thenDo rRW).thenDo (GuardedRunsLe.of_exact r_pre2)).thenDo rWtu
  exact ⟨s87, r2a.mono (by omega) (by omega), hp87,
    (hkeep87 .x8 (by simp)).trans hx8_70, (hkeep87 .x9 (by simp)).trans hx9_70,
    (hkeep87 .x18 (by simp)).trans hx18_70, (hkeep87 .x24 (by simp)).trans hx24_70,
    (hkeep87 .x26 (by simp)).trans hx26_70, (hkeep87 .x27 (by simp)).trans hx27_70,
    hm87_ca, hD87, hr_pos, hTtri, hTdiag, hTsize, hUdet, hback, hG_strict, hG_det,
    fun a b hab => (hconv a b hab).trans_eq (by have h : (2 : ℝ) ^ (64 * (w14WtuCfg k').w_inv) = (2 : ℝ) ^ (320 : Nat) := (by unfold w14WtuCfg W14_W_INV; norm_num); rw [h]; rfl)⟩

/-- Stage 2b (`87..132` → `133`): `dualFindExtremum` + `dualScalePrep`. -/
private theorem w14_dual_svp_stage2b_at {maxDim S a b p k n pos q s_trim : Nat} {cfg1 : W6Config}
    {st0 : Core.State n n} {s87 : State}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hq64 : q ≤ 64) (hposq : pos + q ≤ n)
    (hs_lt : s_trim < q) (hk2 : 2 ≤ q - s_trim)
    (hslSvp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualSvp) (w14DualSvpModeBCode (w14EntryBase cfg1)))
    (hslLib : W14LibSlices (w6Image cfg1) (w14EntryBase cfg1 + w14OffLib))
    (hbdry : TargetBounds.Boundary st0)
    (hfloor : ∀ t < q, ((2 : ℝ) ^ (245 : Nat))⁻¹ ≤ caBSq st0 pos t)
    (hp87 : s87.pc = pcAt (w14EntryBase cfg1 + w14OffDualSvp + 87))
    (hx8 : s87.getReg .x8 = BitVec.ofNat 64 s_trim)
    (hx9 : s87.getReg .x9 = BitVec.ofNat 64 (q - s_trim))
    (hx18 : s87.getReg .x18 = BitVec.ofNat 64 q)
    (hx24 : s87.getReg .x24 = BitVec.ofNat 64 (caPtr (w6Heap cfg1 p k a b) 0))
    (hx26 : s87.getReg .x26 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx27 : s87.getReg .x27 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hD87 : ∀ i (hiq : i < q), getU s87 ((w14CellBareissCfg (w6Heap cfg1 p k a b) pos q).dOutPtr i) W14_L_D =
      bareissRoundU W14_P_WORDS (st0.d.get ⟨pos + i + 1, by omega⟩) (st0.d.get ⟨pos + i, by omega⟩)) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    let base := w14EntryBase cfg1 + w14OffDualSvp
    let k' := q - s_trim
    ∃ s133 : State, ∃ d_min_idx : Nat,
      GuardedRunsLe regs1 (w6Image cfg1) s87 s133
        (46 + findExtremumCyc k' W14_L_D + scaleTotalCyc (w14ScaleCfg k'))
        (47 + findExtremumCyc k' W14_L_D + scaleTotalCyc (w14ScaleCfg k')) ∧
      s133.pc = pcAt (base + 133) ∧
      s133.getReg .x8 = BitVec.ofNat 64 s_trim ∧
      s133.getReg .x9 = BitVec.ofNat 64 k' ∧
      s133.getReg .x18 = BitVec.ofNat 64 q ∧
      s133.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) ∧
      s133.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      s133.getReg .x27 = BitVec.ofNat 64 heap1 ∧
      MemOnlyIn s87 s133 (caPtr heap1 0) (caPtr heap1 COMP_ARENA_BYTES) ∧
      d_min_idx < k' ∧
      (∀ t < q,
        0 < getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr t) W14_L_D ∧
        (1 - (2 : ℝ) ^ (-76 : Int)) * caBSq st0 pos t ≤
          (getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr t) W14_L_D : ℝ) / (2 : ℝ) ^ (320 : Nat) ∧
        (getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr t) W14_L_D : ℝ) / (2 : ℝ) ^ (320 : Nat) ≤
          (1 + (2 : ℝ) ^ (-76 : Int)) * caBSq st0 pos t) ∧
      (∀ i : Fin k',
        getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr (s_trim + d_min_idx)) W14_L_D ≤
          getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr (q - 1 - i.val)) W14_L_D) ∧
      (∀ i : Fin k',
        let d_real_i := (getS s133 ((w14ScaleMem heap1 s_trim d_min_idx).outEntry (w14ScaleCfg k') i.val) 3 : ℝ) / (2 : ℝ) ^ (128 : Nat)
        let d_id_i := ((W14_H_MAG : Nat) : ℝ) * Real.sqrt ((getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr (s_trim + d_min_idx)) W14_L_D : ℝ) /
            (getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr (q - 1 - i.val)) W14_L_D : ℝ))
        d_real_i ≤ d_id_i ∧
        |d_real_i / d_id_i - 1| ≤ Real.sqrt ((getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr (q - 1 - i.val)) W14_L_D : ℝ) /
            (getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr (s_trim + d_min_idx)) W14_L_D : ℝ)) / (2 : ℝ) ^ (128 : Nat)) ∧
      (∀ i j, i < k' → j < k' → i < j →
        getS s133 (caPtr heap1 CA_T_HAT_OFF + 8 * ((i * k' + j) * W14_L_INV)) W14_L_INV =
          getS s87 ((w14WtuMem heap1).tEntry (w14WtuCfg k') i j) W14_L_INV) ∧
      (∀ idx < halfWordsFor (colUpperCount k'),
        rdW s133 (caPtr heap1 CA_U_H16_OFF + 8 * idx) = rdW s87 (caPtr heap1 CA_U_H16_OFF + 8 * idx)) := by
  intro heap1 regs1 base k'
  change s87.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) at hx24
  change s87.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) at hx26
  change s87.getReg .x27 = BitVec.ofNat 64 heap1 at hx27
  have hregs_eq : regs1 = dimensionRegions p k (w6Image cfg1) S a b := w6ExtRegs_zero cfg1 hw.hoff0 p k S a b
  have hheap_eq : heap1 = riscvDimensionOutputBase p k + outputBytes p k a b := by
    unfold heap1 w6Heap; rw [hw.hoff0, Nat.add_zero]
  have hscr_le := hw.w14_scratch_le hkp hp
  have hsp_lt := hw.w14_space_lt hkp hp
  have hbeta180 : cfg1.beta ≤ 180 := hw.hs1.cfg_valid.2.2.2.2.2.2.1
  have hkQ : k' ≤ W14_MAX_Q := by unfold W14_MAX_Q; omega
  have hq64' : k' ≤ 64 := by omega
  have hf : ∀ idx (hi : idx < 216) (st : State), st.pc = pcAt (base + idx) →
      fetch (w6Image cfg1) st = some ((w14DualSvpModeBCode 0)[idx]'(by rw [w14DualSvpModeBCode_length]; omega)) :=
    w14A_s2_fetch hslSvp
  have hbuf_ca : ∀ off words (hal : off % 8 = 0) (hle : off + 8 * words ≤ COMP_ARENA_BYTES) (w : Bool),
      BufOk regs1 (w6Image cfg1) (caPtr heap1 off) words w :=
    w14A_s2_buf_ca hw hkp hp
  -- `87..97`: `dualFindExtremum`
  obtain ⟨e88, re87, he88, hme88, hx5_88, hre87⟩ := step_li12_ex (regions := regs1) (hf 87 (by decide) s87 hp87) hp87 (by decide)
  obtain ⟨e89, re88, he89, hme89, hx5_89, hre88⟩ := step_mul_ex (regions := regs1) (hf 88 (by decide) e88 he88) he88 (by decide)
  obtain ⟨e91, re8991, he91, hme91, hx10_91, hre8991⟩ := step_lui_add_ex (regs := regs1) (hf 89 (by decide) e89 he89) (hf 90 (by decide)) he89 (by decide) (by decide) (by decide)
    ((hre88 .x24 (by decide)).trans ((hre87 .x24 (by decide)).trans hx24)) (by decide)
  obtain ⟨e92, re91, he92, hme92, hx19_92, hre91⟩ := step_add_ex (regions := regs1) (hf 91 (by decide) e91 he91) he91 (by decide)
  have hx19_val : e92.getReg .x19 = BitVec.ofNat 64 (caPtr heap1 CA_D_FP_OFF + 8 * (s_trim * W14_L_D)) := by
    rw [hx19_92, hx10_91, hre8991 .x5 (by decide) (by decide), hx5_89, hre87 .x8 (by decide), hx8,
        hx5_88, show signExtend12 (192 : BitVec 12) = BitVec.ofNat 64 192 by decide, Compressor.Adapters.bv64_mul_nat, bv64_add]
    unfold caPtr CA_D_FP_OFF W14_L_D; refine congrArg (BitVec.ofNat 64) ?_; omega
  obtain ⟨e93, re92, he93, hme93, hx10_93, hre92⟩ := step_mv_ex (regions := regs1) (hf 92 (by decide) e92 he92) he92 (by decide)
  obtain ⟨e94, re93, he94, hme94, hx11_94, hre93⟩ := step_mv_ex (regions := regs1) (hf 93 (by decide) e93 he93) he93 (by decide)
  obtain ⟨e95, re94, he95, hme95, hx12_95, hre94⟩ := step_li12_ex (regions := regs1) (hf 94 (by decide) e94 he94) he94 (by decide)
  obtain ⟨e96, re95, he96, hme96, hx13_96, hre95⟩ := step_li12_ex (regions := regs1) (hf 95 (by decide) e95 he95) he95 (by decide)
  have hjl96 : pcAt (base + 96) + signExtend21 (relJalOff 3129 1027) = pcAt (w14EntryBase cfg1 + w14OffLib + w14OffModeB + modeBOffExt) := by
    have h1 : base + 96 = w14EntryBase cfg1 + 3129 := by unfold base w14OffDualSvp; omega
    have h2 : w14EntryBase cfg1 + w14OffLib + w14OffModeB + modeBOffExt = w14EntryBase cfg1 + 1027 := by unfold w14OffLib w14OffModeB modeBOffExt; omega
    rw [h1, h2]; exact svp_pcAt_jl (w14EntryBase cfg1) rfl (by decide) (by decide)
  obtain ⟨e97, re96, he97, hme97, hx1_97, hre96⟩ := step_jal_ex (regions := regs1) (hf 96 (by decide) e96 he96) he96 hjl96 (by decide)
  have hme97_87 : e97.mem = s87.mem := hme97.trans (hme96.trans (hme95.trans (hme94.trans (hme93.trans (hme92.trans (hme91.trans (hme89.trans hme88)))))))
  have hDsuf_buf : BufOk regs1 (w6Image cfg1) (caPtr heap1 CA_D_FP_OFF + 8 * (s_trim * W14_L_D)) (k' * W14_L_D) false := by
    have hfull := hbuf_ca CA_D_FP_OFF (180 * W14_L_D) (by decide) (by decide) false
    exact hfull.sub (by unfold W14_L_D; omega)
  obtain ⟨s97, d_min_idx, rExt, hp97, hm97_e, hcs97, hdmin_lt, hx10_97, hx11_97, _, hdmin_min⟩ :=
    dualFindExtremum_spec hslLib.modeB.slExt hDsuf_buf (by omega) (by omega) (by decide) (by decide) (Or.inr rfl)
      (by unfold base w14EntryBase LBL_w6_entry w14OffDualSvp; omega) he97 hx1_97
      (by rw [hre96 .x10 (by decide), hre95 .x10 (by decide), hre94 .x10 (by decide), hre93 .x10 (by decide), hx10_93, hx19_val])
      (by rw [hre96 .x11 (by decide), hre95 .x11 (by decide), hre94 .x11 (by decide), hx11_94, hre92 .x9 (by decide), hre91 .x9 (by decide), hre8991 .x9 (by decide) (by decide), hre88 .x9 (by decide), hre87 .x9 (by decide), hx9])
      (by rw [hre96 .x12 (by decide), hre95 .x12 (by decide), hx12_95]; decide)
      (by rw [hre96 .x13 (by decide), hx13_96]; decide)
  obtain ⟨s98, r97, hp98, hm98, hx20_98, hr97⟩ := step_mv_ex (regions := regs1) (hf 97 (by decide) s97 hp97) hp97 (by decide)
  have hm98_87 : s98.mem = s87.mem := hm98.trans (hm97_e.trans hme97_87)
  have hkeep98 : ∀ r, r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x24 ∨ r = .x26 ∨ r = .x27 → s98.getReg r = s87.getReg r := fun r hr => by
    have hcs : IsCalleeSaved r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [IsCalleeSaved]
    have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x19 ∧ r ≠ .x20 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr97 r hne.2.2.2.2.2.2.2.2).trans ((hcs97 r hcs).trans ((hre96 r hne.1).trans ((hre95 r hne.2.2.2.2.2.2.1).trans
      ((hre94 r hne.2.2.2.2.2.1).trans ((hre93 r hne.2.2.2.2.1).trans ((hre92 r hne.2.2.2.1).trans
        ((hre91 r hne.2.2.2.2.2.2.2.1).trans ((hre8991 r hne.2.2.1 hne.2.2.2.1).trans ((hre88 r hne.2.1).trans (hre87 r hne.2.1))))))))))
  have hx19_98 : s98.getReg .x19 = BitVec.ofNat 64 (caPtr heap1 CA_D_FP_OFF + 8 * (s_trim * W14_L_D)) := by
    rw [hr97 .x19 (by decide), hcs97 .x19 (by simp [IsCalleeSaved]), hre96 .x19 (by decide), hre95 .x19 (by decide),
        hre94 .x19 (by decide), hre93 .x19 (by decide), hre92 .x19 (by decide), hx19_val]
  have hx20_98' : s98.getReg .x20 = BitVec.ofNat 64 (caPtr heap1 CA_D_FP_OFF + 8 * ((s_trim + d_min_idx) * W14_L_D)) := by
    rw [hx20_98, hx11_97]; exact congrArg (BitVec.ofNat 64) (by ring)
  -- `98..132`: `H_val` + `w14ScaleMem` descriptor + `dualScalePrep_spec` (`132 → 133`)
  have hH_buf := hbuf_ca CA_H_VAL_OFF 1 (by decide) (by decide) true
  have hsc_desc_buf := hbuf_ca CA_DESC_SCALE_OFF 11 (by decide) (by decide) true
  obtain ⟨u99, ru98, hu99, hmu99, hx5_99, hru98⟩ := step_addi_nat_ex (regions := regs1) (hf 98 (by decide) s98 hp98) hp98 (by decide) ((hkeep98 .x24 (by simp)).trans hx24) (by decide)
  obtain ⟨u100, ru99, hu100, hmu100, hx7_100, hru99⟩ := step_li12_ex (regions := regs1) (hf 99 (by decide) u99 hu99) hu99 (by decide)
  obtain ⟨u101, ru100, hu101, hmu101, hx7_101, hru100⟩ := step_slli_ex (regions := regs1) (hf 100 (by decide) u100 hu100) hu100 (by decide)
  obtain ⟨u102, ru101, hu102, hmu102, hx7_102, hru101⟩ := step_ori_ex (regions := regs1) (hf 101 (by decide) u101 hu101) hu101 (by decide)
  obtain ⟨u103, ru102, hu103, hmu103, hx7_103, hru102⟩ := step_slli_ex (regions := regs1) (hf 102 (by decide) u102 hu102) hu102 (by decide)
  obtain ⟨u104, ru103, hu104, hmu104, hx7_104, hru103⟩ := step_ori_ex (regions := regs1) (hf 103 (by decide) u103 hu103) hu103 (by decide)
  obtain ⟨u105, ru104, hu105, hmu105, hx7_105, hru104⟩ := step_slli_ex (regions := regs1) (hf 104 (by decide) u104 hu104) hu104 (by decide)
  obtain ⟨u106, ru105, hu106, hmu106, hx7_106, hru105⟩ := step_ori_ex (regions := regs1) (hf 105 (by decide) u105 hu105) hu105 (by decide)
  obtain ⟨u107, ru106, hu107, hmu107, hx7_107, hru106⟩ := step_slli_ex (regions := regs1) (hf 106 (by decide) u106 hu106) hu106 (by decide)
  obtain ⟨u108, ru107, hu108, hmu108, hx7_108, hru107⟩ := step_ori_ex (regions := regs1) (hf 107 (by decide) u107 hu107) hu107 (by decide)
  obtain ⟨u109, ru108, hu109, hmu109, hx7_109, hru108⟩ := step_slli_ex (regions := regs1) (hf 108 (by decide) u108 hu108) hu108 (by decide)
  obtain ⟨u110, ru109, hu110, hmu110, hx7_110, hru109⟩ := step_ori_ex (regions := regs1) (hf 109 (by decide) u109 hu109) hu109 (by decide)
  have hx7_H : u110.getReg .x7 = BitVec.ofNat 64 W14_H_MAG := by
    rw [hx7_110, hx7_109, hx7_108, hx7_107, hx7_106, hx7_105, hx7_104, hx7_103, hx7_102, hx7_101, hx7_100]
    exact svp_const_H_val
  have hx5_u110 : u110.getReg .x5 = BitVec.ofNat 64 (caPtr heap1 CA_H_VAL_OFF) := by
    rw [hru109 .x5 (by decide), hru108 .x5 (by decide), hru107 .x5 (by decide), hru106 .x5 (by decide),
        hru105 .x5 (by decide), hru104 .x5 (by decide), hru103 .x5 (by decide), hru102 .x5 (by decide),
        hru101 .x5 (by decide), hru100 .x5 (by decide), hru99 .x5 (by decide), hx5_99]
    rw [caPtr_zero_add]; rfl
  obtain ⟨u111, ru110, hu111, hw_H, hfr_H, hru110⟩ := step_sd_buf_ex (regions := regs1) (hf 110 (by decide) u110 hu110) hu110 hH_buf (i := 0) (by decide)
    (by rw [hx5_u110, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (off := 0) (by decide))
  have hu111_keep : ∀ r, r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x24 ∨ r = .x26 ∨ r = .x27 →
      u111.getReg r = s98.getReg r := fun r hr => by
    have hne : r ≠ .x5 ∧ r ≠ .x7 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hru110 r).trans ((hru109 r hne.2).trans ((hru108 r hne.2).trans ((hru107 r hne.2).trans ((hru106 r hne.2).trans
      ((hru105 r hne.2).trans ((hru104 r hne.2).trans ((hru103 r hne.2).trans ((hru102 r hne.2).trans ((hru101 r hne.2).trans
        ((hru100 r hne.2).trans ((hru99 r hne.2).trans (hru98 r hne.1))))))))))))
  obtain ⟨u112, ru111, hu112, hmu112, hx10_112, hru111⟩ := step_addi_nat_ex (regions := regs1) (hf 111 (by decide) u111 hu111) hu111 (by decide) ((hu111_keep .x24 (by simp)).trans ((hkeep98 .x24 (by simp)).trans hx24)) (by decide)
  obtain ⟨u113, ru112, hu113, hw_sk, hfr_sk, hru112⟩ := step_sd_buf_ex (regions := regs1) (hf 112 (by decide) u112 hu112) hu112 hsc_desc_buf (i := 0) (by decide)
    (by rw [hx10_112, Nat.mul_zero, Nat.add_zero]; rw [caPtr_zero_add, sext12_zero, BitVec.add_zero]; rfl)
  obtain ⟨u115, ru113115, hu115, hw_sLD, hfr_sLD, hru113115⟩ := step_li_sd_ex (regs := regs1) (hf 113 (by decide) u113 hu113) (hf 114 (by decide)) hu113 (by decide) (by decide) hsc_desc_buf (idx := 1) (by decide) rfl (by decide) (by decide) (by rw [hru112 .x10, hx10_112]; rw [caPtr_zero_add]; rfl)
  obtain ⟨u117, ru115117, hu117, hw_sLZ, hfr_sLZ, hru115117⟩ := step_li_sd_ex (regs := regs1) (hf 115 (by decide) u115 hu115) (hf 116 (by decide)) hu115 (by decide) (by decide) hsc_desc_buf (idx := 2) (by decide) rfl (by decide) (by decide) (by rw [hru113115 .x10 (by decide), hru112 .x10, hx10_112]; rw [caPtr_zero_add]; rfl)
  obtain ⟨u119, ru117119, hu119, hw_sLr, hfr_sLr, hru117119⟩ := step_li_sd_ex (regs := regs1) (hf 117 (by decide) u117 hu117) (hf 118 (by decide)) hu117 (by decide) (by decide) hsc_desc_buf (idx := 3) (by decide) rfl (by decide) (by decide) (by rw [hru115117 .x10 (by decide), hru113115 .x10 (by decide), hru112 .x10, hx10_112]; rw [caPtr_zero_add]; rfl)
  obtain ⟨u121, ru119121, hu121, hw_sws, hfr_sws, hru119121⟩ := step_li_sd_ex (regs := regs1) (hf 119 (by decide) u119 hu119) (hf 120 (by decide)) hu119 (by decide) (by decide) hsc_desc_buf (idx := 4) (by decide) rfl (by decide) (by decide) (by rw [hru117119 .x10 (by decide), hru115117 .x10 (by decide), hru113115 .x10 (by decide), hru112 .x10, hx10_112]; rw [caPtr_zero_add]; rfl)
  obtain ⟨u123, ru121123, hu123, hw_smb, hfr_smb, hru121123⟩ := step_li_sd_ex (regs := regs1) (hf 121 (by decide) u121 hu121) (hf 122 (by decide)) hu121 (by decide) (by decide) hsc_desc_buf (idx := 5) (by decide) rfl (by decide) (by decide) (by rw [hru119121 .x10 (by decide), hru117119 .x10 (by decide), hru115117 .x10 (by decide), hru113115 .x10 (by decide), hru112 .x10, hx10_112]; rw [caPtr_zero_add]; rfl)
  have hu123_keep : ∀ r, r = .x5 ∨ r = .x8 ∨ r = .x9 ∨ r = .x10 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x24 ∨ r = .x26 ∨ r = .x27 →
      u123.getReg r = u112.getReg r := fun r hr => by
    have hne : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hru121123 r hne).trans ((hru119121 r hne).trans ((hru117119 r hne).trans ((hru115117 r hne).trans ((hru113115 r hne).trans (hru112 r)))))
  obtain ⟨u124, ru123, hu124, hw_sD, hfr_sD, hru123⟩ := step_sd_buf_ex (regions := regs1) (hf 123 (by decide) u123 hu123) hu123 hsc_desc_buf (i := 6) (by decide) (by rw [hu123_keep .x10 (by simp), hx10_112]; rw [caPtr_zero_add]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨u125, ru124, hu125, hw_sdr, hfr_sdr, hru124⟩ := step_sd_buf_ex (regions := regs1) (hf 124 (by decide) u124 hu124) hu124 hsc_desc_buf (i := 7) (by decide) (by rw [hru123 .x10, hu123_keep .x10 (by simp), hx10_112]; rw [caPtr_zero_add]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨u126, ru125, hu126, hw_sH, hfr_sH, hru125⟩ := step_sd_buf_ex (regions := regs1) (hf 125 (by decide) u125 hu125) hu125 hsc_desc_buf (i := 8) (by decide) (by rw [hru124 .x10, hru123 .x10, hu123_keep .x10 (by simp), hx10_112]; rw [caPtr_zero_add]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨u129, ru126129, hu129, hw_so, hfr_so, hru126129⟩ := step_lui_add_sd_ex (regs := regs1) (hf 126 (by decide) u126 hu126) (hf 127 (by decide)) (hf 128 (by decide)) hu126
    (by decide) (by decide) (by decide) (by decide) (by decide) hsc_desc_buf (idx := 9) (by decide) rfl (by decide) (by decide)
    ((hru125 .x24).trans ((hru124 .x24).trans ((hru123 .x24).trans ((hu123_keep .x24 (by simp)).trans ((hru111 .x24 (by decide)).trans ((hu111_keep .x24 (by simp)).trans ((hkeep98 .x24 (by simp)).trans hx24)))))))
    (by rw [hru125 .x10, hru124 .x10, hru123 .x10, hu123_keep .x10 (by simp), hx10_112]; rw [caPtr_zero_add]; rfl)
  obtain ⟨u132, ru129132, hu132, hw_ss, hfr_ss, hru129132⟩ := step_lui_add_sd_ex (regs := regs1) (hf 129 (by decide) u129 hu129) (hf 130 (by decide)) (hf 131 (by decide)) hu129
    (by decide) (by decide) (by decide) (by decide) (by decide) hsc_desc_buf (idx := 10) (by decide) rfl (by decide) (by decide)
    ((hru126129 .x24 (by decide) (by decide)).trans ((hru125 .x24).trans ((hru124 .x24).trans ((hru123 .x24).trans ((hu123_keep .x24 (by simp)).trans ((hru111 .x24 (by decide)).trans ((hu111_keep .x24 (by simp)).trans ((hkeep98 .x24 (by simp)).trans hx24))))))))
    (by rw [hru126129 .x10 (by decide) (by decide), hru125 .x10, hru124 .x10, hru123 .x10, hu123_keep .x10 (by simp), hx10_112]; rw [caPtr_zero_add]; rfl)
  have hjl132 : pcAt (base + 132) + signExtend21 (relJalOff 3165 1060) = pcAt (w14EntryBase cfg1 + w14OffLib + w14OffModeB + modeBOffScale) := by
    have h1 : base + 132 = w14EntryBase cfg1 + 3165 := by unfold base w14OffDualSvp; omega
    have h2 : w14EntryBase cfg1 + w14OffLib + w14OffModeB + modeBOffScale = w14EntryBase cfg1 + 1060 := by unfold w14OffLib w14OffModeB modeBOffScale; omega
    rw [h1, h2]; exact svp_pcAt_jl (w14EntryBase cfg1) rfl (by decide) (by decide)
  obtain ⟨u133, ru132, hu133, hmu133, hx1_133, hru132⟩ := step_jal_ex (regions := regs1) (hf 132 (by decide) u132 hu132) hu132 hjl132 (by decide)
  have hmu133_98 : ∀ addr, addr < 2 ^ 64 → addr ≠ caPtr heap1 CA_H_VAL_OFF →
      (addr < caPtr heap1 CA_DESC_SCALE_OFF ∨ caPtr heap1 (CA_DESC_SCALE_OFF + 88) ≤ addr) →
      rdW u133 addr = rdW s98 addr := fun addr ha hneH hdisj => by
    have hne : ∀ i < 11, addr ≠ caPtr heap1 CA_DESC_SCALE_OFF + 8 * i := fun i hi => by unfold caPtr CA_DESC_SCALE_OFF at hdisj ⊢; omega
    rw [show rdW u133 addr = rdW u132 addr by unfold rdW MachineState.getMem; rw [hmu133],
        hfr_ss addr ha (hne 10 (by decide)), hfr_so addr ha (hne 9 (by decide)),
        hfr_sH addr ha (hne 8 (by decide)), hfr_sdr addr ha (hne 7 (by decide)),
        hfr_sD addr ha (hne 6 (by decide)), hfr_smb addr ha (hne 5 (by decide)),
        hfr_sws addr ha (hne 4 (by decide)), hfr_sLr addr ha (hne 3 (by decide)),
        hfr_sLZ addr ha (hne 2 (by decide)), hfr_sLD addr ha (hne 1 (by decide)),
        hfr_sk addr ha (hne 0 (by decide)),
        show rdW u112 addr = rdW u111 addr by unfold rdW MachineState.getMem; rw [hmu112],
        hfr_H addr ha (by simpa only [Nat.mul_zero, Nat.add_zero] using hneH)]
    unfold rdW MachineState.getMem; rw [hmu110, hmu109, hmu108, hmu107, hmu106, hmu105, hmu104, hmu103, hmu102, hmu101, hmu100, hmu99]
  have hD_u133_eq87 : ∀ i (hiq : i < q), getU u133 ((w14CellBareissCfg heap1 pos q).dOutPtr i) W14_L_D =
      getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr i) W14_L_D := fun i hi =>
    getU_congr fun l hl => by
      have hlt : (w14CellBareissCfg heap1 pos q).dOutPtr i + 8 * l < 2 ^ 64 :=
        w14A_s2_lt64' hsp_lt (by dsimp only [w14CellBareissCfg]; unfold W14_L_D at hl ⊢; unfold CA_D_FP_OFF COMP_ARENA_BYTES; omega)
      rw [hmu133_98 _ hlt (by dsimp only [w14CellBareissCfg, CellBareissCfg.dOutPtr]; unfold caPtr CA_D_FP_OFF CA_H_VAL_OFF; omega)
            (Or.inr (by dsimp only [w14CellBareissCfg, CellBareissCfg.dOutPtr]; unfold caPtr CA_D_FP_OFF CA_DESC_SCALE_OFF; omega))]
      unfold rdW MachineState.getMem; rw [hm98_87]
  have hD_e97 : ∀ j, j < k' → getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr (s_trim + j)) W14_L_D =
      getU e97 (caPtr heap1 CA_D_FP_OFF + 8 * (s_trim * W14_L_D) + 8 * W14_L_D * j) W14_L_D := fun j hj =>
    (hD_u133_eq87 (s_trim + j) (by omega)).symm.trans (w14A_s2_dsuf_eq hsp_lt (by omega) hq64 hmu133_98 hm98_87 hme97_87)
  have hD_rel_all : ∀ t < q,
      0 < getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr t) W14_L_D ∧
      (1 - (2 : ℝ) ^ (-76 : Int)) * caBSq st0 pos t ≤
        (getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr t) W14_L_D : ℝ) / (2 : ℝ) ^ (320 : Nat) ∧
      (getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr t) W14_L_D : ℝ) / (2 : ℝ) ^ (320 : Nat) ≤
        (1 + (2 : ℝ) ^ (-76 : Int)) * caBSq st0 pos t := fun t ht => by
    rw [hD87 t ht]
    have hd0_pos : 0 < st0.d.get ⟨pos + t, by omega⟩ := by
      exact_mod_cast (hbdry.determinant ⟨pos + t, by omega⟩).1
    have herr := bareissRoundU_err_le W14_P_WORDS (st0.d.get ⟨pos + t + 1, by omega⟩) hd0_pos
    have hca : ((st0.d.get ⟨pos + t + 1, by omega⟩ : ℕ) : ℝ) / ((st0.d.get ⟨pos + t, by omega⟩ : ℕ) : ℝ) = caBSq st0 pos t := by
      unfold caBSq; rw [dif_pos (by omega)]
      simp only [LLLBounds.D, Int.cast_natCast]
    rw [hca] at herr
    have hfl := hfloor t ht
    have hhalf_le : 1 / (2 * (2 : ℝ) ^ (320 : Nat)) ≤ (2 : ℝ) ^ (-76 : Int) * caBSq st0 pos t := by
      have h1 : 1 / (2 * (2 : ℝ) ^ (320 : Nat)) = (2 : ℝ) ^ (-76 : Int) * ((2 : ℝ) ^ (245 : Nat))⁻¹ := by norm_num
      rw [h1]; exact mul_le_mul_of_nonneg_left hfl (by positivity)
    obtain ⟨hal, hah⟩ := abs_le.mp (by simpa only [W14_P_WORDS] using herr)
    have hS : (2 : ℝ) ^ (64 * 5) = (2 : ℝ) ^ (320 : Nat) := by rw [show 64 * 5 = 320 from rfl]
    rw [hS] at hal hah
    have hX : (bareissRoundU W14_P_WORDS (st0.d.get ⟨pos + t + 1, by omega⟩) (st0.d.get ⟨pos + t, by omega⟩) : ℝ) =
        (bareissRoundU 5 (st0.d.get ⟨pos + t + 1, by omega⟩) (st0.d.get ⟨pos + t, by omega⟩) : ℝ) := rfl
    have hlo : (1 - (2 : ℝ) ^ (-76 : Int)) * caBSq st0 pos t ≤
        (bareissRoundU W14_P_WORDS (st0.d.get ⟨pos + t + 1, by omega⟩) (st0.d.get ⟨pos + t, by omega⟩) : ℝ) / (2 : ℝ) ^ (320 : Nat) := by
      rw [hX]; linarith [hal, hhalf_le]
    have hhi : (bareissRoundU W14_P_WORDS (st0.d.get ⟨pos + t + 1, by omega⟩) (st0.d.get ⟨pos + t, by omega⟩) : ℝ) / (2 : ℝ) ^ (320 : Nat) ≤
        (1 + (2 : ℝ) ^ (-76 : Int)) * caBSq st0 pos t := by
      rw [hX]; linarith [hah, hhalf_le]
    have hposR : (0 : ℝ) < (bareissRoundU W14_P_WORDS (st0.d.get ⟨pos + t + 1, by omega⟩) (st0.d.get ⟨pos + t, by omega⟩) : ℝ) := by
      have h1 : (0 : ℝ) < (1 - (2 : ℝ) ^ (-76 : Int)) * caBSq st0 pos t :=
        mul_pos (by norm_num) (lt_of_lt_of_le (by positivity) hfl)
      have h2 : (0 : ℝ) < (bareissRoundU W14_P_WORDS (st0.d.get ⟨pos + t + 1, by omega⟩) (st0.d.get ⟨pos + t, by omega⟩) : ℝ) / (2 : ℝ) ^ (320 : Nat) := by linarith
      exact (div_pos_iff_of_pos_right (by positivity)).mp h2
    exact ⟨by exact_mod_cast hposR, hlo, hhi⟩
  have hsm_ok : (w14ScaleMem heap1 s_trim d_min_idx).Ok regs1 (w6Image cfg1) (w14ScaleCfg k') := by
    rw [hregs_eq, hheap_eq]; exact w14ScaleMem_ok hscr_le (by rw [← hheap_eq]; exact hsp_lt) (by unfold W14_MAX_Q; omega) hdmin_lt
  have hH_u133 : getU u133 (caPtr heap1 CA_H_VAL_OFF) 1 = W14_H_MAG := by
    rw [getU_succ, getU_zero, Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
    have hltH : caPtr heap1 CA_H_VAL_OFF < 2 ^ 64 :=
      by simpa only [Nat.add_zero] using w14A_s2_lt64 (y := 0) hsp_lt (by unfold CA_H_VAL_OFF COMP_ARENA_BYTES; omega)
    have hne : ∀ i < 11, caPtr heap1 CA_H_VAL_OFF ≠ caPtr heap1 CA_DESC_SCALE_OFF + 8 * i := fun i hi => by unfold caPtr CA_H_VAL_OFF CA_DESC_SCALE_OFF; omega
    rw [show rdW u133 _ = rdW u132 _ by unfold rdW MachineState.getMem; rw [hmu133],
        hfr_ss _ hltH (hne 10 (by decide)), hfr_so _ hltH (hne 9 (by decide)), hfr_sH _ hltH (hne 8 (by decide)),
        hfr_sdr _ hltH (hne 7 (by decide)), hfr_sD _ hltH (hne 6 (by decide)), hfr_smb _ hltH (hne 5 (by decide)),
        hfr_sws _ hltH (hne 4 (by decide)), hfr_sLr _ hltH (hne 3 (by decide)), hfr_sLZ _ hltH (hne 2 (by decide)),
        hfr_sLD _ hltH (hne 1 (by decide)), hfr_sk _ hltH (hne 0 (by decide)),
        show rdW u112 _ = rdW u111 _ by unfold rdW MachineState.getMem; rw [hmu112]]
    simpa only [Nat.mul_zero, Nat.add_zero, hx7_H, bv64_toNat_eq (a := W14_H_MAG) (by unfold W14_H_MAG; decide)] using congrArg BitVec.toNat hw_H
  have hsm_desc : (w14ScaleMem heap1 s_trim d_min_idx).DescMatches (w14ScaleCfg k') u133 := by
    unfold ScaleMem.DescMatches w14ScaleMem w14ScaleCfg; dsimp only
    have hl : ∀ i < 11, caPtr heap1 CA_DESC_SCALE_OFF + 8 * i < 2 ^ 64 := fun i hi =>
      w14A_s2_lt64 hsp_lt (by unfold CA_DESC_SCALE_OFF COMP_ARENA_BYTES; omega)
    have hu133_eq : ∀ a, rdW u133 a = rdW u132 a := fun _ => by unfold rdW MachineState.getMem; rw [hmu133]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hu133_eq, hfr_ss _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide)), hfr_so _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide)),
          hfr_sH _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide)), hfr_sdr _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide)),
          hfr_sD _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide)), hfr_smb _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide)),
          hfr_sws _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide)), hfr_sLr _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide)),
          hfr_sLZ _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide)), hfr_sLD _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide))]
      simpa only [Nat.mul_zero, Nat.add_zero, hru111 .x9 (by decide), hu111_keep .x9 (by simp), hkeep98 .x9 (by simp), hx9] using hw_sk
    · rw [hu133_eq, hfr_ss _ (hl 1 (by decide)) (ptr_off8_ne (by decide)), hfr_so _ (hl 1 (by decide)) (ptr_off8_ne (by decide)),
          hfr_sH _ (hl 1 (by decide)) (ptr_off8_ne (by decide)), hfr_sdr _ (hl 1 (by decide)) (ptr_off8_ne (by decide)),
          hfr_sD _ (hl 1 (by decide)) (ptr_off8_ne (by decide)), hfr_smb _ (hl 1 (by decide)) (ptr_off8_ne (by decide)),
          hfr_sws _ (hl 1 (by decide)) (ptr_off8_ne (by decide)), hfr_sLr _ (hl 1 (by decide)) (ptr_off8_ne (by decide)),
          hfr_sLZ _ (hl 1 (by decide)) (ptr_off8_ne (by decide))]; exact hw_sLD
    · rw [hu133_eq, hfr_ss _ (hl 2 (by decide)) (ptr_off8_ne (by decide)), hfr_so _ (hl 2 (by decide)) (ptr_off8_ne (by decide)),
          hfr_sH _ (hl 2 (by decide)) (ptr_off8_ne (by decide)), hfr_sdr _ (hl 2 (by decide)) (ptr_off8_ne (by decide)),
          hfr_sD _ (hl 2 (by decide)) (ptr_off8_ne (by decide)), hfr_smb _ (hl 2 (by decide)) (ptr_off8_ne (by decide)),
          hfr_sws _ (hl 2 (by decide)) (ptr_off8_ne (by decide)), hfr_sLr _ (hl 2 (by decide)) (ptr_off8_ne (by decide))]; exact hw_sLZ
    · rw [hu133_eq, hfr_ss _ (hl 3 (by decide)) (ptr_off8_ne (by decide)), hfr_so _ (hl 3 (by decide)) (ptr_off8_ne (by decide)),
          hfr_sH _ (hl 3 (by decide)) (ptr_off8_ne (by decide)), hfr_sdr _ (hl 3 (by decide)) (ptr_off8_ne (by decide)),
          hfr_sD _ (hl 3 (by decide)) (ptr_off8_ne (by decide)), hfr_smb _ (hl 3 (by decide)) (ptr_off8_ne (by decide)),
          hfr_sws _ (hl 3 (by decide)) (ptr_off8_ne (by decide))]; exact hw_sLr
    · rw [hu133_eq, hfr_ss _ (hl 4 (by decide)) (ptr_off8_ne (by decide)), hfr_so _ (hl 4 (by decide)) (ptr_off8_ne (by decide)),
          hfr_sH _ (hl 4 (by decide)) (ptr_off8_ne (by decide)), hfr_sdr _ (hl 4 (by decide)) (ptr_off8_ne (by decide)),
          hfr_sD _ (hl 4 (by decide)) (ptr_off8_ne (by decide)), hfr_smb _ (hl 4 (by decide)) (ptr_off8_ne (by decide))]; exact hw_sws
    · rw [hu133_eq, hfr_ss _ (hl 5 (by decide)) (ptr_off8_ne (by decide)), hfr_so _ (hl 5 (by decide)) (ptr_off8_ne (by decide)),
          hfr_sH _ (hl 5 (by decide)) (ptr_off8_ne (by decide)), hfr_sdr _ (hl 5 (by decide)) (ptr_off8_ne (by decide)),
          hfr_sD _ (hl 5 (by decide)) (ptr_off8_ne (by decide))]; exact hw_smb
    · rw [hu133_eq, hfr_ss _ (hl 6 (by decide)) (ptr_off8_ne (by decide)), hfr_so _ (hl 6 (by decide)) (ptr_off8_ne (by decide)),
          hfr_sH _ (hl 6 (by decide)) (ptr_off8_ne (by decide)), hfr_sdr _ (hl 6 (by decide)) (ptr_off8_ne (by decide)),
          hw_sD, hu123_keep .x19 (by simp), hru111 .x19 (by decide), hu111_keep .x19 (by simp), hx19_98]
    · rw [hu133_eq, hfr_ss _ (hl 7 (by decide)) (ptr_off8_ne (by decide)), hfr_so _ (hl 7 (by decide)) (ptr_off8_ne (by decide)),
          hfr_sH _ (hl 7 (by decide)) (ptr_off8_ne (by decide)),
          hw_sdr, hru123 .x20, hu123_keep .x20 (by simp), hru111 .x20 (by decide), hu111_keep .x20 (by simp), hx20_98']
    · rw [hu133_eq, hfr_ss _ (hl 8 (by decide)) (ptr_off8_ne (by decide)), hfr_so _ (hl 8 (by decide)) (ptr_off8_ne (by decide)),
          hw_sH, hru124 .x5, hru123 .x5, hu123_keep .x5 (by simp), hru111 .x5 (by decide), hru110 .x5, hx5_u110]
    · rw [hu133_eq, hfr_ss _ (hl 9 (by decide)) (ptr_off8_ne (by decide)), hw_so]; exact caPtr_add_eq (by unfold CA_D_TILDE_OFF; decide)
    · rw [hu133_eq, hw_ss]; exact caPtr_add_eq (by unfold CA_COMP_SCR_OFF; decide)
  have hdEntry_eq : ∀ i < k', (w14ScaleMem heap1 s_trim d_min_idx).dEntry (w14ScaleCfg k') i =
      (w14CellBareissCfg heap1 pos q).dOutPtr (s_trim + i) := fun i hi => by
    unfold ScaleMem.dEntry w14ScaleMem w14ScaleCfg w14CellBareissCfg CellBareissCfg.dOutPtr; dsimp only; ring
  have hdref_eq : (w14ScaleMem heap1 s_trim d_min_idx).d_ref_ptr =
      (w14CellBareissCfg heap1 pos q).dOutPtr (s_trim + d_min_idx) := by
    unfold w14ScaleMem w14CellBareissCfg CellBareissCfg.dOutPtr; dsimp only
  have hdmin_min87 : ∀ i : Fin k',
      getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr (s_trim + d_min_idx)) W14_L_D ≤
        getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr (q - 1 - i.val)) W14_L_D := fun i => by
    have hm := hdmin_min rfl (k' - 1 - i.val) (by omega)
    have h1 := hD_e97 d_min_idx hdmin_lt
    have h2 : getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr (q - 1 - i.val)) W14_L_D =
        getU e97 (caPtr heap1 CA_D_FP_OFF + 8 * (s_trim * W14_L_D) + 8 * W14_L_D * (k' - 1 - i.val)) W14_L_D := by
      rw [show q - 1 - i.val = s_trim + (k' - 1 - i.val) by omega]; exact hD_e97 _ (by omega)
    rw [h1, h2]; exact hm
  obtain ⟨s133, rSc, hp133, hcs133, hm133_sc, _, hscale_err⟩ :=
    dualScalePrep_spec hslLib.modeB.slScale (w14ScaleCfg_valid (by omega) hkQ) hsm_ok hsm_desc
      (by simp only [w14EntryBase, LBL_w6_entry, w14OffLib, w14OffModeB, modeBOffScale, dualScalePrepCode_length, Compressor.Dual.ModeBBases.fromBundle]; omega)
      (by unfold base w14EntryBase LBL_w6_entry w14OffDualSvp; omega)
      hu133 hx1_133
      (by rw [hru132 .x10 (by decide), hru129132 .x10 (by decide) (by decide), hru126129 .x10 (by decide) (by decide),
              hru125 .x10, hru124 .x10, hru123 .x10, hu123_keep .x10 (by simp), hx10_112]; unfold w14ScaleMem caPtr CA_DESC_SCALE_OFF; rfl)
      (by show 0 < getU u133 (caPtr heap1 CA_H_VAL_OFF) 1; rw [hH_u133]; unfold W14_H_MAG; decide)
      (by show getU u133 (caPtr heap1 CA_H_VAL_OFF) 1 < 2 ^ (64 * 1 - 1); rw [hH_u133]; unfold W14_H_MAG; decide)
      (fun i hi => by rw [hdEntry_eq i hi]; change 0 < getU u133 ((w14CellBareissCfg heap1 pos q).dOutPtr (s_trim + i)) W14_L_D; rw [hD_u133_eq87 (s_trim + i) (by have hi' : i < k' := hi; omega)]; exact (hD_rel_all (s_trim + i) (by have hi' : i < k' := hi; omega)).1)
      (by dsimp only [w14ScaleCfg]; rw [hdref_eq, hD_u133_eq87 (s_trim + d_min_idx) (by omega)]; exact (hD_rel_all (s_trim + d_min_idx) (by omega)).1)
      (fun i hi => ⟨fun h => by dsimp only [w14ScaleCfg] at h; omega, fun _ => by
        have hi' : i < k' := hi
        rw [hdref_eq, hdEntry_eq ((w14ScaleCfg k').k - 1 - i) (by dsimp only [w14ScaleCfg]; omega)]
        change getU u133 ((w14CellBareissCfg heap1 pos q).dOutPtr (s_trim + d_min_idx)) W14_L_D ≤
          getU u133 ((w14CellBareissCfg heap1 pos q).dOutPtr (s_trim + (k' - 1 - i))) W14_L_D
        rw [hD_u133_eq87 _ (by omega), hD_u133_eq87 _ (by omega),
            show s_trim + (k' - 1 - i) = q - 1 - i by omega]
        exact hdmin_min87 ⟨i, hi'⟩⟩)
  have hm133_ca : MemOnlyIn s87 s133 (caPtr heap1 0) (caPtr heap1 COMP_ARENA_BYTES) := fun addr ha hdisj => by
    have h1 : rdW s133 addr = rdW u133 addr := hm133_sc.rdW_eq ha (fun hm => by
      rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · dsimp only [w14ScaleMem, w14ScaleCfg] at h1 h2
        simp only [caPtr, CA_D_TILDE_OFF, ScaleCfg.L_u0, W14_L_Z, W14_L_RES, COMP_ARENA_BYTES] at h1 h2 hdisj; omega
      · dsimp only [w14ScaleMem, w14ScaleCfg] at h1 h2
        simp only [caPtr, CA_COMP_SCR_OFF, ScaleCfg.scratchWords, ScaleCfg.L_n, ScaleCfg.L_sq, ScaleCfg.L_mul, W14_L_D, W14_W_SQRT, W14_L_Z, W14_L_RES, COMP_ARENA_BYTES] at h1 h2 hdisj; omega)
    have h2 : rdW u133 addr = rdW s98 addr := hmu133_98 addr ha
      (by rcases hdisj with h | h <;> (simp only [caPtr, CA_H_VAL_OFF, COMP_ARENA_BYTES] at h ⊢; omega))
      (by rcases hdisj with h | h
          · exact Or.inl (by simp only [caPtr, CA_DESC_SCALE_OFF] at h ⊢; omega)
          · exact Or.inr (by simp only [caPtr, CA_DESC_SCALE_OFF, COMP_ARENA_BYTES] at h ⊢; omega))
    rw [h1, h2]; unfold rdW MachineState.getMem; rw [hm98_87]
  have hkeep133 : ∀ r, r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x24 ∨ r = .x26 ∨ r = .x27 → s133.getReg r = s87.getReg r := fun r hr => by
    have hcs : IsCalleeSaved r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [IsCalleeSaved]
    have hne : r ≠ .x1 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hcs133 r hcs).trans ((hru132 r hne.1).trans ((hru129132 r hne.2.2.1 hne.2.1).trans ((hru126129 r hne.2.2.1 hne.2.1).trans
      ((hru125 r).trans ((hru124 r).trans ((hru123 r).trans ((hu123_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> simp)).trans
        ((hru111 r hne.2.2.2).trans ((hu111_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> simp)).trans (hkeep98 r hr))))))))))
  have hscale_err87 : ∀ i : Fin k',
      let d_real_i := (getS s133 ((w14ScaleMem heap1 s_trim d_min_idx).outEntry (w14ScaleCfg k') i.val) 3 : ℝ) / (2 : ℝ) ^ (128 : Nat)
      let d_id_i := ((W14_H_MAG : Nat) : ℝ) * Real.sqrt ((getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr (s_trim + d_min_idx)) W14_L_D : ℝ) /
          (getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr (q - 1 - i.val)) W14_L_D : ℝ))
      d_real_i ≤ d_id_i ∧
      |d_real_i / d_id_i - 1| ≤ Real.sqrt ((getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr (q - 1 - i.val)) W14_L_D : ℝ) /
          (getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr (s_trim + d_min_idx)) W14_L_D : ℝ)) / (2 : ℝ) ^ (128 : Nat) := fun i => by
    have hs := hscale_err i.val i.isLt
    simp only [w14ScaleCfg, W14_L_Z, W14_L_RES, W14_W_SQRT, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hs
    dsimp only
    rw [← hH_u133, ← hD_u133_eq87 (s_trim + d_min_idx) (by omega), ← hD_u133_eq87 (q - 1 - i.val) (by omega),
        ← hdref_eq, show q - 1 - i.val = s_trim + (k' - 1 - i.val) by omega, ← hdEntry_eq (k' - 1 - i.val) (by omega)]
    exact hs
  have hT_s133 : ∀ i j, i < k' → j < k' → i < j →
      getS s133 (caPtr heap1 CA_T_HAT_OFF + 8 * ((i * k' + j) * W14_L_INV)) W14_L_INV =
        getS s87 ((w14WtuMem heap1).tEntry (w14WtuCfg k') i j) W14_L_INV := fun i j hi hj hij =>
    getS_congr_ptr fun l hl => by
      have h6 : (i * k' + j) * W14_L_INV + l < 64 * 64 * 6 := by
        have := w14_idx_bnd (i := i) (j := j) (k' := k') hi hj hq64' hl
        unfold W14_L_INV at this ⊢; omega
      have hlt : caPtr heap1 CA_T_HAT_OFF + 8 * ((i * k' + j) * W14_L_INV) + 8 * l < 2 ^ 64 :=
        w14A_s2_lt64' hsp_lt (by unfold CA_T_HAT_OFF COMP_ARENA_BYTES; unfold W14_L_INV at h6 ⊢; omega)
      rw [hm133_sc.rdW_eq hlt (fun hm => by
            rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              (dsimp only [w14ScaleMem, w14ScaleCfg] at h1 h2
               simp only [caPtr, CA_T_HAT_OFF, CA_D_TILDE_OFF, CA_COMP_SCR_OFF, ScaleCfg.scratchWords, ScaleCfg.L_u0, ScaleCfg.L_n, ScaleCfg.L_sq, ScaleCfg.L_mul, W14_L_D, W14_W_SQRT, W14_L_Z, W14_L_RES] at h1 h2; omega)),
          hmu133_98 _ hlt (by unfold caPtr CA_T_HAT_OFF CA_H_VAL_OFF; omega) (Or.inr (by unfold caPtr CA_T_HAT_OFF CA_DESC_SCALE_OFF; omega))]
      unfold rdW MachineState.getMem; rw [hm98_87]; rfl
  have hU_s133 : ∀ idx < halfWordsFor (colUpperCount k'),
      rdW s133 (caPtr heap1 CA_U_H16_OFF + 8 * idx) = rdW s87 (caPtr heap1 CA_U_H16_OFF + 8 * idx) := fun idx hidx => by
    have hhw := w14A_halfWordsFor_colUpper_le hkQ
    have hlt : caPtr heap1 CA_U_H16_OFF + 8 * idx < 2 ^ 64 :=
      w14A_s2_lt64 hsp_lt (by unfold CA_U_H16_OFF COMP_ARENA_BYTES; omega)
    rw [hm133_sc.rdW_eq hlt (fun hm => by
          rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            (dsimp only [w14ScaleMem] at h1 h2; simp only [caPtr, CA_U_H16_OFF, CA_D_TILDE_OFF, CA_COMP_SCR_OFF] at h1; omega)),
        hmu133_98 _ hlt (by unfold caPtr CA_U_H16_OFF CA_H_VAL_OFF; omega) (Or.inr (by unfold caPtr CA_U_H16_OFF CA_DESC_SCALE_OFF; omega))]
    unfold rdW MachineState.getMem; rw [hm98_87]
  have r_pre3 : GuardedRuns regs1 (w6Image cfg1) s87 e97 10 11 :=
    (((((((re87.thenDo re88).thenDo re8991).thenDo re91).thenDo re92).thenDo re93).thenDo re94).thenDo re95).thenDo re96
  have r_pre4 : GuardedRuns regs1 (w6Image cfg1) s98 u133 35 35 :=
    ((((((((((((((((((((ru98.thenDo ru99).thenDo ru100).thenDo ru101).thenDo ru102).thenDo ru103).thenDo ru104).thenDo ru105).thenDo ru106).thenDo ru107).thenDo ru108).thenDo ru109).thenDo ru110).thenDo ru111).thenDo ru112).thenDo ru113115).thenDo ru115117).thenDo ru117119).thenDo ru119121).thenDo ru121123).thenDo ru123).thenDo ru124 |>.thenDo ru125 |>.thenDo ru126129 |>.thenDo ru129132 |>.thenDo ru132
  have r2b : GuardedRunsLe regs1 (w6Image cfg1) s87 s133 (10 + findExtremumCyc k' W14_L_D + 1 + 35 + scaleTotalCyc (w14ScaleCfg k')) (11 + findExtremumCyc k' W14_L_D + 1 + 35 + scaleTotalCyc (w14ScaleCfg k')) :=
    ((((GuardedRunsLe.of_exact r_pre3).thenDo rExt).thenDo (GuardedRunsLe.of_exact r97)).thenDo (GuardedRunsLe.of_exact r_pre4)).thenDo rSc
  exact ⟨s133, d_min_idx, r2b.mono (by omega) (by omega), hp133,
    (hkeep133 .x8 (by simp)).trans hx8, (hkeep133 .x9 (by simp)).trans hx9,
    (hkeep133 .x18 (by simp)).trans hx18, (hkeep133 .x24 (by simp)).trans hx24,
    (hkeep133 .x26 (by simp)).trans hx26, (hkeep133 .x27 (by simp)).trans hx27,
    hm133_ca, hdmin_lt, hD_rel_all, hdmin_min87, hscale_err87, hT_s133, hU_s133⟩

/-- Stage 2c (`133..181` → `182`): `dualPrepULo` + `compRoundTri`. -/
private theorem w14_dual_svp_stage2c_at {maxDim S a b p k n pos q s_trim d_min_idx : Nat} {cfg1 : W6Config}
    {st0 : Core.State n n} {s87 s133 : State}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hq64 : q ≤ 64) (hposq : pos + q ≤ n)
    (hs_lt : s_trim < q) (hk2 : 2 ≤ q - s_trim) (hdmin_lt : d_min_idx < q - s_trim)
    (hslSvp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualSvp) (w14DualSvpModeBCode (w14EntryBase cfg1)))
    (hslLib : W14LibSlices (w6Image cfg1) (w14EntryBase cfg1 + w14OffLib))
    (hfloor : ∀ t < q, ((2 : ℝ) ^ (245 : Nat))⁻¹ ≤ caBSq st0 pos t)
    (hlll : ∀ t, t + 1 < q → caBSq st0 pos t ≤ (100 / 74 : ℝ) * caBSq st0 pos (t + 1))
    (hp133 : s133.pc = pcAt (w14EntryBase cfg1 + w14OffDualSvp + 133))
    (hx8 : s133.getReg .x8 = BitVec.ofNat 64 s_trim)
    (hx9 : s133.getReg .x9 = BitVec.ofNat 64 (q - s_trim))
    (hx18 : s133.getReg .x18 = BitVec.ofNat 64 q)
    (hx24 : s133.getReg .x24 = BitVec.ofNat 64 (caPtr (w6Heap cfg1 p k a b) 0))
    (hx26 : s133.getReg .x26 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx27 : s133.getReg .x27 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hstrim_ge87 : getU s87 ((w14CellBareissCfg (w6Heap cfg1 p k a b) pos q).dOutPtr (q - 1)) W14_L_D ≤
      2 * getU s87 ((w14CellBareissCfg (w6Heap cfg1 p k a b) pos q).dOutPtr s_trim) W14_L_D)
    (hD_rel_all : ∀ t < q,
      0 < getU s87 ((w14CellBareissCfg (w6Heap cfg1 p k a b) pos q).dOutPtr t) W14_L_D ∧
      (1 - (2 : ℝ) ^ (-76 : Int)) * caBSq st0 pos t ≤
        (getU s87 ((w14CellBareissCfg (w6Heap cfg1 p k a b) pos q).dOutPtr t) W14_L_D : ℝ) / (2 : ℝ) ^ (320 : Nat) ∧
      (getU s87 ((w14CellBareissCfg (w6Heap cfg1 p k a b) pos q).dOutPtr t) W14_L_D : ℝ) / (2 : ℝ) ^ (320 : Nat) ≤
        (1 + (2 : ℝ) ^ (-76 : Int)) * caBSq st0 pos t)
    (hdmin_min : ∀ i : Fin (q - s_trim),
      getU s87 ((w14CellBareissCfg (w6Heap cfg1 p k a b) pos q).dOutPtr (s_trim + d_min_idx)) W14_L_D ≤
        getU s87 ((w14CellBareissCfg (w6Heap cfg1 p k a b) pos q).dOutPtr (q - 1 - i.val)) W14_L_D)
    (hscale_err : ∀ i : Fin (q - s_trim),
      let d_real_i := (getS s133 ((w14ScaleMem (w6Heap cfg1 p k a b) s_trim d_min_idx).outEntry (w14ScaleCfg (q - s_trim)) i.val) 3 : ℝ) / (2 : ℝ) ^ (128 : Nat)
      let d_id_i := ((W14_H_MAG : Nat) : ℝ) * Real.sqrt ((getU s87 ((w14CellBareissCfg (w6Heap cfg1 p k a b) pos q).dOutPtr (s_trim + d_min_idx)) W14_L_D : ℝ) /
          (getU s87 ((w14CellBareissCfg (w6Heap cfg1 p k a b) pos q).dOutPtr (q - 1 - i.val)) W14_L_D : ℝ))
      d_real_i ≤ d_id_i ∧
      |d_real_i / d_id_i - 1| ≤ Real.sqrt ((getU s87 ((w14CellBareissCfg (w6Heap cfg1 p k a b) pos q).dOutPtr (q - 1 - i.val)) W14_L_D : ℝ) /
          (getU s87 ((w14CellBareissCfg (w6Heap cfg1 p k a b) pos q).dOutPtr (s_trim + d_min_idx)) W14_L_D : ℝ)) / (2 : ℝ) ^ (128 : Nat))
    (hT_s133 : ∀ i j, i < q - s_trim → j < q - s_trim → i < j →
      getS s133 (caPtr (w6Heap cfg1 p k a b) CA_T_HAT_OFF + 8 * ((i * (q - s_trim) + j) * W14_L_INV)) W14_L_INV =
        getS s87 ((w14WtuMem (w6Heap cfg1 p k a b)).tEntry (w14WtuCfg (q - s_trim)) i j) W14_L_INV)
    (hTtri : (Matrix.of fun (i j : Fin (q - s_trim)) =>
      if i.val ≤ j.val then (getS s87 ((w14WtuMem (w6Heap cfg1 p k a b)).tEntry (w14WtuCfg (q - s_trim)) i.val j.val) W14_L_INV : ℝ) / ((2 : ℝ) ^ (64 * W14_W_INV)) else 0).IsUpperTriangular)
    (hTdiag : ∀ i : Fin (q - s_trim),
      (Matrix.of fun (i j : Fin (q - s_trim)) =>
        if i.val ≤ j.val then (getS s87 ((w14WtuMem (w6Heap cfg1 p k a b)).tEntry (w14WtuCfg (q - s_trim)) i.val j.val) W14_L_INV : ℝ) / ((2 : ℝ) ^ (64 * W14_W_INV)) else 0) i i = 1)
    (hTsize : ∀ i j : Fin (q - s_trim), i < j →
      |(Matrix.of fun (i j : Fin (q - s_trim)) =>
        if i.val ≤ j.val then (getS s87 ((w14WtuMem (w6Heap cfg1 p k a b)).tEntry (w14WtuCfg (q - s_trim)) i.val j.val) W14_L_INV : ℝ) / ((2 : ℝ) ^ (64 * W14_W_INV)) else 0) i j| ≤ 1 / 2) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    let base := w14EntryBase cfg1 + w14OffDualSvp
    let k' := q - s_trim
    let r_rev : Fin k' → ℝ := fun i => Real.sqrt (caBSq st0 pos (q - 1 - i.val))
    let T_hat : Square k' := Matrix.of fun i j =>
      if i.val ≤ j.val then (getS s87 ((w14WtuMem heap1).tEntry (w14WtuCfg k') i.val j.val) W14_L_INV : ℝ) / ((2 : ℝ) ^ (64 * W14_W_INV)) else 0
    ∃ s182 c182 : State,
      GuardedRunsLe regs1 (w6Image cfg1) s133 s182
        (49 + prepULoCyc k' W14_L_MU_LO + compRoundTotalCyc (w14CompRoundCfg k'))
        (49 + prepULoCyc k' W14_L_MU_LO + compRoundTotalCyc (w14CompRoundCfg k')) ∧
      s182.pc = pcAt (base + 182) ∧
      s182.getReg .x8 = BitVec.ofNat 64 s_trim ∧
      s182.getReg .x9 = BitVec.ofNat 64 k' ∧
      s182.getReg .x18 = BitVec.ofNat 64 q ∧
      s182.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) ∧
      s182.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      s182.getReg .x27 = BitVec.ofNat 64 heap1 ∧
      MemOnlyIn s133 s182 (caPtr heap1 0) (caPtr heap1 COMP_ARENA_BYTES) ∧
      (∀ idx < halfWordsFor (colUpperCount k'),
        rdW s182 (caPtr heap1 CA_U_H16_OFF + 8 * idx) = rdW s133 (caPtr heap1 CA_U_H16_OFF + 8 * idx)) ∧
      (∀ i j : Fin k', (r_rev i) ^ 2 / (r_rev j) ^ 2 ≤ (2 : ℝ) ^ (32 : Nat)) ∧
      (∀ i : Fin k',
        let d_real_i := (getS c182 ((w14CompRoundMem heap1).dEntry (w14CompRoundCfg k') i.val) 3 : ℝ) / (2 : ℝ) ^ (128 : Nat)
        let d_id_i := ((W14_H_MAG : Nat) : ℝ) * Real.sqrt ((getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr (s_trim + d_min_idx)) W14_L_D : ℝ) /
            (getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr (q - 1 - i.val)) W14_L_D : ℝ))
        d_real_i ≤ d_id_i ∧
        |d_real_i / d_id_i - 1| ≤ Real.sqrt ((getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr (q - 1 - i.val)) W14_L_D : ℝ) /
            (getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr (s_trim + d_min_idx)) W14_L_D : ℝ)) / (2 : ℝ) ^ (128 : Nat)) ∧
      (∀ i : Fin k', 0 < getS c182 ((w14CompRoundMem heap1).dEntry (w14CompRoundCfg k') i.val) 3 ∧
        getS c182 ((w14CompRoundMem heap1).dEntry (w14CompRoundCfg k') i.val) 3 ≤ (W14_H_MAG : Int) * 2 ^ 128) ∧
      (∀ i j : Fin k', i < j → T_hat i j =
        (getS c182 ((w14CompRoundMem heap1).uHiEntry (w14CompRoundCfg k') i.val j.val) W14_L_INV : ℝ) / (2 : ℝ) ^ (64 * W14_W_INV)) ∧
      (∀ i j, i < k' → j < k' → i < j →
        getS c182 ((w14CompRoundMem heap1).uLoEntry (w14CompRoundCfg k') i j) W14_L_MU_LO =
          roundShiftWords (getS c182 ((w14CompRoundMem heap1).uHiEntry (w14CompRoundCfg k') i j) W14_L_INV) 4) ∧
      let Z'_182 : IntMat k' := Matrix.of fun i j => getS s182 ((w14CompRoundMem heap1).zEntry (w14CompRoundCfg k') i.val j.val) 1
      let d_real : Fin k' → ℝ := fun i => (getS c182 ((w14CompRoundMem heap1).dEntry (w14CompRoundCfg k') i.val) 3 : ℝ) / (2 : ℝ) ^ (128 : Nat)
      let F_round : Square k' := Matrix.of fun i j =>
        (-(compRoundENegRef (w14CompRoundCfg k')
            (fun u => getS c182 ((w14CompRoundMem heap1).dEntry (w14CompRoundCfg k') u) 3)
            (fun u v => getS c182 ((w14CompRoundMem heap1).uHiEntry (w14CompRoundCfg k') u v) W14_L_INV)
            (fun u v => getS c182 ((w14CompRoundMem heap1).uLoEntry (w14CompRoundCfg k') u v) W14_L_MU_LO) i.val j.val : ℝ) /
          (2 : ℝ) ^ (128 : Nat)) / d_real j
      let E_acc : Square k' := castIntMatrix Z'_182 - (1 + F_round) * (Matrix.diagonal d_real * T_hat)
      Z'_182.IsUpperTriangular ∧
      F_round.IsUpperTriangular ∧
      (∀ i j : Fin k', |F_round i j| ≤ 1 / (2 * d_real j)) ∧
      (∀ i j : Fin k', j ≤ i → E_acc i j = 0) ∧
      (∀ i j : Fin k', i < j →
        |E_acc i j| ≤ 1 / (2 : ℝ) ^ (128 : Nat) +
          (1 / 2) * ∑ l ∈ Finset.Ico i.val j.val,
            |(getS c182 ((w14CompRoundMem heap1).uLoEntry (w14CompRoundCfg k') l j.val) W14_L_MU_LO : ℝ) / (2 : ℝ) ^ (64 : Nat) -
              (getS c182 ((w14CompRoundMem heap1).uHiEntry (w14CompRoundCfg k') l j.val) W14_L_INV : ℝ) / (2 : ℝ) ^ (320 : Nat)|) := by
  intro heap1 regs1 base k' r_rev T_hat
  change s133.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) at hx24
  change s133.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) at hx26
  change s133.getReg .x27 = BitVec.ofNat 64 heap1 at hx27
  have hregs_eq : regs1 = dimensionRegions p k (w6Image cfg1) S a b := w6ExtRegs_zero cfg1 hw.hoff0 p k S a b
  have hheap_eq : heap1 = riscvDimensionOutputBase p k + outputBytes p k a b := by
    unfold heap1 w6Heap; rw [hw.hoff0, Nat.add_zero]
  have hscr_le := hw.w14_scratch_le hkp hp
  have hsp_lt := hw.w14_space_lt hkp hp
  have hbeta180 : cfg1.beta ≤ 180 := hw.hs1.cfg_valid.2.2.2.2.2.2.1
  have hkQ : k' ≤ W14_MAX_Q := by unfold W14_MAX_Q; omega
  have hq64' : k' ≤ 64 := by omega
  have hf : ∀ idx (hi : idx < 216) (st : State), st.pc = pcAt (base + idx) →
      fetch (w6Image cfg1) st = some ((w14DualSvpModeBCode 0)[idx]'(by rw [w14DualSvpModeBCode_length]; omega)) :=
    w14A_s2_fetch hslSvp
  have hbuf_ca : ∀ off words (hal : off % 8 = 0) (hle : off + 8 * words ≤ COMP_ARENA_BYTES) (w : Bool),
      BufOk regs1 (w6Image cfg1) (caPtr heap1 off) words w :=
    w14A_s2_buf_ca hw hkp hp
  -- `133..149`: fill `w14PrepULoDesc` + call `dualPrepULo_spec` (`149 → 150`)
  have hpl_desc_buf := hbuf_ca CA_DESC_PREPLO_OFF 7 (by decide) (by decide) true
  obtain ⟨v134, rv133, hv134, hmv134, hx10_134, hrv133⟩ := step_addi_nat_ex (regions := regs1) (hf 133 (by decide) s133 hp133) hp133 (by decide) hx24 (by decide)
  obtain ⟨v135, rv134, hv135, hw_pk, hfr_pk, hrv134⟩ := step_sd_buf_ex (regions := regs1) (hf 134 (by decide) v134 hv134) hv134 hpl_desc_buf (i := 0) (by decide) (by rw [hx10_134, Nat.mul_zero, Nat.add_zero]; rw [caPtr_zero_add, sext12_zero, BitVec.add_zero]; rfl)
  obtain ⟨v137, rv135137, hv137, hw_pLh, hfr_pLh, hrv135137⟩ := step_li_sd_ex (regs := regs1) (hf 135 (by decide) v135 hv135) (hf 136 (by decide)) hv135 (by decide) (by decide) hpl_desc_buf (idx := 1) (by decide) rfl (by decide) (by decide) (by rw [hrv134 .x10, hx10_134]; rw [caPtr_zero_add]; rfl)
  obtain ⟨v139, rv137139, hv139, hw_pLl, hfr_pLl, hrv137139⟩ := step_li_sd_ex (regs := regs1) (hf 137 (by decide) v137 hv137) (hf 138 (by decide)) hv137 (by decide) (by decide) hpl_desc_buf (idx := 2) (by decide) rfl (by decide) (by decide) (by rw [hrv135137 .x10 (by decide), hrv134 .x10, hx10_134]; rw [caPtr_zero_add]; rfl)
  obtain ⟨v141, rv139141, hv141, hw_psh, hfr_psh, hrv139141⟩ := step_li_sd_ex (regs := regs1) (hf 139 (by decide) v139 hv139) (hf 140 (by decide)) hv139 (by decide) (by decide) hpl_desc_buf (idx := 3) (by decide) rfl (by decide) (by decide) (by rw [hrv137139 .x10 (by decide), hrv135137 .x10 (by decide), hrv134 .x10, hx10_134]; rw [caPtr_zero_add]; rfl)
  obtain ⟨v144, rv141144, hv144, hw_pT, hfr_pT, hrv141144⟩ := step_lui_add_sd_ex (regs := regs1) (hf 141 (by decide) v141 hv141) (hf 142 (by decide)) (hf 143 (by decide)) hv141 (by decide) (by decide) (by decide) (by decide) (by decide) hpl_desc_buf (idx := 4) (by decide) rfl (by decide) (by decide)
    ((hrv139141 .x24 (by decide)).trans ((hrv137139 .x24 (by decide)).trans ((hrv135137 .x24 (by decide)).trans ((hrv134 .x24).trans ((hrv133 .x24 (by decide)).trans hx24)))))
    (by rw [hrv139141 .x10 (by decide), hrv137139 .x10 (by decide), hrv135137 .x10 (by decide), hrv134 .x10, hx10_134]; rw [caPtr_zero_add]; rfl)
  obtain ⟨v147, rv144147, hv147, hw_pLo, hfr_pLo, hrv144147⟩ := step_lui_add_sd_ex (regs := regs1) (hf 144 (by decide) v144 hv144) (hf 145 (by decide)) (hf 146 (by decide)) hv144 (by decide) (by decide) (by decide) (by decide) (by decide) hpl_desc_buf (idx := 5) (by decide) rfl (by decide) (by decide)
    ((hrv141144 .x24 (by decide) (by decide)).trans ((hrv139141 .x24 (by decide)).trans ((hrv137139 .x24 (by decide)).trans ((hrv135137 .x24 (by decide)).trans ((hrv134 .x24).trans ((hrv133 .x24 (by decide)).trans hx24))))))
    (by rw [hrv141144 .x10 (by decide) (by decide), hrv139141 .x10 (by decide), hrv137139 .x10 (by decide), hrv135137 .x10 (by decide), hrv134 .x10, hx10_134]; rw [caPtr_zero_add]; rfl)
  obtain ⟨v148, rv147, hv148, hmv148, hx5_148, hrv147⟩ := step_addi_nat_ex (regions := regs1) (hf 147 (by decide) v147 hv147) hv147 (by decide)
    ((hrv144147 .x24 (by decide) (by decide)).trans ((hrv141144 .x24 (by decide) (by decide)).trans ((hrv139141 .x24 (by decide)).trans ((hrv137139 .x24 (by decide)).trans ((hrv135137 .x24 (by decide)).trans ((hrv134 .x24).trans ((hrv133 .x24 (by decide)).trans hx24))))))) (by decide)
  obtain ⟨v149, rv148, hv149, hw_pSv, hfr_pSv, hrv148⟩ := step_sd_buf_ex (regions := regs1) (hf 148 (by decide) v148 hv148) hv148 hpl_desc_buf (i := 6) (by decide)
    (by rw [hrv147 .x10 (by decide), hrv144147 .x10 (by decide) (by decide), hrv141144 .x10 (by decide) (by decide), hrv139141 .x10 (by decide), hrv137139 .x10 (by decide), hrv135137 .x10 (by decide), hrv134 .x10, hx10_134]; rw [caPtr_zero_add]; exact bv64_add_sext12_nat (by decide))
  have hjl149 : pcAt (base + 149) + signExtend21 (relJalOff 3182 1426) = pcAt (w14EntryBase cfg1 + w14OffLib + w14OffModeB + modeBOffPrepLo) := by
    have h1 : base + 149 = w14EntryBase cfg1 + 3182 := by unfold base w14OffDualSvp; omega
    have h2 : w14EntryBase cfg1 + w14OffLib + w14OffModeB + modeBOffPrepLo = w14EntryBase cfg1 + 1426 := by unfold w14OffLib w14OffModeB modeBOffPrepLo; omega
    rw [h1, h2]; exact svp_pcAt_jl (w14EntryBase cfg1) rfl (by decide) (by decide)
  obtain ⟨v150, rv149, hv150, hmv150, hx1_150, hrv149⟩ := step_jal_ex (regions := regs1) (hf 149 (by decide) v149 hv149) hv149 hjl149 (by decide)
  have hmv150_133 : MemOnlyIn s133 v150 (caPtr heap1 CA_DESC_PREPLO_OFF) (caPtr heap1 (CA_DESC_PREPLO_OFF + 56)) := fun addr ha hdisj => by
    have hne : ∀ i < 7, addr ≠ caPtr heap1 CA_DESC_PREPLO_OFF + 8 * i := fun i hi => by unfold caPtr CA_DESC_PREPLO_OFF at hdisj ⊢; omega
    rw [show rdW v150 addr = rdW v149 addr by unfold rdW MachineState.getMem; rw [hmv150],
        hfr_pSv addr ha (hne 6 (by decide)), show rdW v148 addr = rdW v147 addr by unfold rdW MachineState.getMem; rw [hmv148],
        hfr_pLo addr ha (hne 5 (by decide)), hfr_pT addr ha (hne 4 (by decide)),
        hfr_psh addr ha (hne 3 (by decide)), hfr_pLl addr ha (hne 2 (by decide)),
        hfr_pLh addr ha (hne 1 (by decide)), hfr_pk addr ha (hne 0 (by decide))]
    unfold rdW MachineState.getMem; rw [hmv134]
  have hp_ok : (w14PrepULoDesc heap1 k').Ok regs1 (w6Image cfg1) := by
    rw [hregs_eq, hheap_eq]; exact w14PrepULoDesc_ok hscr_le (by rw [← hheap_eq]; exact hsp_lt) hkQ
  have hp_desc : (w14PrepULoDesc heap1 k').Matches v150 := by
    unfold PrepULoDesc.Matches w14PrepULoDesc; dsimp only
    have hl : ∀ i < 7, caPtr heap1 CA_DESC_PREPLO_OFF + 8 * i < 2 ^ 64 := fun i hi =>
      w14A_s2_lt64 hsp_lt (by unfold CA_DESC_PREPLO_OFF COMP_ARENA_BYTES; omega)
    have hv150_eq : ∀ a, rdW v150 a = rdW v149 a := fun _ => by unfold rdW MachineState.getMem; rw [hmv150]
    have hv148_eq : ∀ a, rdW v148 a = rdW v147 a := fun _ => by unfold rdW MachineState.getMem; rw [hmv148]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hv150_eq, hfr_pSv _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide)), hv148_eq,
          hfr_pLo _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide)), hfr_pT _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide)),
          hfr_psh _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide)), hfr_pLl _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide)),
          hfr_pLh _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide))]
      simpa only [Nat.mul_zero, Nat.add_zero, hrv133 .x9 (by decide), hx9] using hw_pk
    · rw [hv150_eq, hfr_pSv _ (hl 1 (by decide)) (ptr_off8_ne (by decide)), hv148_eq,
          hfr_pLo _ (hl 1 (by decide)) (ptr_off8_ne (by decide)), hfr_pT _ (hl 1 (by decide)) (ptr_off8_ne (by decide)),
          hfr_psh _ (hl 1 (by decide)) (ptr_off8_ne (by decide)), hfr_pLl _ (hl 1 (by decide)) (ptr_off8_ne (by decide))]; exact hw_pLh
    · rw [hv150_eq, hfr_pSv _ (hl 2 (by decide)) (ptr_off8_ne (by decide)), hv148_eq,
          hfr_pLo _ (hl 2 (by decide)) (ptr_off8_ne (by decide)), hfr_pT _ (hl 2 (by decide)) (ptr_off8_ne (by decide)),
          hfr_psh _ (hl 2 (by decide)) (ptr_off8_ne (by decide))]; exact hw_pLl
    · rw [hv150_eq, hfr_pSv _ (hl 3 (by decide)) (ptr_off8_ne (by decide)), hv148_eq,
          hfr_pLo _ (hl 3 (by decide)) (ptr_off8_ne (by decide)), hfr_pT _ (hl 3 (by decide)) (ptr_off8_ne (by decide))]; exact hw_psh
    · rw [hv150_eq, hfr_pSv _ (hl 4 (by decide)) (ptr_off8_ne (by decide)), hv148_eq,
          hfr_pLo _ (hl 4 (by decide)) (ptr_off8_ne (by decide)), hw_pT]; exact caPtr_add_eq (by unfold CA_T_HAT_OFF; decide)
    · rw [hv150_eq, hfr_pSv _ (hl 5 (by decide)) (ptr_off8_ne (by decide)), hv148_eq, hw_pLo]; exact caPtr_add_eq (by unfold CA_T_LO_OFF; decide)
    · rw [hv150_eq, hw_pSv, hx5_148]; rw [caPtr_zero_add]; rfl
  have hT_v150 : ∀ i j, i < k' → j < k' → i < j →
      getS v150 (caPtr heap1 CA_T_HAT_OFF + 8 * ((i * k' + j) * W14_L_INV)) W14_L_INV =
        getS s87 ((w14WtuMem heap1).tEntry (w14WtuCfg k') i j) W14_L_INV := fun i j hi hj hij => by
    have h1 : getS v150 (caPtr heap1 CA_T_HAT_OFF + 8 * ((i * k' + j) * W14_L_INV)) W14_L_INV =
        getS s133 (caPtr heap1 CA_T_HAT_OFF + 8 * ((i * k' + j) * W14_L_INV)) W14_L_INV :=
      getS_congr fun l hl => by
        have h6 : (i * k' + j) * W14_L_INV + l < 64 * 64 * 6 := by
          have := w14_idx_bnd (i := i) (j := j) (k' := k') hi hj hq64' hl
          unfold W14_L_INV at this ⊢; omega
        have hlt : caPtr heap1 CA_T_HAT_OFF + 8 * ((i * k' + j) * W14_L_INV) + 8 * l < 2 ^ 64 :=
          w14A_s2_lt64' hsp_lt (by unfold CA_T_HAT_OFF COMP_ARENA_BYTES; unfold W14_L_INV at h6 ⊢; omega)
        exact hmv150_133.rdW_eq hlt (Or.inr (by unfold caPtr CA_T_HAT_OFF CA_DESC_PREPLO_OFF; omega))
    exact h1.trans (hT_s133 i j hi hj hij)
  have hT_abs_87 : ∀ i j, i < k' → j < k' → i < j →
      |getS s87 ((w14WtuMem heap1).tEntry (w14WtuCfg k') i j) W14_L_INV| ≤ 2 ^ 319 := fun i j hi hj hij => by
    have h1 := hTsize ⟨i, hi⟩ ⟨j, hj⟩ hij
    dsimp only [Matrix.of_apply] at h1
    rw [if_pos (le_of_lt hij)] at h1
    exact w14A_s2_abs_div h1
  have hp_fit : ∀ i < k', ∀ j < k', i < j →
      -(2 ^ (64 * W14_L_MU_LO - 1) : Int) ≤ roundShiftWords (getS v150 (caPtr heap1 CA_T_HAT_OFF + 8 * ((i * k' + j) * W14_L_INV)) W14_L_INV) 4 ∧
      roundShiftWords (getS v150 (caPtr heap1 CA_T_HAT_OFF + 8 * ((i * k' + j) * W14_L_INV)) W14_L_INV) 4 < (2 ^ (64 * W14_L_MU_LO - 1) : Int) := fun i hi j hj hij => by
    rw [hT_v150 i j hi hj hij]
    exact w14A_s2_hp_fit (hT_abs_87 i j hi hj hij)
  obtain ⟨s150, rPL, hp150, hcs150, hm150_pl, hTlo_eq⟩ :=
    dualPrepULo_spec hslLib.modeB.slPrepLo hp_ok hp_desc
      (by simp only [w14EntryBase, LBL_w6_entry, w14OffLib, w14OffModeB, modeBOffPrepLo, dualPrepULoCode_length, Compressor.Dual.ModeBBases.fromBundle]; omega)
      (by unfold base w14EntryBase LBL_w6_entry w14OffDualSvp; omega)
      hv150 hx1_150
      (by rw [hrv149 .x10 (by decide), hrv148 .x10, hrv147 .x10 (by decide), hrv144147 .x10 (by decide) (by decide),
              hrv141144 .x10 (by decide) (by decide), hrv139141 .x10 (by decide), hrv137139 .x10 (by decide),
              hrv135137 .x10 (by decide), hrv134 .x10, hx10_134]; unfold w14PrepULoDesc caPtr CA_DESC_PREPLO_OFF; rfl)
      hp_fit
  have hm150_ca : MemOnlyIn s133 s150 (caPtr heap1 0) (caPtr heap1 COMP_ARENA_BYTES) :=
    (hmv150_133.mono (by unfold caPtr CA_DESC_PREPLO_OFF; omega) (by unfold caPtr CA_DESC_PREPLO_OFF COMP_ARENA_BYTES; omega)).trans
      (fun addr ha hdisj => hm150_pl.rdW_eq ha (fun hm => by
        rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · dsimp only [w14PrepULoDesc] at h1 h2; have : k' * k' ≤ 64 * 64 := Nat.mul_le_mul hq64' hq64'
          simp only [caPtr, CA_T_LO_OFF, W14_L_MU_LO, COMP_ARENA_BYTES] at h1 h2 hdisj; omega
        · dsimp only [w14PrepULoDesc] at h1 h2; simp only [caPtr, CA_REGSAVE_OFF, COMP_ARENA_BYTES] at h1 h2 hdisj; omega))
  have hkeep150 : ∀ r, r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x24 ∨ r = .x26 ∨ r = .x27 → s150.getReg r = s133.getReg r := fun r hr => by
    have hcs : IsCalleeSaved r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [IsCalleeSaved]
    have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hcs150 r hcs).trans ((hrv149 r hne.1).trans ((hrv148 r).trans ((hrv147 r hne.2.1).trans
      ((hrv144147 r hne.2.2.1 hne.2.1).trans ((hrv141144 r hne.2.2.1 hne.2.1).trans ((hrv139141 r hne.2.1).trans
        ((hrv137139 r hne.2.1).trans ((hrv135137 r hne.2.1).trans ((hrv134 r).trans (hrv133 r hne.2.2.2))))))))))
  -- `150..181`: fill `w14CompRoundMem` descriptor + call `compRoundTri_matrix_spec` (`181 → 182`)
  have hcr_desc_buf := hbuf_ca CA_DESC_CR_OFF 13 (by decide) (by decide) true
  obtain ⟨c151, rc150, hc151, hmc151, hx10_151, hrc150⟩ := step_addi_nat_ex (regions := regs1) (hf 150 (by decide) s150 hp150) hp150 (by decide) ((hkeep150 .x24 (by simp)).trans hx24) (by decide)
  obtain ⟨c152, rc151, hc152, hw_ck, hfr_ck, hrc151⟩ := step_sd_buf_ex (regions := regs1) (hf 151 (by decide) c151 hc151) hc151 hcr_desc_buf (i := 0) (by decide) (by rw [hx10_151, Nat.mul_zero, Nat.add_zero]; rw [caPtr_zero_add, sext12_zero, BitVec.add_zero]; rfl)
  obtain ⟨c154, rc152154, hc154, hw_cLZ, hfr_cLZ, hrc152154⟩ := step_li_sd_ex (regs := regs1) (hf 152 (by decide) c152 hc152) (hf 153 (by decide)) hc152 (by decide) (by decide) hcr_desc_buf (idx := 1) (by decide) rfl (by decide) (by decide) (by rw [hrc151 .x10, hx10_151]; rw [caPtr_zero_add]; rfl)
  obtain ⟨c156, rc154156, hc156, hw_cLr, hfr_cLr, hrc154156⟩ := step_li_sd_ex (regs := regs1) (hf 154 (by decide) c154 hc154) (hf 155 (by decide)) hc154 (by decide) (by decide) hcr_desc_buf (idx := 2) (by decide) rfl (by decide) (by decide) (by rw [hrc152154 .x10 (by decide), hrc151 .x10, hx10_151]; rw [caPtr_zero_add]; rfl)
  obtain ⟨c158, rc156158, hc158, hw_cLh, hfr_cLh, hrc156158⟩ := step_li_sd_ex (regs := regs1) (hf 156 (by decide) c156 hc156) (hf 157 (by decide)) hc156 (by decide) (by decide) hcr_desc_buf (idx := 3) (by decide) rfl (by decide) (by decide) (by rw [hrc154156 .x10 (by decide), hrc152154 .x10 (by decide), hrc151 .x10, hx10_151]; rw [caPtr_zero_add]; rfl)
  obtain ⟨c160, rc158160, hc160, hw_cwh, hfr_cwh, hrc158160⟩ := step_li_sd_ex (regs := regs1) (hf 158 (by decide) c158 hc158) (hf 159 (by decide)) hc158 (by decide) (by decide) hcr_desc_buf (idx := 4) (by decide) rfl (by decide) (by decide) (by rw [hrc156158 .x10 (by decide), hrc154156 .x10 (by decide), hrc152154 .x10 (by decide), hrc151 .x10, hx10_151]; rw [caPtr_zero_add]; rfl)
  obtain ⟨c162, rc160162, hc162, hw_cLl, hfr_cLl, hrc160162⟩ := step_li_sd_ex (regs := regs1) (hf 160 (by decide) c160 hc160) (hf 161 (by decide)) hc160 (by decide) (by decide) hcr_desc_buf (idx := 5) (by decide) rfl (by decide) (by decide) (by rw [hrc158160 .x10 (by decide), hrc156158 .x10 (by decide), hrc154156 .x10 (by decide), hrc152154 .x10 (by decide), hrc151 .x10, hx10_151]; rw [caPtr_zero_add]; rfl)
  obtain ⟨c164, rc162164, hc164, hw_cwl, hfr_cwl, hrc162164⟩ := step_li_sd_ex (regs := regs1) (hf 162 (by decide) c162 hc162) (hf 163 (by decide)) hc162 (by decide) (by decide) hcr_desc_buf (idx := 6) (by decide) rfl (by decide) (by decide) (by rw [hrc160162 .x10 (by decide), hrc158160 .x10 (by decide), hrc156158 .x10 (by decide), hrc154156 .x10 (by decide), hrc152154 .x10 (by decide), hrc151 .x10, hx10_151]; rw [caPtr_zero_add]; rfl)
  obtain ⟨c166, rc164166, hc166, hw_cLa, hfr_cLa, hrc164166⟩ := step_li_sd_ex (regs := regs1) (hf 164 (by decide) c164 hc164) (hf 165 (by decide)) hc164 (by decide) (by decide) hcr_desc_buf (idx := 7) (by decide) rfl (by decide) (by decide) (by rw [hrc162164 .x10 (by decide), hrc160162 .x10 (by decide), hrc158160 .x10 (by decide), hrc156158 .x10 (by decide), hrc154156 .x10 (by decide), hrc152154 .x10 (by decide), hrc151 .x10, hx10_151]; rw [caPtr_zero_add]; rfl)
  have hc166_keep : ∀ r, r = .x8 ∨ r = .x9 ∨ r = .x10 ∨ r = .x18 ∨ r = .x24 ∨ r = .x26 ∨ r = .x27 →
      c166.getReg r = c151.getReg r := fun r hr => by
    have hne : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrc164166 r hne).trans ((hrc162164 r hne).trans ((hrc160162 r hne).trans ((hrc158160 r hne).trans
      ((hrc156158 r hne).trans ((hrc154156 r hne).trans ((hrc152154 r hne).trans (hrc151 r)))))))
  obtain ⟨c169, rc166169, hc169, hw_cd, hfr_cd, hrc166169⟩ := step_lui_add_sd_ex (regs := regs1) (hf 166 (by decide) c166 hc166) (hf 167 (by decide)) (hf 168 (by decide)) hc166 (by decide) (by decide) (by decide) (by decide) (by decide) hcr_desc_buf (idx := 8) (by decide) rfl (by decide) (by decide)
    ((hc166_keep .x24 (by simp)).trans ((hrc150 .x24 (by decide)).trans ((hkeep150 .x24 (by simp)).trans hx24)))
    (by rw [hc166_keep .x10 (by simp), hx10_151]; rw [caPtr_zero_add]; rfl)
  obtain ⟨c172, rc169172, hc172, hw_cTh, hfr_cTh, hrc169172⟩ := step_lui_add_sd_ex (regs := regs1) (hf 169 (by decide) c169 hc169) (hf 170 (by decide)) (hf 171 (by decide)) hc169 (by decide) (by decide) (by decide) (by decide) (by decide) hcr_desc_buf (idx := 9) (by decide) rfl (by decide) (by decide)
    ((hrc166169 .x24 (by decide) (by decide)).trans ((hc166_keep .x24 (by simp)).trans ((hrc150 .x24 (by decide)).trans ((hkeep150 .x24 (by simp)).trans hx24))))
    (by rw [hrc166169 .x10 (by decide) (by decide), hc166_keep .x10 (by simp), hx10_151]; rw [caPtr_zero_add]; rfl)
  obtain ⟨c175, rc172175, hc175, hw_cTl, hfr_cTl, hrc172175⟩ := step_lui_add_sd_ex (regs := regs1) (hf 172 (by decide) c172 hc172) (hf 173 (by decide)) (hf 174 (by decide)) hc172 (by decide) (by decide) (by decide) (by decide) (by decide) hcr_desc_buf (idx := 10) (by decide) rfl (by decide) (by decide)
    ((hrc169172 .x24 (by decide) (by decide)).trans ((hrc166169 .x24 (by decide) (by decide)).trans ((hc166_keep .x24 (by simp)).trans ((hrc150 .x24 (by decide)).trans ((hkeep150 .x24 (by simp)).trans hx24)))))
    (by rw [hrc169172 .x10 (by decide) (by decide), hrc166169 .x10 (by decide) (by decide), hc166_keep .x10 (by simp), hx10_151]; rw [caPtr_zero_add]; rfl)
  obtain ⟨c178, rc175178, hc178, hw_cZ, hfr_cZ, hrc175178⟩ := step_lui_add_sd_ex (regs := regs1) (hf 175 (by decide) c175 hc175) (hf 176 (by decide)) (hf 177 (by decide)) hc175 (by decide) (by decide) (by decide) (by decide) (by decide) hcr_desc_buf (idx := 11) (by decide) rfl (by decide) (by decide)
    ((hrc172175 .x24 (by decide) (by decide)).trans ((hrc169172 .x24 (by decide) (by decide)).trans ((hrc166169 .x24 (by decide) (by decide)).trans ((hc166_keep .x24 (by simp)).trans ((hrc150 .x24 (by decide)).trans ((hkeep150 .x24 (by simp)).trans hx24))))))
    (by rw [hrc172175 .x10 (by decide) (by decide), hrc169172 .x10 (by decide) (by decide), hrc166169 .x10 (by decide) (by decide), hc166_keep .x10 (by simp), hx10_151]; rw [caPtr_zero_add]; rfl)
  obtain ⟨c181, rc178181, hc181, hw_cS, hfr_cS, hrc178181⟩ := step_lui_add_sd_ex (regs := regs1) (hf 178 (by decide) c178 hc178) (hf 179 (by decide)) (hf 180 (by decide)) hc178 (by decide) (by decide) (by decide) (by decide) (by decide) hcr_desc_buf (idx := 12) (by decide) rfl (by decide) (by decide)
    ((hrc175178 .x24 (by decide) (by decide)).trans ((hrc172175 .x24 (by decide) (by decide)).trans ((hrc169172 .x24 (by decide) (by decide)).trans ((hrc166169 .x24 (by decide) (by decide)).trans ((hc166_keep .x24 (by simp)).trans ((hrc150 .x24 (by decide)).trans ((hkeep150 .x24 (by simp)).trans hx24)))))))
    (by rw [hrc175178 .x10 (by decide) (by decide), hrc172175 .x10 (by decide) (by decide), hrc169172 .x10 (by decide) (by decide), hrc166169 .x10 (by decide) (by decide), hc166_keep .x10 (by simp), hx10_151]; rw [caPtr_zero_add]; rfl)
  have hjl181 : pcAt (base + 181) + signExtend21 (relJalOff 3214 1489) = pcAt (w14EntryBase cfg1 + w14OffLib + w14OffModeB + modeBOffCR) := by
    have h1 : base + 181 = w14EntryBase cfg1 + 3214 := by unfold base w14OffDualSvp; omega
    have h2 : w14EntryBase cfg1 + w14OffLib + w14OffModeB + modeBOffCR = w14EntryBase cfg1 + 1489 := by unfold w14OffLib w14OffModeB modeBOffCR; omega
    rw [h1, h2]; exact svp_pcAt_jl (w14EntryBase cfg1) rfl (by decide) (by decide)
  obtain ⟨c182, rc181, hc182, hmc182, hx1_182, hrc181⟩ := step_jal_ex (regions := regs1) (hf 181 (by decide) c181 hc181) hc181 hjl181 (by decide)
  have hmc182_150 : MemOnlyIn s150 c182 (caPtr heap1 CA_DESC_CR_OFF) (caPtr heap1 (CA_DESC_CR_OFF + 104)) := fun addr ha hdisj => by
    have hne : ∀ i < 13, addr ≠ caPtr heap1 CA_DESC_CR_OFF + 8 * i := fun i hi => by unfold caPtr CA_DESC_CR_OFF at hdisj ⊢; omega
    rw [show rdW c182 addr = rdW c181 addr by unfold rdW MachineState.getMem; rw [hmc182],
        hfr_cS addr ha (hne 12 (by decide)), hfr_cZ addr ha (hne 11 (by decide)), hfr_cTl addr ha (hne 10 (by decide)),
        hfr_cTh addr ha (hne 9 (by decide)), hfr_cd addr ha (hne 8 (by decide)), hfr_cLa addr ha (hne 7 (by decide)),
        hfr_cwl addr ha (hne 6 (by decide)), hfr_cLl addr ha (hne 5 (by decide)), hfr_cwh addr ha (hne 4 (by decide)),
        hfr_cLh addr ha (hne 3 (by decide)), hfr_cLr addr ha (hne 2 (by decide)), hfr_cLZ addr ha (hne 1 (by decide)),
        hfr_ck addr ha (hne 0 (by decide))]
    unfold rdW MachineState.getMem; rw [hmc151]
  have hcm_ok : (w14CompRoundMem heap1).Ok regs1 (w6Image cfg1) (w14CompRoundCfg k') := by
    rw [hregs_eq, hheap_eq]; exact w14CompRoundMem_ok hscr_le (by rw [← hheap_eq]; exact hsp_lt) hkQ
  have hcm_desc : (w14CompRoundMem heap1).DescMatches (w14CompRoundCfg k') c182 := by
    unfold CompRoundMem.DescMatches w14CompRoundMem w14CompRoundCfg; dsimp only
    have hl : ∀ i < 13, caPtr heap1 CA_DESC_CR_OFF + 8 * i < 2 ^ 64 := fun i hi =>
      w14A_s2_lt64 hsp_lt (by unfold CA_DESC_CR_OFF COMP_ARENA_BYTES; omega)
    have hc182_eq : ∀ a, rdW c182 a = rdW c181 a := fun _ => by unfold rdW MachineState.getMem; rw [hmc182]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hc182_eq, hfr_cS _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide)), hfr_cZ _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide)),
          hfr_cTl _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide)), hfr_cTh _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide)),
          hfr_cd _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide)), hfr_cLa _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide)),
          hfr_cwl _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide)), hfr_cLl _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide)),
          hfr_cwh _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide)), hfr_cLh _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide)),
          hfr_cLr _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide)), hfr_cLZ _ (hl 0 (by decide)) (ptr_off8_ne0 (by decide))]
      simpa only [Nat.mul_zero, Nat.add_zero, hrc150 .x9 (by decide), hkeep150 .x9 (by simp), hx9] using hw_ck
    · rw [hc182_eq, hfr_cS _ (hl 1 (by decide)) (ptr_off8_ne (by decide)), hfr_cZ _ (hl 1 (by decide)) (ptr_off8_ne (by decide)),
          hfr_cTl _ (hl 1 (by decide)) (ptr_off8_ne (by decide)), hfr_cTh _ (hl 1 (by decide)) (ptr_off8_ne (by decide)),
          hfr_cd _ (hl 1 (by decide)) (ptr_off8_ne (by decide)), hfr_cLa _ (hl 1 (by decide)) (ptr_off8_ne (by decide)),
          hfr_cwl _ (hl 1 (by decide)) (ptr_off8_ne (by decide)), hfr_cLl _ (hl 1 (by decide)) (ptr_off8_ne (by decide)),
          hfr_cwh _ (hl 1 (by decide)) (ptr_off8_ne (by decide)), hfr_cLh _ (hl 1 (by decide)) (ptr_off8_ne (by decide)),
          hfr_cLr _ (hl 1 (by decide)) (ptr_off8_ne (by decide))]; exact hw_cLZ
    · rw [hc182_eq, hfr_cS _ (hl 2 (by decide)) (ptr_off8_ne (by decide)), hfr_cZ _ (hl 2 (by decide)) (ptr_off8_ne (by decide)),
          hfr_cTl _ (hl 2 (by decide)) (ptr_off8_ne (by decide)), hfr_cTh _ (hl 2 (by decide)) (ptr_off8_ne (by decide)),
          hfr_cd _ (hl 2 (by decide)) (ptr_off8_ne (by decide)), hfr_cLa _ (hl 2 (by decide)) (ptr_off8_ne (by decide)),
          hfr_cwl _ (hl 2 (by decide)) (ptr_off8_ne (by decide)), hfr_cLl _ (hl 2 (by decide)) (ptr_off8_ne (by decide)),
          hfr_cwh _ (hl 2 (by decide)) (ptr_off8_ne (by decide)), hfr_cLh _ (hl 2 (by decide)) (ptr_off8_ne (by decide))]; exact hw_cLr
    · rw [hc182_eq, hfr_cS _ (hl 3 (by decide)) (ptr_off8_ne (by decide)), hfr_cZ _ (hl 3 (by decide)) (ptr_off8_ne (by decide)),
          hfr_cTl _ (hl 3 (by decide)) (ptr_off8_ne (by decide)), hfr_cTh _ (hl 3 (by decide)) (ptr_off8_ne (by decide)),
          hfr_cd _ (hl 3 (by decide)) (ptr_off8_ne (by decide)), hfr_cLa _ (hl 3 (by decide)) (ptr_off8_ne (by decide)),
          hfr_cwl _ (hl 3 (by decide)) (ptr_off8_ne (by decide)), hfr_cLl _ (hl 3 (by decide)) (ptr_off8_ne (by decide)),
          hfr_cwh _ (hl 3 (by decide)) (ptr_off8_ne (by decide))]; exact hw_cLh
    · rw [hc182_eq, hfr_cS _ (hl 4 (by decide)) (ptr_off8_ne (by decide)), hfr_cZ _ (hl 4 (by decide)) (ptr_off8_ne (by decide)),
          hfr_cTl _ (hl 4 (by decide)) (ptr_off8_ne (by decide)), hfr_cTh _ (hl 4 (by decide)) (ptr_off8_ne (by decide)),
          hfr_cd _ (hl 4 (by decide)) (ptr_off8_ne (by decide)), hfr_cLa _ (hl 4 (by decide)) (ptr_off8_ne (by decide)),
          hfr_cwl _ (hl 4 (by decide)) (ptr_off8_ne (by decide)), hfr_cLl _ (hl 4 (by decide)) (ptr_off8_ne (by decide))]; exact hw_cwh
    · rw [hc182_eq, hfr_cS _ (hl 5 (by decide)) (ptr_off8_ne (by decide)), hfr_cZ _ (hl 5 (by decide)) (ptr_off8_ne (by decide)),
          hfr_cTl _ (hl 5 (by decide)) (ptr_off8_ne (by decide)), hfr_cTh _ (hl 5 (by decide)) (ptr_off8_ne (by decide)),
          hfr_cd _ (hl 5 (by decide)) (ptr_off8_ne (by decide)), hfr_cLa _ (hl 5 (by decide)) (ptr_off8_ne (by decide)),
          hfr_cwl _ (hl 5 (by decide)) (ptr_off8_ne (by decide))]; exact hw_cLl
    · rw [hc182_eq, hfr_cS _ (hl 6 (by decide)) (ptr_off8_ne (by decide)), hfr_cZ _ (hl 6 (by decide)) (ptr_off8_ne (by decide)),
          hfr_cTl _ (hl 6 (by decide)) (ptr_off8_ne (by decide)), hfr_cTh _ (hl 6 (by decide)) (ptr_off8_ne (by decide)),
          hfr_cd _ (hl 6 (by decide)) (ptr_off8_ne (by decide)), hfr_cLa _ (hl 6 (by decide)) (ptr_off8_ne (by decide))]; exact hw_cwl
    · rw [hc182_eq, hfr_cS _ (hl 7 (by decide)) (ptr_off8_ne (by decide)), hfr_cZ _ (hl 7 (by decide)) (ptr_off8_ne (by decide)),
          hfr_cTl _ (hl 7 (by decide)) (ptr_off8_ne (by decide)), hfr_cTh _ (hl 7 (by decide)) (ptr_off8_ne (by decide)),
          hfr_cd _ (hl 7 (by decide)) (ptr_off8_ne (by decide))]; exact hw_cLa
    · rw [hc182_eq, hfr_cS _ (hl 8 (by decide)) (ptr_off8_ne (by decide)), hfr_cZ _ (hl 8 (by decide)) (ptr_off8_ne (by decide)),
          hfr_cTl _ (hl 8 (by decide)) (ptr_off8_ne (by decide)), hfr_cTh _ (hl 8 (by decide)) (ptr_off8_ne (by decide)), hw_cd]
      exact caPtr_add_eq (by unfold CA_D_TILDE_OFF; decide)
    · rw [hc182_eq, hfr_cS _ (hl 9 (by decide)) (ptr_off8_ne (by decide)), hfr_cZ _ (hl 9 (by decide)) (ptr_off8_ne (by decide)),
          hfr_cTl _ (hl 9 (by decide)) (ptr_off8_ne (by decide)), hw_cTh]
      exact caPtr_add_eq (by unfold CA_T_HAT_OFF; decide)
    · rw [hc182_eq, hfr_cS _ (hl 10 (by decide)) (ptr_off8_ne (by decide)), hfr_cZ _ (hl 10 (by decide)) (ptr_off8_ne (by decide)), hw_cTl]
      exact caPtr_add_eq (by unfold CA_T_LO_OFF; decide)
    · rw [hc182_eq, hfr_cS _ (hl 11 (by decide)) (ptr_off8_ne (by decide)), hw_cZ]
      exact caPtr_add_eq (by unfold CA_Z_PRIME_OFF; decide)
    · rw [hc182_eq, hw_cS]; exact caPtr_add_eq (by unfold CA_COMP_SCR_OFF; decide)
  -- Memory stability of `d_tilde`, `T_hat`, `T_lo` at `c182`
  have hd_c182 : ∀ i < k', getS c182 ((w14CompRoundMem heap1).dEntry (w14CompRoundCfg k') i) 3 =
      getS s133 ((w14ScaleMem heap1 s_trim d_min_idx).outEntry (w14ScaleCfg k') i) 3 := fun i hi =>
    getS_congr_ptr fun l hl => by
      have hlt : (w14CompRoundMem heap1).dEntry (w14CompRoundCfg k') i + 8 * l < 2 ^ 64 :=
        w14A_s2_lt64' hsp_lt (by dsimp only [CompRoundCfg.L_u0, w14CompRoundCfg]; unfold W14_L_Z W14_L_RES CA_D_TILDE_OFF COMP_ARENA_BYTES; omega)
      rw [hmc182_150.rdW_eq hlt (Or.inr (by simp only [CompRoundMem.dEntry, w14CompRoundMem, caPtr, CA_D_TILDE_OFF, CA_DESC_CR_OFF]; omega)),
          hm150_pl.rdW_eq hlt (fun hm => by
            rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              (dsimp only [w14PrepULoDesc, CompRoundMem.dEntry, w14CompRoundMem, w14CompRoundCfg, CompRoundCfg.L_u0] at h1 h2;
               simp only [caPtr, CA_D_TILDE_OFF, CA_T_LO_OFF, CA_REGSAVE_OFF, W14_L_Z, W14_L_RES] at h1 h2; omega)),
          hmv150_133.rdW_eq hlt (Or.inr (by simp only [CompRoundMem.dEntry, w14CompRoundMem, caPtr, CA_D_TILDE_OFF, CA_DESC_PREPLO_OFF]; omega))]
      rfl
  have hTh_c182 : ∀ i j, i < k' → j < k' → i < j →
      getS c182 ((w14CompRoundMem heap1).uHiEntry (w14CompRoundCfg k') i j) W14_L_INV =
        getS s87 ((w14WtuMem heap1).tEntry (w14WtuCfg k') i j) W14_L_INV := fun i j hi hj hij => by
    have h1 : getS c182 ((w14CompRoundMem heap1).uHiEntry (w14CompRoundCfg k') i j) W14_L_INV =
        getS v150 (caPtr heap1 CA_T_HAT_OFF + 8 * ((i * k' + j) * W14_L_INV)) W14_L_INV :=
      getS_congr_ptr fun l hl => by
        have h6 : (i * k' + j) * W14_L_INV + l < 64 * 64 * 6 := by
          have := w14_idx_bnd (i := i) (j := j) (k' := k') hi hj hq64' hl
          unfold W14_L_INV at this ⊢; omega
        have hlt : (w14CompRoundMem heap1).uHiEntry (w14CompRoundCfg k') i j + 8 * l < 2 ^ 64 :=
          w14A_s2_lt64' hsp_lt (by dsimp only [w14CompRoundCfg]; unfold W14_L_INV at h6 ⊢; unfold CA_T_HAT_OFF COMP_ARENA_BYTES; omega)
        rw [hmc182_150.rdW_eq hlt (Or.inr (by simp only [CompRoundMem.uHiEntry, w14CompRoundMem, caPtr, CA_T_HAT_OFF, CA_DESC_CR_OFF]; omega)),
            hm150_pl.rdW_eq hlt (fun hm => by
              rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                (dsimp only [w14PrepULoDesc, CompRoundMem.uHiEntry, w14CompRoundMem] at h1 h2;
                 have : k' * k' ≤ 64 * 64 := Nat.mul_le_mul hq64' hq64'
                 simp only [caPtr, CA_T_HAT_OFF, CA_T_LO_OFF, CA_REGSAVE_OFF, W14_L_MU_LO] at h1 h2; omega))]
        rfl
    exact h1.trans (hT_v150 i j hi hj hij)
  have hTl_c182 : ∀ i j, i < k' → j < k' → i < j →
      getS c182 ((w14CompRoundMem heap1).uLoEntry (w14CompRoundCfg k') i j) W14_L_MU_LO =
        roundShiftWords (getS c182 ((w14CompRoundMem heap1).uHiEntry (w14CompRoundCfg k') i j) W14_L_INV) 4 := fun i j hi hj hij => by
    have h1 : getS c182 ((w14CompRoundMem heap1).uLoEntry (w14CompRoundCfg k') i j) W14_L_MU_LO =
        getS s150 ((w14PrepULoDesc heap1 k').u_lo_ptr + 8 * ((i * k' + j) * W14_L_MU_LO)) W14_L_MU_LO :=
      getS_congr_ptr fun l hl => hmc182_150.rdW_eq (by
        have h2 : (i * k' + j) * W14_L_MU_LO + l < 64 * 64 * 2 := by
          have := w14_idx_bnd (i := i) (j := j) (k' := k') hi hj hq64' hl
          unfold W14_L_MU_LO at this hl ⊢; omega
        exact w14A_s2_lt64' hsp_lt (by dsimp only [w14CompRoundCfg]; unfold W14_L_MU_LO at h2 ⊢; unfold CA_T_LO_OFF COMP_ARENA_BYTES; omega))
        (Or.inr (by simp only [CompRoundMem.uLoEntry, w14CompRoundMem, caPtr, CA_T_LO_OFF, CA_DESC_CR_OFF]; omega))
    rw [h1, hTh_c182 i j hi hj hij]
    exact (hTlo_eq i hi j hj hij).trans (congrArg (fun z => roundShiftWords z 4) (hT_v150 i j hi hj hij))
  -- Spread bound (`≤ 2^32`)
  have hspread : ∀ i j : Fin k', (r_rev i) ^ 2 / (r_rev j) ^ 2 ≤ (2 : ℝ) ^ (32 : Nat) := fun i j => by
    have hsq_eq : ∀ u : Fin k', (r_rev u) ^ 2 = caBSq st0 pos (q - 1 - u.val) := fun u =>
      Real.sq_sqrt (lt_of_lt_of_le (by positivity) (hfloor (q - 1 - u.val) (by omega))).le
    rw [hsq_eq i, hsq_eq j]
    have hsp := strim_spread_le (j := q) (s_trim := s_trim) (r_sq := fun u => caBSq st0 pos u)
      (D_fp := fun u => (getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr u) W14_L_D : ℝ) / (2 : ℝ) ^ (320 : Nat))
      (q2 := 100 / 74) (ε := (2 : ℝ) ^ (-76 : Int)) (by omega) hs_lt (by norm_num) (by positivity) (by norm_num)
      (fun u hu => lt_of_lt_of_le (by positivity) (hfloor u hu)) hlll
      (fun u hu => (hD_rel_all u hu).2)
      (by
        have h1 : (getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr (q - 1)) W14_L_D : ℝ) ≤
            2 * (getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr s_trim) W14_L_D : ℝ) := by exact_mod_cast hstrim_ge87
        have hdiv := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (320 : Nat))
        rw [mul_div_assoc] at hdiv; exact hdiv)
      (q - 1 - i.val) (q - 1 - j.val) (by omega) (by omega) (by omega) (by omega)
    have hpow : ((100 : ℝ) / 74) ^ (q - 1 - s_trim) ≤ (2 : ℝ) ^ (30 : Nat) := by
      have h23 : ((100 : ℝ) / 74) ^ 23 ≤ (2 : ℝ) ^ 10 := by norm_num
      calc ((100 : ℝ) / 74) ^ (q - 1 - s_trim) ≤ ((100 : ℝ) / 74) ^ (69 : Nat) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
        _ = (((100 : ℝ) / 74) ^ 23) ^ 3 := by rw [← pow_mul]
        _ ≤ ((2 : ℝ) ^ (10 : Nat)) ^ 3 := pow_le_pow_left₀ (by positivity) h23 3
        _ = (2 : ℝ) ^ (30 : Nat) := by norm_num
    have hconst : (2 * (1 + (2 : ℝ) ^ (-76 : Int)) / (1 - (2 : ℝ) ^ (-76 : Int))) * (2 : ℝ) ^ (30 : Nat) ≤ (2 : ℝ) ^ (32 : Nat) := by norm_num
    exact hsp.trans ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans hconst)
  have hd_scale_i : ∀ i : Fin k',
      let d_real_i := (getS c182 ((w14CompRoundMem heap1).dEntry (w14CompRoundCfg k') i.val) 3 : ℝ) / (2 : ℝ) ^ (128 : Nat)
      let d_id_i := ((W14_H_MAG : Nat) : ℝ) * Real.sqrt ((getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr (s_trim + d_min_idx)) W14_L_D : ℝ) /
          (getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr (q - 1 - i.val)) W14_L_D : ℝ))
      d_real_i ≤ d_id_i ∧
      |d_real_i / d_id_i - 1| ≤ Real.sqrt ((getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr (q - 1 - i.val)) W14_L_D : ℝ) /
          (getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr (s_trim + d_min_idx)) W14_L_D : ℝ)) / (2 : ℝ) ^ (128 : Nat) := fun i => by
    dsimp only; rw [hd_c182 i.val i.isLt]; exact hscale_err i
  have hd_pos_c182 : ∀ i : Fin k', 0 < getS c182 ((w14CompRoundMem heap1).dEntry (w14CompRoundCfg k') i.val) 3 ∧
      getS c182 ((w14CompRoundMem heap1).dEntry (w14CompRoundCfg k') i.val) 3 ≤ (W14_H_MAG : Int) * 2 ^ 128 := fun i => by
    obtain ⟨hs1, hs2⟩ := hd_scale_i i
    have hDi_pos := (hD_rel_all (q - 1 - i.val) (by omega)).1
    have hdmin_pos := (hD_rel_all (s_trim + d_min_idx) (by omega)).1
    have hratio : (getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr (q - 1 - i.val)) W14_L_D : ℝ) /
        (getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr (s_trim + d_min_idx)) W14_L_D : ℝ) ≤ (2 : ℝ) ^ (33 : Nat) := by
      have h1 := (hD_rel_all (q - 1 - i.val) (by omega)).2.2
      have h2 := (hD_rel_all (s_trim + d_min_idx) (by omega)).2.1
      have hsp := hspread i ⟨k' - 1 - d_min_idx, by omega⟩
      have hsq_eq : ∀ u : Fin k', (r_rev u) ^ 2 = caBSq st0 pos (q - 1 - u.val) := fun u =>
        Real.sq_sqrt (lt_of_lt_of_le (by positivity) (hfloor (q - 1 - u.val) (by omega))).le
      rw [hsq_eq i, hsq_eq ⟨k' - 1 - d_min_idx, by omega⟩, show q - 1 - (k' - 1 - d_min_idx) = s_trim + d_min_idx by omega] at hsp
      have hr0_pos : 0 < caBSq st0 pos (s_trim + d_min_idx) := lt_of_lt_of_le (by positivity) (hfloor _ (by omega))
      exact w14A_s2_ratio (Nat.cast_pos.mpr hdmin_pos) hr0_pos h1 h2 hsp
    exact w14A_s2_dpos (by unfold W14_H_MAG; norm_num) hDi_pos hdmin_pos (hdmin_min i) hratio hs1 hs2
  have hcr_fit : CompRoundFit (w14CompRoundCfg k')
      (fun i => getS c182 ((w14CompRoundMem heap1).dEntry (w14CompRoundCfg k') i) 3)
      (fun i j => getS c182 ((w14CompRoundMem heap1).uHiEntry (w14CompRoundCfg k') i j) W14_L_INV)
      (fun i j => getS c182 ((w14CompRoundMem heap1).uLoEntry (w14CompRoundCfg k') i j) W14_L_MU_LO) :=
    w14_compRoundFit_of_bounds hq64'
      (fun i hi => ⟨(hd_pos_c182 ⟨i, hi⟩).1.le, (hd_pos_c182 ⟨i, hi⟩).2⟩)
      (fun i hi j hj hij => by rw [hTh_c182 i j hi hj hij]; exact hT_abs_87 i j hi hj hij)
      (fun i hi j hj hij => hTl_c182 i j hi hj hij)
  have hT_eq_hi : ∀ i j : Fin k', i < j → T_hat i j =
      (getS c182 ((w14CompRoundMem heap1).uHiEntry (w14CompRoundCfg k') i.val j.val) W14_L_INV : ℝ) / (2 : ℝ) ^ (64 * W14_W_INV) := fun i j hij => by
    have hij' : i.val < j.val := hij
    have h1 := hTh_c182 i.val j.val i.isLt j.isLt hij'
    have h2 : T_hat i j = (getS s87 ((w14WtuMem heap1).tEntry (w14WtuCfg k') i.val j.val) W14_L_INV : ℝ) / (2 : ℝ) ^ (64 * W14_W_INV) := by
      simp only [T_hat, Matrix.of_apply, if_pos hij'.le]
    rw [h2, ← h1]
  obtain ⟨s182, rCR, hp182, hcs182, hm182_cr, hZ'_tri, hF_tri, hF_bd, hE_strict, hE_bd⟩ :=
    compRoundTri_matrix_spec hslLib.modeB.slCR (w14CompRoundCfg_valid (by omega) hkQ) hcm_ok hcm_desc
      (by simp only [w14EntryBase, LBL_w6_entry, w14OffLib, w14OffModeB, modeBOffCR, compRoundTriCode_length, Compressor.Dual.ModeBBases.fromBundle]; omega)
      (by unfold base w14EntryBase LBL_w6_entry w14OffDualSvp; omega)
      hc182 hx1_182
      (by rw [hrc181 .x10 (by decide), hrc178181 .x10 (by decide) (by decide), hrc175178 .x10 (by decide) (by decide),
              hrc172175 .x10 (by decide) (by decide), hrc169172 .x10 (by decide) (by decide), hrc166169 .x10 (by decide) (by decide),
              hc166_keep .x10 (by simp), hx10_151]; unfold w14CompRoundMem caPtr CA_DESC_CR_OFF; rfl)
      hcr_fit (fun i => (hd_pos_c182 i).1) T_hat hTtri hTdiag
      (fun i j hij => hT_eq_hi i j hij)
  have hm182_ca : MemOnlyIn s133 s182 (caPtr heap1 0) (caPtr heap1 COMP_ARENA_BYTES) :=
    (hm150_ca.trans (hmc182_150.mono (by unfold caPtr CA_DESC_CR_OFF; omega) (by unfold caPtr CA_DESC_CR_OFF COMP_ARENA_BYTES; omega))).trans
      (fun addr ha hdisj => hm182_cr.rdW_eq ha (fun hm => by
        rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · dsimp only [w14CompRoundMem, w14CompRoundCfg] at h1 h2; have : k' * k' ≤ 64 * 64 := Nat.mul_le_mul hq64' hq64'
          simp only [caPtr, CA_Z_PRIME_OFF, W14_L_Z, COMP_ARENA_BYTES] at h1 h2 hdisj; omega
        · dsimp only [w14CompRoundMem] at h1 h2
          have hscr : (w14CompRoundCfg k').scratchWords ≤ 512 := w14CompRoundCfg_scratchWords_le hkQ
          simp only [caPtr, CA_COMP_SCR_OFF, COMP_ARENA_BYTES] at h1 h2 hdisj; omega))
  have hkeep182 : ∀ r, r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x24 ∨ r = .x26 ∨ r = .x27 → s182.getReg r = s133.getReg r := fun r hr => by
    have hcs : IsCalleeSaved r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [IsCalleeSaved]
    have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hcs182 r hcs).trans ((hrc181 r hne.1).trans ((hrc178181 r hne.2.2.1 hne.2.1).trans ((hrc175178 r hne.2.2.1 hne.2.1).trans
      ((hrc172175 r hne.2.2.1 hne.2.1).trans ((hrc169172 r hne.2.2.1 hne.2.1).trans ((hrc166169 r hne.2.2.1 hne.2.1).trans
        ((hc166_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> simp)).trans ((hrc150 r hne.2.2.2).trans (hkeep150 r hr)))))))))
  have hU_s182 : ∀ idx < halfWordsFor (colUpperCount k'),
      rdW s182 (caPtr heap1 CA_U_H16_OFF + 8 * idx) = rdW s133 (caPtr heap1 CA_U_H16_OFF + 8 * idx) := fun idx hidx => by
    have hhw := w14A_halfWordsFor_colUpper_le hkQ
    have hlt : caPtr heap1 CA_U_H16_OFF + 8 * idx < 2 ^ 64 :=
      w14A_s2_lt64 hsp_lt (by unfold CA_U_H16_OFF COMP_ARENA_BYTES; omega)
    rw [hm182_cr.rdW_eq hlt (fun hm => by
          rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            (dsimp only [w14CompRoundMem] at h1 h2; simp only [caPtr, CA_U_H16_OFF, CA_Z_PRIME_OFF, CA_COMP_SCR_OFF] at h1; omega)),
        hmc182_150.rdW_eq hlt (Or.inr (by unfold caPtr CA_U_H16_OFF CA_DESC_CR_OFF; omega)),
        hm150_pl.rdW_eq hlt (fun hm => by
          rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            (dsimp only [w14PrepULoDesc] at h1 h2; simp only [caPtr, CA_U_H16_OFF, CA_T_LO_OFF, CA_REGSAVE_OFF] at h1 h2; omega)),
        hmv150_133.rdW_eq hlt (Or.inr (by unfold caPtr CA_U_H16_OFF CA_DESC_PREPLO_OFF; omega))]
  have r_pre5 : GuardedRuns regs1 (w6Image cfg1) s133 v150 17 17 :=
    ((((((((rv133.thenDo rv134).thenDo rv135137).thenDo rv137139).thenDo rv139141).thenDo rv141144).thenDo rv144147).thenDo rv147).thenDo rv148).thenDo rv149
  have r_pre6 : GuardedRuns regs1 (w6Image cfg1) s150 c182 32 32 :=
    (((((((((((((rc150.thenDo rc151).thenDo rc152154).thenDo rc154156).thenDo rc156158).thenDo rc158160).thenDo rc160162).thenDo rc162164).thenDo rc164166).thenDo rc166169).thenDo rc169172).thenDo rc172175).thenDo rc175178).thenDo rc178181).thenDo rc181
  have r2c : GuardedRunsLe regs1 (w6Image cfg1) s133 s182 (17 + prepULoCyc k' W14_L_MU_LO + 32 + compRoundTotalCyc (w14CompRoundCfg k')) (17 + prepULoCyc k' W14_L_MU_LO + 32 + compRoundTotalCyc (w14CompRoundCfg k')) :=
    (((GuardedRunsLe.of_exact r_pre5).thenDo rPL).thenDo (GuardedRunsLe.of_exact r_pre6)).thenDo rCR
  exact ⟨s182, c182, r2c.mono (by omega) (by omega), hp182,
    (hkeep182 .x8 (by simp)).trans hx8, (hkeep182 .x9 (by simp)).trans hx9,
    (hkeep182 .x18 (by simp)).trans hx18, (hkeep182 .x24 (by simp)).trans hx24,
    (hkeep182 .x26 (by simp)).trans hx26, (hkeep182 .x27 (by simp)).trans hx27,
    hm182_ca, hU_s182, hspread, hd_scale_i, hd_pos_c182, hT_eq_hi, hTl_c182,
    hZ'_tri, hF_tri, hF_bd, hE_strict, hE_bd⟩

/-- Stage 2d (`182..189` → `190`): `formatYukonInput`. -/
private theorem w14_dual_svp_stage2d_at {maxDim S a b p k q s_trim : Nat} {cfg1 : W6Config}
    {s182 : State}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hq64 : q ≤ 64) (hs_lt : s_trim < q) (hk2 : 2 ≤ q - s_trim)
    (hslSvp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualSvp) (w14DualSvpModeBCode (w14EntryBase cfg1)))
    (hslLib : W14LibSlices (w6Image cfg1) (w14EntryBase cfg1 + w14OffLib))
    (hp182 : s182.pc = pcAt (w14EntryBase cfg1 + w14OffDualSvp + 182))
    (hx8 : s182.getReg .x8 = BitVec.ofNat 64 s_trim)
    (hx9 : s182.getReg .x9 = BitVec.ofNat 64 (q - s_trim))
    (hx18 : s182.getReg .x18 = BitVec.ofNat 64 q)
    (hx24 : s182.getReg .x24 = BitVec.ofNat 64 (caPtr (w6Heap cfg1 p k a b) 0))
    (hx26 : s182.getReg .x26 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx27 : s182.getReg .x27 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hZ'_tri : (Matrix.of fun (i j : Fin (q - s_trim)) =>
      getS s182 ((w14CompRoundMem (w6Heap cfg1 p k a b)).zEntry (w14CompRoundCfg (q - s_trim)) i.val j.val) 1 : IntMat (q - s_trim)).IsUpperTriangular) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    let base := w14EntryBase cfg1 + w14OffDualSvp
    let k' := q - s_trim
    ∃ sf : State,
      GuardedRunsLe regs1 (w6Image cfg1) s182 sf
        (8 + formatYukonInputCyc k' 1 1) (8 + formatYukonInputCyc k' 1 1) ∧
      sf.pc = pcAt (base + 190) ∧
      sf.getReg .x8 = BitVec.ofNat 64 s_trim ∧
      sf.getReg .x9 = BitVec.ofNat 64 k' ∧
      sf.getReg .x18 = BitVec.ofNat 64 q ∧
      sf.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) ∧
      sf.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      sf.getReg .x27 = BitVec.ofNat 64 heap1 ∧
      MemOnlyIn s182 sf (caPtr heap1 0) (caPtr heap1 COMP_ARENA_BYTES) ∧
      (Matrix.of fun (i j : Fin k') => getS sf ((w14CompRoundMem heap1).zEntry (w14CompRoundCfg k') i.val j.val) 1 : IntMat k') =
        (Matrix.of fun i j => getS s182 ((w14CompRoundMem heap1).zEntry (w14CompRoundCfg k') i.val j.val) 1) ∧
      (∀ idx < halfWordsFor (colUpperCount k'),
        rdW sf (caPtr heap1 CA_U_H16_OFF + 8 * idx) = rdW s182 (caPtr heap1 CA_U_H16_OFF + 8 * idx)) ∧
      (∀ i j : Fin k', getS sf (yukonOutEntry (caPtr heap1 CA_YUKON_IN_OFF) k' 1 i.val j.val) 1 =
        getS s182 ((w14CompRoundMem heap1).zEntry (w14CompRoundCfg k') i.val j.val) 1) := by
  intro heap1 regs1 base k'
  change s182.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) at hx24
  change s182.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) at hx26
  change s182.getReg .x27 = BitVec.ofNat 64 heap1 at hx27
  have hsp_lt := hw.w14_space_lt hkp hp
  have hbeta180 : cfg1.beta ≤ 180 := hw.hs1.cfg_valid.2.2.2.2.2.2.1
  have hkQ : k' ≤ W14_MAX_Q := by unfold W14_MAX_Q; omega
  have hq64' : k' ≤ 64 := by omega
  have hf : ∀ idx (hi : idx < 216) (st : State), st.pc = pcAt (base + idx) →
      fetch (w6Image cfg1) st = some ((w14DualSvpModeBCode 0)[idx]'(by rw [w14DualSvpModeBCode_length]; omega)) :=
    w14A_s2_fetch hslSvp
  have hbuf_ca : ∀ off words (hal : off % 8 = 0) (hle : off + 8 * words ≤ COMP_ARENA_BYTES) (w : Bool),
      BufOk regs1 (w6Image cfg1) (caPtr heap1 off) words w :=
    w14A_s2_buf_ca hw hkp hp
  obtain ⟨y184, ry182184, hy184, hmy184, hx10_184, hry182184⟩ := step_lui_add_ex (regs := regs1) (hf 182 (by decide) s182 hp182) (hf 183 (by decide)) hp182 (by decide) (by decide) (by decide) hx24 (by decide)
  obtain ⟨y186, ry184186, hy186, hmy186, hx11_186, hry184186⟩ := step_lui_add_ex (regs := regs1) (hf 184 (by decide) y184 hy184) (hf 185 (by decide)) hy184 (by decide) (by decide) (by decide) ((hry182184 .x24 (by decide) (by decide)).trans hx24) (by decide)
  obtain ⟨y187, ry186, hy187, hmy187, hx12_187, hry186⟩ := step_mv_ex (regions := regs1) (hf 186 (by decide) y186 hy186) hy186 (by decide)
  obtain ⟨y188, ry187, hy188, hmy188, hx13_188, hry187⟩ := step_li12_ex (regions := regs1) (hf 187 (by decide) y187 hy187) hy187 (by decide)
  obtain ⟨y189, ry188, hy189, hmy189, hx14_189, hry188⟩ := step_li12_ex (regions := regs1) (hf 188 (by decide) y188 hy188) hy188 (by decide)
  have hjl189 : pcAt (base + 189) + signExtend21 (relJalOff 3222 540) = pcAt (w14EntryBase cfg1 + w14OffLib + w14OffYukonFmt) := by
    have h1 : base + 189 = w14EntryBase cfg1 + 3222 := by unfold base w14OffDualSvp; omega
    have h2 : w14EntryBase cfg1 + w14OffLib + w14OffYukonFmt = w14EntryBase cfg1 + 540 := by unfold w14OffLib w14OffYukonFmt; omega
    rw [h1, h2]; exact svp_pcAt_jl (w14EntryBase cfg1) rfl (by decide) (by decide)
  obtain ⟨y190, ry189, hy190, hmy190, hx1_190, hry189⟩ := step_jal_ex (regions := regs1) (hf 189 (by decide) y189 hy189) hy189 hjl189 (by decide)
  have hmy190_182 : y190.mem = s182.mem := hmy190.trans (hmy189.trans (hmy188.trans (hmy187.trans (hmy186.trans hmy184))))
  have hout_buf : BufOk regs1 (w6Image cfg1) (caPtr heap1 CA_YUKON_IN_OFF) (1 + k' * k' * 1) true :=
    hbuf_ca CA_YUKON_IN_OFF (1 + k' * k' * 1) (by decide)
      (by have : k' * k' ≤ 64 * 64 := Nat.mul_le_mul hq64' hq64'; unfold CA_YUKON_IN_OFF COMP_ARENA_BYTES; omega) true
  have hz_buf : BufOk regs1 (w6Image cfg1) (caPtr heap1 CA_Z_PRIME_OFF) (k' * k' * 1) false :=
    hbuf_ca CA_Z_PRIME_OFF (k' * k' * 1) (by decide)
      (by have : k' * k' ≤ 64 * 64 := Nat.mul_le_mul hq64' hq64'; unfold CA_Z_PRIME_OFF COMP_ARENA_BYTES; omega) false
  have hret190_al : (pcAt (base + 190)).toNat % 4 = 0 := by
    unfold pcAt; rw [bv64_toNat_eq (by unfold base w14EntryBase LBL_w6_entry w14OffDualSvp; omega)]; omega
  obtain ⟨sf, rYuk, hpf, _, hcsf, hmf_y, _, hmat_f⟩ :=
    formatYukonInput_spec hslLib.slYukonFmt hout_buf hz_buf
      (Or.inr (by have : k' * k' ≤ 64 * 64 := Nat.mul_le_mul hq64' hq64'; unfold caPtr CA_Z_PRIME_OFF CA_YUKON_IN_OFF; omega))
      (by omega) (by decide) (by decide) (by decide) hy190 hx1_190 hret190_al
      (by rw [hry189 .x10 (by decide), hry188 .x10 (by decide), hry187 .x10 (by decide), hry186 .x10 (by decide), hry184186 .x10 (by decide) (by decide), hx10_184]; exact caPtr_add_eq (by unfold CA_YUKON_IN_OFF; decide))
      (by rw [hry189 .x11 (by decide), hry188 .x11 (by decide), hry187 .x11 (by decide), hry186 .x11 (by decide), hx11_186]; exact caPtr_add_eq (by unfold CA_Z_PRIME_OFF; decide))
      (by rw [hry189 .x12 (by decide), hry188 .x12 (by decide), hry187 .x12 (by decide), hx12_187, hry184186 .x9 (by decide) (by decide), hry182184 .x9 (by decide) (by decide), hx9])
      (by rw [hry189 .x13 (by decide), hry188 .x13 (by decide), hx13_188]; decide)
      (by rw [hry189 .x14 (by decide), hx14_189]; decide)
  have hmf_ca : MemOnlyIn s182 sf (caPtr heap1 0) (caPtr heap1 COMP_ARENA_BYTES) :=
    (MemOnlyIn.of_mem_eq hmy190_182 _ _).trans
      (hmf_y.mono (by unfold caPtr CA_YUKON_IN_OFF; omega)
        (by have : k' * k' ≤ 64 * 64 := Nat.mul_le_mul hq64' hq64'; unfold caPtr CA_YUKON_IN_OFF COMP_ARENA_BYTES; omega))
  have hkeep_f : ∀ r, r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x24 ∨ r = .x26 ∨ r = .x27 → sf.getReg r = s182.getReg r := fun r hr => by
    have hcs : IsFullCalleeSaved r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (right; simp [IsCalleeSaved])
    have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hcsf r hcs).trans ((hry189 r hne.1).trans ((hry188 r hne.2.2.2.2.2.2).trans ((hry187 r hne.2.2.2.2.2.1).trans
      ((hry186 r hne.2.2.2.2.1).trans ((hry184186 r hne.2.1 hne.2.2.2.1).trans (hry182184 r hne.2.1 hne.2.2.1))))))
  have hZ'_eq_f : (Matrix.of fun (i j : Fin k') => getS sf ((w14CompRoundMem heap1).zEntry (w14CompRoundCfg k') i.val j.val) 1 : IntMat k') =
      Matrix.of fun i j => getS s182 ((w14CompRoundMem heap1).zEntry (w14CompRoundCfg k') i.val j.val) 1 := by
    ext i j; dsimp only [Matrix.of_apply]
    refine getS_congr fun l hl => ?_
    have hb : (i.val * k' + j.val) * 1 + l < 64 * 64 := by
      have := w14_idx_bnd (i := i.val) (j := j.val) (k' := k') (L := 1) i.isLt j.isLt hq64' hl; omega
    have hlt : caPtr heap1 CA_Z_PRIME_OFF + 8 * ((i.val * k' + j.val) * 1) + 8 * l < 2 ^ 64 :=
      w14A_s2_lt64' hsp_lt (by unfold CA_Z_PRIME_OFF COMP_ARENA_BYTES; omega)
    exact (hmf_y.rdW_eq hlt (Or.inl (by unfold caPtr CA_Z_PRIME_OFF CA_YUKON_IN_OFF; omega))).trans
      (by unfold rdW MachineState.getMem; rw [hmy190_182]; rfl)
  have hU_sf : ∀ idx < halfWordsFor (colUpperCount k'),
      rdW sf (caPtr heap1 CA_U_H16_OFF + 8 * idx) = rdW s182 (caPtr heap1 CA_U_H16_OFF + 8 * idx) := fun idx hidx => by
    have hhw := w14A_halfWordsFor_colUpper_le hkQ
    have hlt : caPtr heap1 CA_U_H16_OFF + 8 * idx < 2 ^ 64 :=
      w14A_s2_lt64 hsp_lt (by unfold CA_U_H16_OFF COMP_ARENA_BYTES; omega)
    rw [hmf_y.rdW_eq hlt (Or.inl (by unfold caPtr CA_U_H16_OFF CA_YUKON_IN_OFF; omega))]
    unfold rdW MachineState.getMem; rw [hmy190_182]
  have r_pre7 : GuardedRuns regs1 (w6Image cfg1) s182 y190 8 8 :=
    ((((ry182184.thenDo ry184186).thenDo ry186).thenDo ry187).thenDo ry188).thenDo ry189
  exact ⟨sf, (GuardedRunsLe.of_exact r_pre7).thenDo rYuk, hpf,
    (hkeep_f .x8 (by simp)).trans hx8, (hkeep_f .x9 (by simp)).trans hx9,
    (hkeep_f .x18 (by simp)).trans hx18, (hkeep_f .x24 (by simp)).trans hx24,
    (hkeep_f .x26 (by simp)).trans hx26, (hkeep_f .x27 (by simp)).trans hx27,
    hmf_ca, hZ'_eq_f, hU_sf,
    fun i j => by
      rw [hmat_f i.val i.isLt j.val j.isLt]
      by_cases hle : i.val ≤ j.val
      · rw [if_pos hle]
        exact getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmy190_182]; rfl
      · rw [if_neg hle]
        have hji : j < i := Fin.lt_def.mpr (by omega)
        have h0 := hZ'_tri hji
        dsimp only [Matrix.of_apply] at h0
        first | exact h0.symm | exact h0⟩

/-- **Stage 2 Master Theorem (`59..189` → `190`):**
Executes `dualReverseW` → `dualWtuSolve` → `dualFindExtremum` → `dualScalePrep` → `dualPrepULo` →
`compRoundTri` → `formatYukonInput`, writing `Z'` into `ca_Z_prime` AND `ca_yukon_in` and `U` into `ca_U_h16`,
with full perturbation bounds (`E_fp ≤ 2^{-73}`, `F_eff ≤ 2^{-31}`, `Z'.det ≠ 0`, `|Z' i j| < 2^56`)! -/
theorem w14_dual_svp_stage2_at {maxDim S a b p k n pos q s_trim : Nat} {cfg1 : W6Config}
    {st0 : Core.State n n} {s59 : State}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hq64 : q ≤ 64) (hposq : pos + q ≤ n)
    (hs_lt : s_trim < q) (hk2 : 2 ≤ q - s_trim)
    (hslSvp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualSvp) (w14DualSvpModeBCode (w14EntryBase cfg1)))
    (hslLib : W14LibSlices (w6Image cfg1) (w14EntryBase cfg1 + w14OffLib))
    (hbdry : TargetBounds.Boundary st0)
    (hred : PrefixSizeReduced st0.b (pos + q))
    (hfloor : ∀ t < q, ((2 : ℝ) ^ (245 : Nat))⁻¹ ≤ caBSq st0 pos t)
    (hlll : ∀ t, t + 1 < q → caBSq st0 pos t ≤ (100 / 74 : ℝ) * caBSq st0 pos (t + 1))
    (hpc : s59.pc = pcAt (w14EntryBase cfg1 + w14OffDualSvp + 59))
    (hx10 : s59.getReg .x10 = BitVec.ofNat 64 s_trim)
    (hx11 : s59.getReg .x11 = BitVec.ofNat 64 (q - s_trim))
    (hx24 : s59.getReg .x24 = BitVec.ofNat 64 (caPtr (w6Heap cfg1 p k a b) 0))
    (hx26 : s59.getReg .x26 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx27 : s59.getReg .x27 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hctrlQ : rdW s59 (w6Heap cfg1 p k a b + W6_BASE_OFF + 328) = BitVec.ofNat 64 q)
    (hD59 : ∀ i (hiq : i < q), getU s59 ((w14CellBareissCfg (w6Heap cfg1 p k a b) pos q).dOutPtr i) W14_L_D =
      bareissRoundU W14_P_WORDS (st0.d.get ⟨pos + i + 1, by omega⟩)
        (st0.d.get ⟨pos + i, by omega⟩))
    (hMU59 : ∀ i j (hji : j < i) (hiq : i < q),
      getS s59 ((w14CellBareissCfg (w6Heap cfg1 p k a b) pos q).muOutPtr i j) W14_L_INV =
        bareissRoundS W14_P_WORDS ((st0.ν.getRow ⟨pos + i, by omega⟩).get ⟨pos + j, by omega⟩)
          (st0.d.get ⟨pos + j + 1, by omega⟩) ∧
      getS s59 ((w14CellBareissCfg (w6Heap cfg1 p k a b) pos q).muOutPtr j i) W14_L_INV =
        bareissRoundS W14_P_WORDS ((st0.ν.getRow ⟨pos + i, by omega⟩).get ⟨pos + j, by omega⟩)
          (st0.d.get ⟨pos + j + 1, by omega⟩))
    (hstrim_ge : getU s59 ((w14CellBareissCfg (w6Heap cfg1 p k a b) pos q).dOutPtr (q - 1)) W14_L_D ≤
      2 * getU s59 ((w14CellBareissCfg (w6Heap cfg1 p k a b) pos q).dOutPtr s_trim) W14_L_D) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    let base := w14EntryBase cfg1 + w14OffDualSvp
    let k' := q - s_trim
    let A_suf := suffixBlock (hostBlockR st0 pos q hposq) s_trim (le_of_lt hs_lt)
    ∃ sf : State, ∃ s_sc : ℝ, ∃ D'_hat E_fp F_eff : Square k',
      GuardedRunsLe regs1 (w6Image cfg1) s59 sf
        (200 + reverseWCyc k' W14_L_INV + wtuTotalCyc (w14WtuCfg k') + findExtremumCyc k' W14_L_D +
          scaleTotalCyc (w14ScaleCfg k') + prepULoCyc k' W14_L_MU_LO +
          compRoundTotalCyc (w14CompRoundCfg k') + formatYukonInputCyc k' 1 1)
        (200 + reverseWCyc k' W14_L_INV + wtuTotalCyc (w14WtuCfg k') + findExtremumCyc k' W14_L_D +
          scaleTotalCyc (w14ScaleCfg k') + prepULoCyc k' W14_L_MU_LO +
          compRoundTotalCyc (w14CompRoundCfg k') + formatYukonInputCyc k' 1 1) ∧
      sf.pc = pcAt (base + 190) ∧
      sf.getReg .x8 = BitVec.ofNat 64 s_trim ∧
      sf.getReg .x9 = BitVec.ofNat 64 k' ∧
      sf.getReg .x18 = BitVec.ofNat 64 q ∧
      sf.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) ∧
      sf.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      sf.getReg .x27 = BitVec.ofNat 64 heap1 ∧
      MemOnlyIn s59 sf (caPtr heap1 0) (caPtr heap1 COMP_ARENA_BYTES) ∧
      let Z' : Basis k' := Matrix.of fun i j => getS sf ((w14CompRoundMem heap1).zEntry (w14CompRoundCfg k') i.val j.val) 1
      let U : IntMat k' := readUnitUpperH16Mat sf (caPtr heap1 CA_U_H16_OFF) k'
      0 < s_sc ∧
      Z'.IsUpperTriangular ∧ Z'.det ≠ 0 ∧ (∀ i j : Fin k', |Z' i j| < (2 : Int) ^ 56) ∧
      (∀ i : Fin k', (2 : ℝ) ^ (35 : Nat) ≤ (Z' i i : ℝ)) ∧
      (∀ i j : Fin k', i < j → |(Z' i j : ℝ)| ≤ (3 / 4 : ℝ) * (Z' i i : ℝ)) ∧
      U.det = 1 ∧
      (∀ i j : Fin k', getS sf (yukonOutEntry (caPtr heap1 CA_YUKON_IN_OFF) k' 1 i.val j.val) 1 = Z' i j) ∧
      D'_hat = (1 + E_fp) * (reversedDual A_suf * castBasis U) ∧
      castBasis Z' = (1 + F_eff) * (s_sc • D'_hat) ∧
      ‖action E_fp‖ ≤ (2 : ℝ) ^ (-73 : Int) ∧
      ‖action F_eff‖ ≤ (2 : ℝ) ^ (-31 : Int) := by
  intro heap1 regs1 base k' A_suf
  have hsp_lt := hw.w14_space_lt hkp hp
  have hbeta180 : cfg1.beta ≤ 180 := hw.hs1.cfg_valid.2.2.2.2.2.2.1
  have hkQ : k' ≤ W14_MAX_Q := by unfold W14_MAX_Q; omega
  have hq64' : k' ≤ 64 := by omega
  set r_rev : Fin k' → ℝ := fun i => Real.sqrt (caBSq st0 pos (q - 1 - i.val))
  set M_rev : Square k' := Matrix.of fun i j =>
    if i.val = j.val then 1
    else if i.val < j.val then
      (((st0.ν.getRow ⟨pos + (q - 1 - i.val), by omega⟩).get ⟨pos + (q - 1 - j.val), by omega⟩ : Int) : ℝ) /
        (st0.d.get ⟨pos + (q - 1 - j.val) + 1, by omega⟩ : ℝ)
    else 0
  obtain ⟨s87, r2a, hp87, hx8_87, hx9_87, hx18_87, hx24_87, hx26_87, hx27_87, hm87_ca, hD87,
      hr_pos, hTtri, hTdiag, hTsize, hUdet, hback, hG_strict, hG_det, hconv⟩ :=
    w14_dual_svp_stage2a_at hw hkp hp hn hq64 hposq hs_lt hk2 hslSvp hslLib hbdry hred
      hpc hx10 hx11 hx24 hx26 hx27 hctrlQ hD59 hMU59
  obtain ⟨s133, d_min_idx, r2b, hp133, hx8_133, hx9_133, hx18_133, hx24_133, hx26_133, hx27_133,
      hm133_ca, hdmin_lt, hD_rel_all, hdmin_min, hscale_err, hT_s133, hU_s133⟩ :=
    w14_dual_svp_stage2b_at hw hkp hp hq64 hposq hs_lt hk2 hslSvp hslLib hbdry hfloor
      hp87 hx8_87 hx9_87 hx18_87 hx24_87 hx26_87 hx27_87 hD87
  have hstrim_ge87 : getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr (q - 1)) W14_L_D ≤
      2 * getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr s_trim) W14_L_D := by
    rw [hD87 (q - 1) (by omega), hD87 s_trim hs_lt]
    simpa only [hD59 (q - 1) (by omega), hD59 s_trim hs_lt] using hstrim_ge
  obtain ⟨s182, c182, r2c, hp182, hx8_182, hx9_182, hx18_182, hx24_182, hx26_182, hx27_182,
      hm182_ca, hU_s182, hspread, hd_scale_i, hd_pos_c182, hT_eq_hi, hTl_c182,
      hZ'_tri, hF_tri, hF_bd, hE_strict, hE_bd⟩ :=
    w14_dual_svp_stage2c_at hw hkp hp hq64 hposq hs_lt hk2 hdmin_lt hslSvp hslLib hfloor hlll
      hp133 hx8_133 hx9_133 hx18_133 hx24_133 hx26_133 hx27_133
      hstrim_ge87 hD_rel_all hdmin_min hscale_err hT_s133 hTtri hTdiag hTsize
  obtain ⟨sf, r2d, hpf, hx8_f, hx9_f, hx18_f, hx24_f, hx26_f, hx27_f,
      hmf_ca, hZ'_eq_f', hU_sf, hmat_f⟩ :=
    w14_dual_svp_stage2d_at hw hkp hp hq64 hs_lt hk2 hslSvp hslLib
      hp182 hx8_182 hx9_182 hx18_182 hx24_182 hx26_182 hx27_182 hZ'_tri
  have hU_eq_f : readUnitUpperH16Mat sf (caPtr heap1 CA_U_H16_OFF) k' =
      readUnitUpperH16Mat s87 (caPtr heap1 CA_U_H16_OFF) k' := by
    have hmod8 : caPtr heap1 CA_U_H16_OFF % 8 = 0 := by
      unfold caPtr CA_U_H16_OFF
      have := ca_base_off_mod8
      have := (w6Heap_aligned cfg1 (by simp [hw.hoff0]) p k a b : heap1 % 8 = 0)
      omega
    have hhw := w14A_halfWordsFor_colUpper_le hkQ
    exact w14A_s2_readU_eq (w14A_s2_lt64 hsp_lt (by unfold CA_U_H16_OFF COMP_ARENA_BYTES; omega)) hmod8
      fun idx hidx => (hU_sf idx hidx).trans ((hU_s182 idx hidx).trans (hU_s133 idx hidx))
  set T_hat : Square k' := Matrix.of fun i j =>
    if i.val ≤ j.val then (getS s87 ((w14WtuMem heap1).tEntry (w14WtuCfg k') i.val j.val) W14_L_INV : ℝ) / ((2 : ℝ) ^ (64 * W14_W_INV)) else 0
  set Z'_182 : IntMat k' := Matrix.of fun i j => getS s182 ((w14CompRoundMem heap1).zEntry (w14CompRoundCfg k') i.val j.val) 1
  set d_real : Fin k' → ℝ := fun i => (getS c182 ((w14CompRoundMem heap1).dEntry (w14CompRoundCfg k') i.val) 3 : ℝ) / (2 : ℝ) ^ (128 : Nat)
  set F_round : Square k' := Matrix.of fun i j =>
    (-(compRoundENegRef (w14CompRoundCfg k')
        (fun u => getS c182 ((w14CompRoundMem heap1).dEntry (w14CompRoundCfg k') u) 3)
        (fun u v => getS c182 ((w14CompRoundMem heap1).uHiEntry (w14CompRoundCfg k') u v) W14_L_INV)
        (fun u v => getS c182 ((w14CompRoundMem heap1).uLoEntry (w14CompRoundCfg k') u v) W14_L_MU_LO) i.val j.val : ℝ) /
      (2 : ℝ) ^ (128 : Nat)) / d_real j
  set E_acc : Square k' := castIntMatrix Z'_182 - (1 + F_round) * (Matrix.diagonal d_real * T_hat)
  set U_87 : IntMat k' := readUnitUpperH16Mat s87 (caPtr heap1 CA_U_H16_OFF) k'
  set R_87 : Square k' := M_rev * T_hat - castBasis U_87
  set G_inv : Square k' := Matrix.diagonal (fun i => (r_rev i)⁻¹) * (M_rev⁻¹ * R_87 * T_hat⁻¹) * Matrix.diagonal r_rev
  have hZ'_dec : castBasis Z'_182 = (1 + F_round) * (Matrix.diagonal d_real * T_hat) + E_acc := by
    dsimp only [E_acc]; change castIntMatrix Z'_182 = _; abel
  obtain ⟨hs_pos, _, _, hZ_det, hZ_bd, hZ_diag_35, hZ_off_34, hEfp_norm, hFeff_norm, _, _⟩ :=
    w14_modeB_perturbation_bounds hk2 hq64' hr_pos hspread
      (r_rev := r_rev) (d_real := d_real) (T_hat := T_hat) (G_inv := G_inv) (M_rev := M_rev) (R := R_87)
      (F_round := F_round) (E_acc := E_acc) (Z' := Z'_182)
      (d_fn := fun i => getS c182 ((w14CompRoundMem heap1).dEntry (w14CompRoundCfg k') i) 3)
      (uhi_fn := fun i j => getS c182 ((w14CompRoundMem heap1).uHiEntry (w14CompRoundCfg k') i j) W14_L_INV)
      (ulo_fn := fun i j => getS c182 ((w14CompRoundMem heap1).uLoEntry (w14CompRoundCfg k') i j) W14_L_MU_LO)
      (D_fp_rev := fun i => getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr (q - 1 - i.val)) W14_L_D)
      (d_min_fp := getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr (s_trim + d_min_idx)) W14_L_D)
      (fun i => (hD_rel_all (q - 1 - i.val) (by omega)).1)
      (hD_rel_all (s_trim + d_min_idx) (by omega)).1
      hdmin_min
      (fun i => by
        have hsq : (r_rev i) ^ 2 = caBSq st0 pos (q - 1 - i.val) :=
          Real.sq_sqrt (lt_of_lt_of_le (by positivity) (hfloor (q - 1 - i.val) (by omega))).le
        rw [hsq]; exact (hD_rel_all (q - 1 - i.val) (by omega)).2)
      ⟨⟨k' - 1 - d_min_idx, by omega⟩, by
        show getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr (q - 1 - (k' - 1 - d_min_idx))) W14_L_D =
          getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr (s_trim + d_min_idx)) W14_L_D
        rw [show q - 1 - (k' - 1 - d_min_idx) = s_trim + d_min_idx by omega]⟩
      (fun _ => rfl) hd_scale_i hTtri hTdiag hTsize
      (fun i j hij => hT_eq_hi i j hij)
      hTl_c182 hG_strict rfl hconv hF_tri hF_bd hE_strict hE_bd hZ'_dec hZ'_tri
  set s_sc : ℝ := ((W14_H_MAG : Nat) : ℝ) * Real.sqrt ((getU s87 ((w14CellBareissCfg heap1 pos q).dOutPtr (s_trim + d_min_idx)) W14_L_D : ℝ) / (2 : ℝ) ^ (320 : Nat))
  set δ : Fin k' → ℝ := fun i => d_real i / (s_sc * (r_rev i)⁻¹) - 1
  set D'_hat : Square k' := s_sc⁻¹ • (Matrix.diagonal d_real * T_hat)
  set E_fp : Square k' := (1 + Matrix.diagonal δ) * (1 - G_inv)⁻¹ - 1
  set F_eff : Square k' := castBasis Z'_182 * (s_sc • D'_hat)⁻¹ - 1
  have hZ'_triv : castBasis Z'_182 = (1 + (0 : Square k')) * (Matrix.diagonal d_real * T_hat) +
      (castBasis Z'_182 - Matrix.diagonal d_real * T_hat) := by rw [add_zero, Matrix.one_mul, add_sub_cancel]
  obtain ⟨hDhat, hsD_det, hZ'_fact, _⟩ :=
    modeB_approx_factorization A_suf T_hat G_inv 0 (castBasis Z'_182 - Matrix.diagonal d_real * T_hat)
      U_87 Z'_182 r_rev d_real hs_pos hr_pos (fun i => div_pos (Int.cast_pos.mpr (hd_pos_c182 i).1) (by positivity))
      hTtri hTdiag hG_det hback hZ'_triv
  have hFeff_rew : (0 : Square k') + (castBasis Z'_182 - Matrix.diagonal d_real * T_hat) * (s_sc • D'_hat)⁻¹ = F_eff := by
    have hsD_eq : s_sc • D'_hat = Matrix.diagonal d_real * T_hat := by dsimp only [D'_hat]; rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
    rw [zero_add, sub_mul, ← hsD_eq, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hsD_det)]
  rw [hFeff_rew] at hZ'_fact
  have r_all : GuardedRunsLe regs1 (w6Image cfg1) s59 sf
      ((28 + reverseWCyc k' W14_L_INV + wtuTotalCyc (w14WtuCfg k')) + (46 + findExtremumCyc k' W14_L_D + scaleTotalCyc (w14ScaleCfg k')) + (49 + prepULoCyc k' W14_L_MU_LO + compRoundTotalCyc (w14CompRoundCfg k')) + (8 + formatYukonInputCyc k' 1 1))
      ((28 + reverseWCyc k' W14_L_INV + wtuTotalCyc (w14WtuCfg k')) + (47 + findExtremumCyc k' W14_L_D + scaleTotalCyc (w14ScaleCfg k')) + (49 + prepULoCyc k' W14_L_MU_LO + compRoundTotalCyc (w14CompRoundCfg k')) + (8 + formatYukonInputCyc k' 1 1)) :=
    ((r2a.thenDo r2b).thenDo r2c).thenDo r2d
  exact ⟨sf, s_sc, D'_hat, E_fp, F_eff, r_all.mono (by omega) (by omega), hpf,
    hx8_f, hx9_f, hx18_f, hx24_f, hx26_f, hx27_f,
    ((hm87_ca.trans hm133_ca).trans hm182_ca).trans hmf_ca,
    hs_pos,
    by rw [hZ'_eq_f']; exact hZ'_tri,
    by rw [hZ'_eq_f']; exact hZ_det,
    by rw [hZ'_eq_f']; exact hZ_bd,
    by rw [hZ'_eq_f']; exact hZ_diag_35,
    by rw [hZ'_eq_f']; exact hZ_off_34,
    by rw [hU_eq_f]; exact hUdet,
    fun i j => by rw [hmat_f i j, hZ'_eq_f']; rfl,
    by rw [hU_eq_f]; exact hDhat,
    by rw [hZ'_eq_f']; exact hZ'_fact,
    hEfp_norm, hFeff_norm⟩

/-! ## Section 5: Stage 3 Execution (`190..194` → `217`: Zero-`heap2` In-Place Nested Primal Solver) -/

/-- **Stage 3 Master Theorem (`190..194` → `217`):**
Restores `(x28 = w6Base1, x29 = heap1, x10 = k')`, calls **`w14_inplace_nested_at`** at
`w14EntryBase cfg1 + w14OffEntryLoop + 2`, returns to `194 → 217` with `v = Z' *ᵥ z` (`z ≠ 0`)
unpacked in `ca_yukon_out` (`L_v = 4`) with `(1 + 1/16384)`-SVP guarantee, restored host
`Realizes`/`NativeView`/`Constants`, `slot[0..2]` + `W14ExtraPreservedCore` preservation,
and exact 5-range `compArena` preservation! -/
theorem w14_dual_svp_stage3_at {maxDim S a b p k n k' bMax : Nat} {cfg1 : W6Config}
    {cBound : Nat → Nat}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn1 : 1 ≤ n) (hn : n ≤ 1024)
    (hk2 : 2 ≤ k') (hk'Max : k' ≤ bMax) (hk'Q : k' ≤ W14_MAX_Q) (hbMax : bMax ≤ cfg1.beta)
    (hChild : W6ChildSpec cfg1 maxDim (w14TightS maxDim cfg1 a b) a b p k k' 0 bMax cBound)
    (hslNest : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffEntryLoop) (w14NestedHandlerCode (w14EntryBase cfg1)))
    (hslUnpack : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffLib + w14OffUnpack) digit32UnpackCode)
    (hslPack : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffLib + w14OffPack) digit32PackCode)
    (hslUnpackRows : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffUnpackRows) w14UnpackBlockRowsCode)
    (hslPackRows : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffPackRows) w14PackBlockRowsCode)
    (hslSvp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualSvp) (w14DualSvpModeBCode (w14EntryBase cfg1)))
    (Z : Basis k') (hZdet : Z.det ≠ 0) (hZtri : Z.IsUpperTriangular)
    (hZbd : ∀ i j : Fin k', |Z i j| < (2 : Int) ^ 56)
    (st0 : Core.State n n) (vals0 : Heap) (s190 : State)
    (hpc : s190.pc = pcAt (w14EntryBase cfg1 + w14OffDualSvp + 190))
    (hx9 : s190.getReg .x9 = BitVec.ofNat 64 k')
    (hx26 : s190.getReg .x26 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx27 : s190.getReg .x27 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hslot2 : s190.getMem (slotAddress (w6Heap cfg1 p k a b) 2) = BitVec.ofNat 64 n)
    (hreal : Realizes s190 (w6Heap cfg1 p k a b) vals0)
    (hview : Controller64.NativeView (project vals0) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants vals0)
    (hce : W6CEValid s190 (w6Heap cfg1 p k a b) cfg1.beta)
    (hinZ : ∀ i j : Fin k',
      getS s190 (yukonOutEntry (caPtr (w6Heap cfg1 p k a b) CA_YUKON_IN_OFF) k' 1 i.val j.val) 1 = Z i j) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    let base := w14EntryBase cfg1 + w14OffDualSvp
    let outPtr := caPtr heap1 CA_YUKON_OUT_OFF
    ∃ sf st cy valsRest,
      Cps (w6Image cfg1) (some regs1) s190 sf st cy ∧
      sf.pc = pcAt (base + 217) ∧
      sf.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      sf.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      sf.getReg .x30 = BitVec.ofNat 64 n ∧
      Realizes sf heap1 valsRest ∧
      Controller64.NativeView (project valsRest) st0 ∧
      CellLovasz64.Constants valsRest ∧
      (∀ sl ∈ ([0, 1, 2] : List Nat), sf.getMem (slotAddress heap1 sl) = s190.getMem (slotAddress heap1 sl)) ∧
      W14ExtraPreservedCore heap1 s190 sf [] ∧
      (∀ addr, caPtr heap1 0 ≤ addr → addr < caPtr heap1 COMP_ARENA_BYTES →
        (addr < caPtr heap1 CA_REGSAVE_OFF ∨ caPtr heap1 CA_REGSAVE_OFF + 72 ≤ addr) →
        (addr < outPtr ∨ outPtr + 32 * k' ≤ addr) →
        (addr < caPtr heap1 CA_COMP_SCR_OFF ∨ caPtr heap1 CA_COMP_SCR_OFF + 8 * (k' * k') ≤ addr) →
        (addr < caPtr heap1 CA_B_BLOCK_OFF ∨ caPtr heap1 CA_B_BLOCK_OFF + 8 * (n * n * W14_L_B) ≤ addr) →
        (addr < caPtr heap1 CA_HOST_SAVE_OFF ∨ caPtr heap1 CA_HOST_SAVE_OFF + 1320 ≤ addr) →
        sf.getMem (BitVec.ofNat 64 addr) = s190.getMem (BitVec.ofNat 64 addr)) ∧
      (∃ z : Fin k' → Int, (∃ r : Fin k', z r ≠ 0) ∧
        (∀ i (hi : i < k'), getS sf (outPtr + 32 * i) 4 = ∑ j : Fin k', Z ⟨i, hi⟩ j * z j) ∧
        (∀ c : Fin k' → Int, (∃ r : Fin k', c r ≠ 0) →
          ((squaredNorm (fun i : Fin k' => ∑ j : Fin k', Z i j * z j) : Int) : ℝ) ≤
            (1 + (1 : ℝ) / 16384) * ((squaredNorm (fun i : Fin k' => ∑ j : Fin k', Z i j * c j) : Int) : ℝ))) ∧
      st ≤ 12 * CellRiscv64.coreBudget + 12 * cfg1.beta + cBound k' + k' * (digit32UnpackCyc 4 + 10) + 100 ∧
      cy ≤ 12 * CellRiscv64.coreBudget + 12 * cfg1.beta + cBound k' + k' * (digit32UnpackCyc 4 + 10) + 100 := by
  intro heap1 regs1 base outPtr
  have hf : ∀ idx (hi : idx < 216) (st : State), st.pc = pcAt (base + idx) →
      fetch (w6Image cfg1) st = some ((w14DualSvpModeBCode 0)[idx]'(by rw [w14DualSvpModeBCode_length]; omega)) :=
    fun idx hi st hp => by rw [← svp_p0_idx_eq (w14EntryBase cfg1) idx hi]; exact fetch_svp_p0 hslSvp hi hp
  -- `190..192`: `x28 := x26 (w6Base1)`, `x29 := x27 (heap1)`, `x10 := x9 (k')`
  obtain ⟨t191, r190, ht191, hmt191, hx28_191, hrt190⟩ :=
    step_mv_ex (regions := regs1) (hf 190 (by decide) s190 hpc) hpc (by decide)
  have ht191' : t191.pc = pcAt (base + 191) := ht191
  obtain ⟨t192, r191, ht192, hmt192, hx29_192, hrt191⟩ :=
    step_mv_ex (regions := regs1) (hf 191 (by decide) t191 ht191') ht191' (by decide)
  have ht192' : t192.pc = pcAt (base + 192) := ht192
  obtain ⟨t193, r192, ht193, hmt193, hx10_193, hrt192⟩ :=
    step_mv_ex (regions := regs1) (hf 192 (by decide) t192 ht192') ht192' (by decide)
  have ht193' : t193.pc = pcAt (base + 193) := ht193
  -- `193`: `JAL x1, relJalOff 3226 3643` → `w14EntryBase cfg1 + w14OffEntryLoop + 2`, `x1 := pcAt (base + 194)`
  have hjl193 : pcAt (base + 193) + signExtend21 (relJalOff 3226 3643) =
      pcAt (w14EntryBase cfg1 + w14OffEntryLoop + 2) := by
    have h1 : base + 193 = w14EntryBase cfg1 + 3226 := by unfold base w14OffDualSvp; omega
    have h2 : w14EntryBase cfg1 + w14OffEntryLoop + 2 = w14EntryBase cfg1 + 3643 := by unfold w14OffEntryLoop; omega
    rw [h1, h2]; exact svp_pcAt_jl (w14EntryBase cfg1) rfl (by decide) (by decide)
  obtain ⟨tNest, r193, hpNest, hm193, hx1_Nest, hr193⟩ :=
    step_jal_ex (regions := regs1) (hf 193 (by decide) t193 ht193') ht193' hjl193 (by decide)
  have hmNest : tNest.mem = s190.mem := hm193.trans (hmt193.trans (hmt192.trans hmt191))
  have hx1_194 : tNest.getReg .x1 = pcAt (base + 194) := hx1_Nest
  have hx10_Nest : tNest.getReg .x10 = BitVec.ofNat 64 k' :=
    (hr193 .x10 (by decide)).trans (hx10_193.trans ((hrt191 .x9 (by decide)).trans ((hrt190 .x9 (by decide)).trans hx9)))
  have hx28_Nest : tNest.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) :=
    (hr193 .x28 (by decide)).trans ((hrt192 .x28 (by decide)).trans ((hrt191 .x28 (by decide)).trans (hx28_191.trans hx26)))
  have hx29_Nest : tNest.getReg .x29 = BitVec.ofNat 64 heap1 :=
    (hr193 .x29 (by decide)).trans ((hrt192 .x29 (by decide)).trans (hx29_192.trans ((hrt190 .x27 (by decide)).trans hx27)))
  -- Execute zero-`heap2` in-place nested solver (`w14OffEntryLoop + 2 → base + 194`)!
  obtain ⟨t194, stN, cyN, valsRest, rcpsN, hpc194, hx28_194, hx29_194, hx30_194,
          hrealRest, hviewRest, hconstRest, hslotsRest, hextraRest, hcaRest, hshortN, hstN, hcyN⟩ :=
    w14_inplace_nested_at hw hkp hp hn1 hn hk2 hk'Max hk'Q hbMax hChild
      hslNest hslUnpack hslPack hslUnpackRows hslPackRows Z hZdet hZtri hZbd
      st0 vals0 tNest (pcAt (base + 194)) (pcAt_even _) hpNest
      hx1_194 hx10_Nest hx28_Nest hx29_Nest
      (by unfold MachineState.getMem; rw [hmNest]; exact hslot2)
      (realizes_of_memory hreal hmNest) hview hbdry hconst
      (fun r hr1 hr2 => by unfold MachineState.getMem; rw [hmNest]; exact hce r hr1 hr2)
      (fun i j => (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmNest]).trans (hinZ i j))
  -- `194`: `JAL x0, relJalOff 194 217` → lands cleanly at `pcAt (base + 217)`!
  obtain ⟨sf, r194, hpf, hmf, hrf⟩ :=
    step_j_ex (regions := regs1) (hf 194 (by decide) t194 hpc194) hpc194
      (svp_pcAt_jl base rfl (by decide) (by decide))
  have r_pre : GuardedRuns regs1 (w6Image cfg1) s190 tNest 4 4 :=
    ((r190.thenDo r191).thenDo r192).thenDo r193
  have rcps_tot := ((guardedRuns_to_cps r_pre).trans rcpsN).trans (guardedRuns_to_cps r194)
  refine ⟨sf, 4 + stN + 1, 4 + cyN + 1, valsRest, rcps_tot, hpf,
    (hrf .x28).trans hx28_194, (hrf .x29).trans hx29_194, (hrf .x30).trans hx30_194,
    realizes_of_memory hrealRest hmf, hviewRest, hconstRest,
    fun sl hsl => by
      rw [show sf.getMem (slotAddress heap1 sl) = t194.getMem (slotAddress heap1 sl) by unfold MachineState.getMem; rw [hmf]]
      rw [hslotsRest sl hsl]; unfold MachineState.getMem; rw [hmNest],
    fun off hcore hal hnc => by
      rw [show sf.getMem (w6Addr heap1 off) = t194.getMem (w6Addr heap1 off) by unfold MachineState.getMem; rw [hmf]]
      rw [hextraRest off hcore hal hnc]; unfold MachineState.getMem; rw [hmNest],
    fun addr h0 hhi h1 h2 h3 h4 h5 => by
      rw [show sf.getMem (BitVec.ofNat 64 addr) = t194.getMem (BitVec.ofNat 64 addr) by unfold MachineState.getMem; rw [hmf]]
      rw [hcaRest addr h0 hhi h1 h2 h3 h4 h5]; unfold MachineState.getMem; rw [hmNest],
    ?_, by omega, by omega⟩
  obtain ⟨z, hz_nz, hz_mem, hz_svp⟩ := hshortN
  exact ⟨z, hz_nz, fun i hi => (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf]).trans (hz_mem i hi), hz_svp⟩

#print axioms w14_cellBareissCfg_ok
#print axioms w14_dual_svp_stage1_at
#print axioms w14_modeB_perturbation_bounds
#print axioms w14_dual_svp_stage2_at
#print axioms w14_dual_svp_stage3_at

end HermiteSVP.W14.DualExecSvpA

