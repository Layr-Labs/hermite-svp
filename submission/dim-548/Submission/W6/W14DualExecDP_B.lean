import Submission.W6.W14DualExecDP_A

/-!
# Wave-14 `DP-Pr` Top Solver — Part B: Half-2 Primal-HKZ & `D+P` Loop (`W14DualExecDP_B`)

Certifies instructions `91..182 → 183` of `w14SolveBlockTopDPCode entryBase b2 tInner`:
1. **`w14_dual_hkz_m1_at`:** `m = 1` fast path (`16` steps/cycles) of `w14DualHkzCode` (`0..6 → 20..27 → 33..34`),
   so `s_len = b2 + 1` (`m = 1`) works seamlessly alongside `2 ≤ m ≤ 47` (`w14_dual_hkz_at`).
2. **`w14_dp_hkz2_at` (`118..144 → 145`):** Half-2 Primal-HKZ loop (`i = m .. s_len - 2`),
   calling `hChild.call (pos + i) (s_len - i)` (`2 ≤ s_len - i ≤ b2`) and exiting at `base + 145`
   with `x4 = w6StackAddr heap1 (sp - 1) 0` and `∀ i ∈ [m, s_len - 1), W6ApproxSVP stOut (pos + i) (s_len - i)`.
3. **`w14_dp_loop_at` (`91..182 → 183`):** Complete `D+P` loop:
   `fn_local_lll(pos, pos + s_len)` → `fn_dual_hkz(pos, m)` → `w14_dp_hkz2_at` →
   `fn_call_reduce_test(pos + m)` (`99/100`) → `fn_test_lovasz34(pos + m)` (`3/4`) →
   `fn_call_swap(pos + m)` → `fn_call_reduce_test(pos + m)` → loop back to `91`.
   Terminates in `≤ K_max = (67 * (m * b2)) / 64` swaps via `dm2hkz_top34_swaps_le`,
   outputting ALL `D+P` invariants (`hsplit_U`, `hlov_lo`, `hlov_hi`, `hce_dual_lo`, `hce_hi`, `hbdry`) at `183`!

Strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`.
-/

set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

namespace HermiteSVP.W14.DualExecDPB

open scoped BigOperators RealInnerProductSpace
open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll CellLayout64 CellHeap64 CellControl64 CellStaging64
open ControlLoop64 (Cps)
open CellPlan64 CellInitializerSafety64 CellReduction64 LLLBounds
open HermiteSVP.Bkz HermiteSVP.Bkz.Transport HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase HermiteSVP.W8.Poly180
open HermiteSVP.W6.Layout HermiteSVP.W6.Transport HermiteSVP.W6.Program
open HermiteSVP.W6.ExecBase HermiteSVP.W6.CellSafety HermiteSVP.W6.ExecCell
open HermiteSVP.W6.ExecLocal HermiteSVP.W6.ExecLocalSpan HermiteSVP.W6.BlockMath
open HermiteSVP.W6.ExecEnum HermiteSVP.W6.CoroutineA HermiteSVP.W6.CoroutineB
open HermiteSVP.W6.Coroutine HermiteSVP.W6.ExecPrep HermiteSVP.W6.PolyTop34
open HermiteSVP.W14.DualPrimal hiding DROP_21_Q24 exp_drop21_le_2p21
open Compressor.Common Compressor.Primal Compressor.Dual
open HermiteSVP.W14.DualLayout HermiteSVP.W14.DualProgram
open HermiteSVP.W14.DualExecLeaves HermiteSVP.W14.DualExecRows HermiteSVP.W14.DualExecNested
open HermiteSVP.W14.DualExecMath HermiteSVP.W14.DualExecSvpA HermiteSVP.W14.DualExecSvpB
open HermiteSVP.W14.DualExecHkz HermiteSVP.W14.DualExecDPA

macro "w14dec" : term => `(of_decide_eq_true (Eq.refl true))

/-! Definitions and macros used by the proofs below are declared up front: a `def`/`macro` between two long `theorem`s
makes the elaborator wait for the previous theorem's (asynchronous) proof, which serialises the file. -/

/-- The `16` control words (`CTRL_MODE .. CTRL_DP_SR_I`) that the `D+P` callees may clobber. -/
def w14DBF_L16 : List Nat :=
  [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_TMP0, CTRL_TMP1, CTRL_TMP2, CTRL_RA_SAVE,
    CTRL_DP_HKZ_RA, CTRL_DP_A, CTRL_DP_M, CTRL_DP_R, CTRL_DP_Q, CTRL_DP_SSTART, CTRL_DP_KP, CTRL_DP_SVP_RA, CTRL_DP_SR_I]

/-- Explicit instruction list of `w14SolveBlockTopDPCode 0 0 0` (cheap `[idx]` lookup, one `rfl` equality). -/
def w14DBF_code0lit : List Instruction :=
  [Instruction.base (Instr.LD Reg.x6 Reg.x28 72),
  Instruction.base (Instr.ADDI Reg.x5 Reg.x0 0#12),
  Instruction.base (Instr.BGE Reg.x5 Reg.x6 (relBranchOff 2 224)),
  Instruction.base (Instr.LD Reg.x2 Reg.x28 40),
  Instruction.base (Instr.SLLI Reg.x3 Reg.x2 7#6),
  Instruction.base (Instr.ADDI Reg.x4 Reg.x0 512),
  Instruction.base (Instr.ADD Reg.x4 Reg.x28 Reg.x4),
  Instruction.base (Instr.ADD Reg.x4 Reg.x4 Reg.x3),
  Instruction.base (Instr.LD Reg.x5 Reg.x28 64),
  Instruction.base (Instr.SD Reg.x4 Reg.x5 0),
  Instruction.base (Instr.SD Reg.x4 Reg.x6 8),
  Instruction.base (Instr.ADDI Reg.x7 Reg.x0 1),
  Instruction.base (Instr.SD Reg.x4 Reg.x7 16),
  Instruction.base (Instr.ADDI Reg.x8 Reg.x0 0#12),
  Instruction.base (Instr.SD Reg.x4 Reg.x8 24),
  Instruction.base (Instr.SUB Reg.x9 Reg.x6 Reg.x8),
  Instruction.base (Instr.SD Reg.x4 Reg.x9 32),
  Instruction.base (Instr.SD Reg.x4 Reg.x1 64),
  Instruction.base (Instr.ADDI Reg.x2 Reg.x2 1),
  Instruction.base (Instr.SD Reg.x28 Reg.x2 40),
  Instruction.base (Instr.LD Reg.x2 Reg.x28 40),
  Instruction.base (Instr.ADDI Reg.x2 Reg.x2 (BitVec.ofInt 12 (-1))),
  Instruction.base (Instr.SLLI Reg.x3 Reg.x2 7#6),
  Instruction.base (Instr.ADDI Reg.x4 Reg.x0 512),
  Instruction.base (Instr.ADD Reg.x4 Reg.x28 Reg.x4),
  Instruction.base (Instr.ADD Reg.x4 Reg.x4 Reg.x3),
  Instruction.base (Instr.LD Reg.x10 Reg.x4 0),
  Instruction.base (Instr.LD Reg.x6 Reg.x4 8),
  Instruction.base (Instr.ADD Reg.x11 Reg.x10 Reg.x6),
  Instruction.base (Instr.JAL Reg.x1 (relJalOff (0 + 3445) LBL_fn_local_lll)),
  Instruction.base (Instr.LD Reg.x2 Reg.x28 40),
  Instruction.base (Instr.ADDI Reg.x2 Reg.x2 (BitVec.ofInt 12 (-1))),
  Instruction.base (Instr.SLLI Reg.x3 Reg.x2 7#6),
  Instruction.base (Instr.ADDI Reg.x4 Reg.x0 512),
  Instruction.base (Instr.ADD Reg.x4 Reg.x28 Reg.x4),
  Instruction.base (Instr.ADD Reg.x4 Reg.x4 Reg.x3),
  Instruction.base (Instr.SD Reg.x4 Reg.x0 48),
  Instruction.base (Instr.LD Reg.x2 Reg.x28 40),
  Instruction.base (Instr.ADDI Reg.x2 Reg.x2 (BitVec.ofInt 12 (-1))),
  Instruction.base (Instr.SLLI Reg.x3 Reg.x2 7#6),
  Instruction.base (Instr.ADDI Reg.x4 Reg.x0 512),
  Instruction.base (Instr.ADD Reg.x4 Reg.x28 Reg.x4),
  Instruction.base (Instr.ADD Reg.x4 Reg.x4 Reg.x3),
  Instruction.base (Instr.LD Reg.x10 Reg.x4 48),
  Instruction.base (Instr.ADDI Reg.x11 Reg.x0 0#12),
  Instruction.base (Instr.BGE Reg.x10 Reg.x11 (relBranchOff 45 91)),
  Instruction.base (Instr.SD Reg.x4 Reg.x0 56),
  Instruction.base (Instr.LD Reg.x2 Reg.x28 40),
  Instruction.base (Instr.ADDI Reg.x2 Reg.x2 (BitVec.ofInt 12 (-1))),
  Instruction.base (Instr.SLLI Reg.x3 Reg.x2 7#6),
  Instruction.base (Instr.ADDI Reg.x4 Reg.x0 512),
  Instruction.base (Instr.ADD Reg.x4 Reg.x28 Reg.x4),
  Instruction.base (Instr.ADD Reg.x4 Reg.x4 Reg.x3),
  Instruction.base (Instr.LD Reg.x5 Reg.x4 0),
  Instruction.base (Instr.LD Reg.x6 Reg.x4 8),
  Instruction.base (Instr.LD Reg.x8 Reg.x4 24),
  Instruction.base (Instr.LD Reg.x10 Reg.x4 56),
  Instruction.base (Instr.ADDI Reg.x11 Reg.x6 (BitVec.ofInt 12 (-1))),
  Instruction.base (Instr.BGE Reg.x10 Reg.x11 (relBranchOff 58 87)),
  Instruction.base (Instr.ADD Reg.x12 Reg.x5 Reg.x10),
  Instruction.base (Instr.SD Reg.x28 Reg.x12 64),
  Instruction.base (Instr.SUB Reg.x13 Reg.x6 Reg.x10),
  Instruction.base (Instr.BLT Reg.x13 Reg.x8 (relBranchOff 62 64)),
  Instruction.base (Instr.ADDI Reg.x13 Reg.x8 0),
  Instruction.base (Instr.SD Reg.x28 Reg.x13 72),
  Instruction.base (Instr.SD Reg.x28 Reg.x0 88),
  Instruction.base (Instr.JAL Reg.x1 (relJalOff (0 + 3482) LBL_fn_solve_block)),
  Instruction.base (Instr.LD Reg.x2 Reg.x28 40),
  Instruction.base (Instr.ADDI Reg.x2 Reg.x2 (BitVec.ofInt 12 (-1))),
  Instruction.base (Instr.SLLI Reg.x3 Reg.x2 7#6),
  Instruction.base (Instr.ADDI Reg.x4 Reg.x0 512),
  Instruction.base (Instr.ADD Reg.x4 Reg.x28 Reg.x4),
  Instruction.base (Instr.ADD Reg.x4 Reg.x4 Reg.x3),
  Instruction.base (Instr.LD Reg.x10 Reg.x4 0),
  Instruction.base (Instr.LD Reg.x6 Reg.x4 8),
  Instruction.base (Instr.ADD Reg.x11 Reg.x10 Reg.x6),
  Instruction.base (Instr.JAL Reg.x1 (relJalOff (0 + 3492) LBL_fn_local_lll)),
  Instruction.base (Instr.LD Reg.x2 Reg.x28 40),
  Instruction.base (Instr.ADDI Reg.x2 Reg.x2 (BitVec.ofInt 12 (-1))),
  Instruction.base (Instr.SLLI Reg.x3 Reg.x2 7#6),
  Instruction.base (Instr.ADDI Reg.x4 Reg.x0 512),
  Instruction.base (Instr.ADD Reg.x4 Reg.x28 Reg.x4),
  Instruction.base (Instr.ADD Reg.x4 Reg.x4 Reg.x3),
  Instruction.base (Instr.LD Reg.x10 Reg.x4 56),
  Instruction.base (Instr.ADDI Reg.x10 Reg.x10 1),
  Instruction.base (Instr.SD Reg.x4 Reg.x10 56),
  Instruction.base (Instr.JAL Reg.x0 (relJalOff 86 47)),
  Instruction.base (Instr.LD Reg.x10 Reg.x4 48),
  Instruction.base (Instr.ADDI Reg.x10 Reg.x10 1),
  Instruction.base (Instr.SD Reg.x4 Reg.x10 48),
  Instruction.base (Instr.JAL Reg.x0 (relJalOff 90 37)),
  Instruction.base (Instr.LD Reg.x2 Reg.x28 40),
  Instruction.base (Instr.ADDI Reg.x2 Reg.x2 (BitVec.ofInt 12 (-1))),
  Instruction.base (Instr.SLLI Reg.x3 Reg.x2 7#6),
  Instruction.base (Instr.ADDI Reg.x4 Reg.x0 512),
  Instruction.base (Instr.ADD Reg.x4 Reg.x28 Reg.x4),
  Instruction.base (Instr.ADD Reg.x4 Reg.x4 Reg.x3),
  Instruction.base (Instr.LD Reg.x10 Reg.x4 0),
  Instruction.base (Instr.LD Reg.x9 Reg.x4 8),
  Instruction.base (Instr.ADD Reg.x11 Reg.x10 Reg.x9),
  Instruction.base (Instr.JAL Reg.x1 (relJalOff (0 + 3516) LBL_fn_local_lll)),
  Instruction.base (Instr.LD Reg.x2 Reg.x28 40),
  Instruction.base (Instr.ADDI Reg.x2 Reg.x2 (BitVec.ofInt 12 (-1))),
  Instruction.base (Instr.SLLI Reg.x3 Reg.x2 7#6),
  Instruction.base (Instr.ADDI Reg.x4 Reg.x0 512),
  Instruction.base (Instr.ADD Reg.x4 Reg.x28 Reg.x4),
  Instruction.base (Instr.ADD Reg.x4 Reg.x4 Reg.x3),
  Instruction.base (Instr.LD Reg.x10 Reg.x4 0),
  Instruction.base (Instr.LD Reg.x11 Reg.x4 32),
  Instruction.base (Instr.JAL Reg.x1 (relJalOff 3525 3381)),
  Instruction.base (Instr.LD Reg.x2 Reg.x28 40),
  Instruction.base (Instr.ADDI Reg.x2 Reg.x2 (BitVec.ofInt 12 (-1))),
  Instruction.base (Instr.SLLI Reg.x3 Reg.x2 7#6),
  Instruction.base (Instr.ADDI Reg.x4 Reg.x0 512),
  Instruction.base (Instr.ADD Reg.x4 Reg.x28 Reg.x4),
  Instruction.base (Instr.ADD Reg.x4 Reg.x4 Reg.x3),
  Instruction.base (Instr.LD Reg.x9 Reg.x4 32),
  Instruction.base (Instr.SD Reg.x4 Reg.x9 56),
  Instruction.base (Instr.LD Reg.x2 Reg.x28 40),
  Instruction.base (Instr.ADDI Reg.x2 Reg.x2 (BitVec.ofInt 12 (-1))),
  Instruction.base (Instr.SLLI Reg.x3 Reg.x2 7#6),
  Instruction.base (Instr.ADDI Reg.x4 Reg.x0 512),
  Instruction.base (Instr.ADD Reg.x4 Reg.x28 Reg.x4),
  Instruction.base (Instr.ADD Reg.x4 Reg.x4 Reg.x3),
  Instruction.base (Instr.LD Reg.x5 Reg.x4 0),
  Instruction.base (Instr.LD Reg.x6 Reg.x4 8),
  Instruction.base (Instr.LD Reg.x10 Reg.x4 56),
  Instruction.base (Instr.ADDI Reg.x11 Reg.x6 (BitVec.ofInt 12 (-1))),
  Instruction.base (Instr.BGE Reg.x10 Reg.x11 (relBranchOff 128 145)),
  Instruction.base (Instr.ADD Reg.x12 Reg.x5 Reg.x10),
  Instruction.base (Instr.SD Reg.x28 Reg.x12 64),
  Instruction.base (Instr.SUB Reg.x13 Reg.x6 Reg.x10),
  Instruction.base (Instr.SD Reg.x28 Reg.x13 72),
  Instruction.base (Instr.SD Reg.x28 Reg.x0 88),
  Instruction.base (Instr.JAL Reg.x1 (relJalOff (0 + 3550) LBL_fn_solve_block)),
  Instruction.base (Instr.LD Reg.x2 Reg.x28 40),
  Instruction.base (Instr.ADDI Reg.x2 Reg.x2 (BitVec.ofInt 12 (-1))),
  Instruction.base (Instr.SLLI Reg.x3 Reg.x2 7#6),
  Instruction.base (Instr.ADDI Reg.x4 Reg.x0 512),
  Instruction.base (Instr.ADD Reg.x4 Reg.x28 Reg.x4),
  Instruction.base (Instr.ADD Reg.x4 Reg.x4 Reg.x3),
  Instruction.base (Instr.LD Reg.x10 Reg.x4 56),
  Instruction.base (Instr.ADDI Reg.x10 Reg.x10 1),
  Instruction.base (Instr.SD Reg.x4 Reg.x10 56),
  Instruction.base (Instr.JAL Reg.x0 (relJalOff 144 118)),
  Instruction.base (Instr.LD Reg.x5 Reg.x4 0),
  Instruction.base (Instr.LD Reg.x9 Reg.x4 32),
  Instruction.base (Instr.ADD Reg.x10 Reg.x5 Reg.x9),
  Instruction.base (Instr.JAL Reg.x1 (relJalOff (0 + 3564) LBL_fn_call_reduce_test)),
  Instruction.base (Instr.LD Reg.x2 Reg.x28 16),
  Instruction.base (Instr.BEQ Reg.x2 Reg.x0 (relBranchOff 150 183)),
  Instruction.base (Instr.LD Reg.x2 Reg.x28 40),
  Instruction.base (Instr.ADDI Reg.x2 Reg.x2 (BitVec.ofInt 12 (-1))),
  Instruction.base (Instr.SLLI Reg.x3 Reg.x2 7#6),
  Instruction.base (Instr.ADDI Reg.x4 Reg.x0 512),
  Instruction.base (Instr.ADD Reg.x4 Reg.x28 Reg.x4),
  Instruction.base (Instr.ADD Reg.x4 Reg.x4 Reg.x3),
  Instruction.base (Instr.LD Reg.x5 Reg.x4 0),
  Instruction.base (Instr.LD Reg.x9 Reg.x4 32),
  Instruction.base (Instr.ADD Reg.x10 Reg.x5 Reg.x9),
  Instruction.base (Instr.JAL Reg.x1 (relJalOff (0 + 3576) LBL_fn_test_lovasz34)),
  Instruction.base (Instr.BEQ Reg.x10 Reg.x0 (relBranchOff 161 183)),
  Instruction.base (Instr.LD Reg.x2 Reg.x28 40),
  Instruction.base (Instr.ADDI Reg.x2 Reg.x2 (BitVec.ofInt 12 (-1))),
  Instruction.base (Instr.SLLI Reg.x3 Reg.x2 7#6),
  Instruction.base (Instr.ADDI Reg.x4 Reg.x0 512),
  Instruction.base (Instr.ADD Reg.x4 Reg.x28 Reg.x4),
  Instruction.base (Instr.ADD Reg.x4 Reg.x4 Reg.x3),
  Instruction.base (Instr.LD Reg.x5 Reg.x4 0),
  Instruction.base (Instr.LD Reg.x9 Reg.x4 32),
  Instruction.base (Instr.ADD Reg.x10 Reg.x5 Reg.x9),
  Instruction.base (Instr.JAL Reg.x1 (relJalOff (0 + 3587) LBL_fn_call_swap)),
  Instruction.base (Instr.LD Reg.x2 Reg.x28 40),
  Instruction.base (Instr.ADDI Reg.x2 Reg.x2 (BitVec.ofInt 12 (-1))),
  Instruction.base (Instr.SLLI Reg.x3 Reg.x2 7#6),
  Instruction.base (Instr.ADDI Reg.x4 Reg.x0 512),
  Instruction.base (Instr.ADD Reg.x4 Reg.x28 Reg.x4),
  Instruction.base (Instr.ADD Reg.x4 Reg.x4 Reg.x3),
  Instruction.base (Instr.LD Reg.x5 Reg.x4 0),
  Instruction.base (Instr.LD Reg.x9 Reg.x4 32),
  Instruction.base (Instr.ADD Reg.x10 Reg.x5 Reg.x9),
  Instruction.base (Instr.JAL Reg.x1 (relJalOff (0 + 3597) LBL_fn_call_reduce_test)),
  Instruction.base (Instr.JAL Reg.x0 (relJalOff 182 91)),
  Instruction.base (Instr.LD Reg.x2 Reg.x28 40),
  Instruction.base (Instr.ADDI Reg.x2 Reg.x2 (BitVec.ofInt 12 (-1))),
  Instruction.base (Instr.SLLI Reg.x3 Reg.x2 7#6),
  Instruction.base (Instr.ADDI Reg.x4 Reg.x0 512),
  Instruction.base (Instr.ADD Reg.x4 Reg.x28 Reg.x4),
  Instruction.base (Instr.ADD Reg.x4 Reg.x4 Reg.x3),
  Instruction.base (Instr.LD Reg.x5 Reg.x4 0),
  Instruction.base (Instr.LD Reg.x6 Reg.x4 8),
  Instruction.base (Instr.SD Reg.x28 Reg.x5 64),
  Instruction.base (Instr.SD Reg.x28 Reg.x6 72),
  Instruction.base (Instr.ADDI Reg.x7 Reg.x0 1),
  Instruction.base (Instr.SD Reg.x28 Reg.x7 88),
  Instruction.base (Instr.JAL Reg.x1 (relJalOff (0 + 3611) LBL_fn_fp128_prep)),
  Instruction.base (Instr.LD Reg.x10 Reg.x28 184),
  Instruction.base (Instr.LD Reg.x2 Reg.x28 40),
  Instruction.base (Instr.ADDI Reg.x2 Reg.x2 (BitVec.ofInt 12 (-1))),
  Instruction.base (Instr.SLLI Reg.x3 Reg.x2 7#6),
  Instruction.base (Instr.ADDI Reg.x4 Reg.x0 512),
  Instruction.base (Instr.ADD Reg.x4 Reg.x28 Reg.x4),
  Instruction.base (Instr.ADD Reg.x4 Reg.x4 Reg.x3),
  Instruction.base (Instr.LD Reg.x6 Reg.x4 8),
  Instruction.base (Instr.ADDI Reg.x5 Reg.x0 2),
  Instruction.base (Instr.BLT Reg.x10 Reg.x5 (relBranchOff 205 221)),
  Instruction.base (Instr.BGE Reg.x10 Reg.x6 (relBranchOff 206 222)),
  Instruction.base (Instr.ADDI Reg.x5 Reg.x0 0#12),
  Instruction.base (Instr.BLT Reg.x5 Reg.x10 (relBranchOff 208 217)),
  Instruction.base (Instr.LD Reg.x1 Reg.x4 64),
  Instruction.base (Instr.LD Reg.x5 Reg.x4 0),
  Instruction.base (Instr.SD Reg.x28 Reg.x2 40),
  Instruction.base (Instr.SD Reg.x28 Reg.x5 64),
  Instruction.base (Instr.SD Reg.x28 Reg.x10 72),
  Instruction.base (Instr.ADDI Reg.x7 Reg.x0 0),
  Instruction.base (Instr.SD Reg.x28 Reg.x7 88),
  Instruction.base (Instr.JAL Reg.x0 (relJalOff (0 + 3632) LBL_fn_solve_block)),
  Instruction.base (Instr.SD Reg.x4 Reg.x10 8),
  Instruction.base (Instr.SUB Reg.x9 Reg.x10 Reg.x5),
  Instruction.base (Instr.SD Reg.x4 Reg.x9 32),
  Instruction.base (Instr.JAL Reg.x0 (relJalOff 220 20)),
  Instruction.base (Instr.JAL Reg.x0 (relJalOff (0 + 3637) LBL_w6_sb_ret)),
  Instruction.base (Instr.SD Reg.x4 Reg.x0 24),
  Instruction.base (Instr.JAL Reg.x0 (relJalOff (0 + 3639) LBL_w6_sb_after_prep_top)),
  Instruction.base (Instr.JAL Reg.x0 (relJalOff (0 + 3640) LBL_fn_solve_block))]

/-- Closed Bool form of the `19` side conditions of `dp_static_idx_eq` (one `rfl` instead of `19` tactic blocks). -/
def w14DBF_idxOk (idx : Nat) : Bool :=
  decide (idx < 225 ∧ idx ≠ 1 ∧ idx ≠ 13 ∧ idx ≠ 29 ∧ idx ≠ 44 ∧ idx ≠ 66 ∧ idx ≠ 76 ∧ idx ≠ 100 ∧ idx ≠ 134 ∧
    idx ≠ 148 ∧ idx ≠ 160 ∧ idx ≠ 171 ∧ idx ≠ 181 ∧ idx ≠ 195 ∧ idx ≠ 207 ∧ idx ≠ 216 ∧ idx ≠ 221 ∧ idx ≠ 223 ∧
    idx ≠ 224)

/-- Closed-form single-iteration cycle bound for `w14_dp_loop_at`. -/
def w14DPLoopIterCy (cBound cBound2 : Nat → Nat) (b2 beta : Nat) : Nat :=
  localLLLBudget + w14DualHkzBudget cBound2 beta + ((List.range' 2 (b2 - 1)).map cBound).sum +
  W6_C_RED_TEST + W6_C_LOV34 + W6_C_SWAP + W6_C_RED_TEST + 40 * b2 + 10000


macro "w14db2_at " n:num : tactic => `(tactic| (refine (bv64_add_sext12_nat (off := $n) (by decide)).trans ?_; refine congrArg (BitVec.ofNat 64) ?_; omega))

/-! ## Section 0: `m = 1` Fast Path for `w14DualHkzCode` (`0..6 → 20..27 → 33..34`) -/

private theorem hkz_m1_static_eq (entryBase idx : Nat) (hidx : idx < 35)
    (h15 : idx ≠ 15) (h28 : idx ≠ 28) :
    (w14DualHkzCode entryBase)[idx]'(by rw [w14DualHkzCode_length]; omega) =
      (w14DualHkzCode 0)[idx]'(by rw [w14DualHkzCode_length]; omega) := by
  by_cases c0 : idx < 15
  · exact hkz_p0_idx_eq entryBase idx c0
  · by_cases c1 : idx < 28
    · exact hkz_p1_idx_eq entryBase idx (by omega) c1
    · exact hkz_p2_idx_eq entryBase idx (by omega) hidx

/-- `m = 1` fast path of `w14DualHkzCode` (`17` steps/cycles, zero basis writes). -/
theorem w14_dual_hkz_m1_at {maxDim S a b p k pos : Nat} {cfg1 : W6Config}
    {s0 : State} {retPC : Word}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hpos : pos ≤ 1024)
    (hslHkz : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualHkz) (w14DualHkzCode (w14EntryBase cfg1)))
    (hpc : s0.pc = pcAt (w14EntryBase cfg1 + w14OffDualHkz))
    (hra : s0.getReg .x1 = retPC) (halign : retPC.toNat % 4 = 0)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 pos)
    (hx11 : s0.getReg .x11 = 1#64)
    (hx28 : s0.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx29 : s0.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b)) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    ∃ sf : State,
      Cps (w6Image cfg1) (some regs1) s0 sf 17 17 ∧
      sf.pc = (retPC &&& ~~~1#64) ∧
      sf.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      sf.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      sf.getReg .x30 = s0.getReg .x30 ∧
      (∀ addr, addr < 2 ^ 64 →
        addr ≠ heap1 + W6_BASE_OFF + 312 → addr ≠ heap1 + W6_BASE_OFF + 320 →
        addr ≠ heap1 + W6_BASE_OFF + 264 → addr ≠ heap1 + W6_BASE_OFF + 272 →
        addr ≠ heap1 + W6_BASE_OFF + 344 →
        rdW sf addr = rdW s0 addr) := by
  intro heap1 regs1
  let base := w14EntryBase cfg1 + w14OffDualHkz
  have hb40 : base < 2 ^ 40 := by have := hw.hs1.entry_lt_2p20; unfold base w14OffDualHkz; omega
  have hlt64_c : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → heap1 + W6_BASE_OFF + off < 2 ^ 64 := fun off hoff => by
    have h1 := hw.w14_space_lt hkp hp
    have h2 : W6_BASE_OFF + off < w14TotalScratchBytes := by
      unfold w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF CA_BASE_OFF W6_BASE_OFF CA_GUARD_BYTES; omega
    have h3 : heap1 = w6Heap cfg1 p k a b := rfl
    omega
  have hf : ∀ idx (hidx : idx < 35) (h15 : idx ≠ 15) (h28 : idx ≠ 28) (st : State),
      st.pc = pcAt (base + idx) →
      fetchAt (w6Image cfg1) st.pc = some ((w14DualHkzCode 0)[idx]'(by rw [w14DualHkzCode_length]; omega)) := fun idx hidx h15 h28 st hst => by
    have h := fetch_of_slice hslHkz (k := idx) (by rw [w14DualHkzCode_length]; omega) hst
    rwa [hkz_m1_static_eq (w14EntryBase cfg1) idx hidx h15 h28] at h
  -- `0..3`: save `ra, pos, m=1, r=1`
  obtain ⟨s1, r0, hp1, hw0, hfr0, hr0⟩ := step_sd_buf_ex (regions := regs1) (hf 0 w14dec w14dec w14dec s0 (by simpa only [Nat.add_zero] using hpc))
    (by simpa only [Nat.add_zero] using hpc) (dp_ctrl_buf hw hkp hp 312 w14dec w14dec true) (i := 0) w14dec
    (by rw [hx28, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat w14dec)
  obtain ⟨s2, r1, hp2, hw1, hfr1, hr1⟩ := step_sd_buf_ex (regions := regs1) (hf 1 w14dec w14dec w14dec s1 hp1) hp1
    (dp_ctrl_buf hw hkp hp 320 w14dec w14dec true) (i := 0) w14dec
    (by rw [hr0 .x28, hx28, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat w14dec)
  obtain ⟨s3, r2, hp3, hw2, hfr2, hr2⟩ := step_sd_buf_ex (regions := regs1) (hf 2 w14dec w14dec w14dec s2 (by simpa only [Nat.add_assoc, base] using hp2))
    (by simpa only [Nat.add_assoc, base] using hp2) (dp_ctrl_buf hw hkp hp 264 w14dec w14dec true) (i := 0) w14dec
    (by rw [hr1 .x28, hr0 .x28, hx28, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat w14dec)
  obtain ⟨s4, r3, hp4, hw3, hfr3, hr3⟩ := step_sd_buf_ex (regions := regs1) (hf 3 w14dec w14dec w14dec s3 (by simpa only [Nat.add_assoc, base] using hp3))
    (by simpa only [Nat.add_assoc, base] using hp3) (dp_ctrl_buf hw hkp hp 272 w14dec w14dec true) (i := 0) w14dec
    (by rw [hr2 .x28, hr1 .x28, hr0 .x28, hx28, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat w14dec)
  -- `4..6 → 20`: `r = 1 < 2` branches to `20`!
  obtain ⟨s5, r4, hp5, hm5, hx6_5, hr4⟩ := step_ld_buf_ex (regions := regs1) (hf 4 w14dec w14dec w14dec s4 (by simpa only [Nat.add_assoc, base] using hp4))
    (by simpa only [Nat.add_assoc, base] using hp4) (dp_ctrl_buf hw hkp hp 272 w14dec w14dec false) (i := 0) w14dec
    (by rw [hr3 .x28, hr2 .x28, hr1 .x28, hr0 .x28, hx28, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat w14dec) w14dec
  obtain ⟨s6, r5, hp6, hm6, hx5_6, hr5⟩ := step_li12_ex (regions := regs1) (hf 5 w14dec w14dec w14dec s5 (by simpa only [Nat.add_assoc, base] using hp5))
    (by simpa only [Nat.add_assoc, base] using hp5) w14dec
  have hx6_s6 : s6.getReg .x6 = 1#64 := by
    rw [hr5 .x6 w14dec, hx6_5, Nat.mul_zero, Nat.add_zero, show heap1 + W6_BASE_OFF + 272 = heap1 + W6_BASE_OFF + 272 + 8 * 0 by omega,
        hw3, hr2 .x11, hr1 .x11, hr0 .x11, hx11]
  obtain ⟨s7, r6, hp7, hm7, hr6⟩ := step_blt_taken_ex (regions := regs1) (hf 6 w14dec w14dec w14dec s6 (by simpa only [Nat.add_assoc, base] using hp6))
    (by simpa only [Nat.add_assoc, base] using hp6)
    (by rw [hx6_s6, hx5_6]; decide) (dp_pcAt_br base hb40 w14dec w14dec)
  have hx28_s7 : s7.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) :=
    (hr6 .x28).trans ((hr5 .x28 w14dec).trans ((hr4 .x28 w14dec).trans ((hr3 .x28).trans ((hr2 .x28).trans ((hr1 .x28).trans ((hr0 .x28).trans hx28))))))
  have hms7_s4 : s7.mem = s4.mem := hm7.trans (hm6.trans hm5)
  -- `20..22`: `CTRL_DP_SR_I := pos + 2`
  obtain ⟨s8, r20, hp8, hm8, hx5_8, hr8⟩ := step_ld_buf_ex (regions := regs1) (hf 20 w14dec w14dec w14dec s7 hp7) hp7
    (dp_ctrl_buf hw hkp hp 320 w14dec w14dec false) (i := 0) w14dec
    (by rw [hx28_s7, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat w14dec) w14dec
  obtain ⟨s9, r21, hp9, hm9, hx5_9, hr9⟩ := step_addi_ex (regions := regs1) (hf 21 w14dec w14dec w14dec s8 (by simpa only [Nat.add_assoc, base] using hp8))
    (by simpa only [Nat.add_assoc, base] using hp8) w14dec
  obtain ⟨s10, r22, hp10, hw22, hfr22, hr10⟩ := step_sd_buf_ex (regions := regs1) (hf 22 w14dec w14dec w14dec s9 (by simpa only [Nat.add_assoc, base] using hp9))
    (by simpa only [Nat.add_assoc, base] using hp9) (dp_ctrl_buf hw hkp hp 344 w14dec w14dec true) (i := 0) w14dec
    (by rw [hr9 .x28 w14dec, hr8 .x28 w14dec, hx28_s7, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat w14dec)
  -- `23..27 → 33`: `pos + 2 ≥ pos + 1` branches to `33`!
  have hx28_s10 : s10.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) :=
    (hr10 .x28).trans ((hr9 .x28 w14dec).trans ((hr8 .x28 w14dec).trans hx28_s7))
  obtain ⟨s11, r23, hp11, hm11, hx10_11, hr11⟩ := step_ld_buf_ex (regions := regs1) (hf 23 w14dec w14dec w14dec s10 (by simpa only [Nat.add_assoc, base] using hp10))
    (by simpa only [Nat.add_assoc, base] using hp10) (dp_ctrl_buf hw hkp hp 344 w14dec w14dec false) (i := 0) w14dec
    (by rw [hx28_s10, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat w14dec) w14dec
  obtain ⟨s12, r24, hp12, hm12, hx5_12, hr12⟩ := step_ld_buf_ex (regions := regs1) (hf 24 w14dec w14dec w14dec s11 (by simpa only [Nat.add_assoc, base] using hp11))
    (by simpa only [Nat.add_assoc, base] using hp11) (dp_ctrl_buf hw hkp hp 320 w14dec w14dec false) (i := 0) w14dec
    (by rw [hr11 .x28 w14dec, hx28_s10, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat w14dec) w14dec
  obtain ⟨s13, r25, hp13, hm13, hx6_13, hr13⟩ := step_ld_buf_ex (regions := regs1) (hf 25 w14dec w14dec w14dec s12 (by simpa only [Nat.add_assoc, base] using hp12))
    (by simpa only [Nat.add_assoc, base] using hp12) (dp_ctrl_buf hw hkp hp 264 w14dec w14dec false) (i := 0) w14dec
    (by rw [hr12 .x28 w14dec, hr11 .x28 w14dec, hx28_s10, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat w14dec) w14dec
  obtain ⟨s14, r26, hp14, hm14, hx5_14, hr14⟩ := step_add_ex (regions := regs1) (hf 26 w14dec w14dec w14dec s13 (by simpa only [Nat.add_assoc, base] using hp13))
    (by simpa only [Nat.add_assoc, base] using hp13) w14dec
  have hpos_rd : rdW s4 (heap1 + W6_BASE_OFF + 320) = BitVec.ofNat 64 pos := by
    rw [hfr3 _ (hlt64_c 320 w14dec) (by omega), hfr2 _ (hlt64_c 320 w14dec) (by omega),
        show heap1 + W6_BASE_OFF + 320 = heap1 + W6_BASE_OFF + 320 + 8 * 0 by omega, hw1, hr0 .x10, hx10]
  have hm_rd : rdW s4 (heap1 + W6_BASE_OFF + 264) = 1#64 := by
    rw [hfr3 _ (hlt64_c 264 w14dec) (by omega),
        show heap1 + W6_BASE_OFF + 264 = heap1 + W6_BASE_OFF + 264 + 8 * 0 by omega, hw2, hr1 .x11, hr0 .x11, hx11]
  have hx10_14 : s14.getReg .x10 = BitVec.ofNat 64 (pos + 2) := by
    rw [hr14 .x10 w14dec, hr13 .x10 w14dec, hr12 .x10 w14dec, hx10_11, Nat.mul_zero, Nat.add_zero,
        show heap1 + W6_BASE_OFF + 344 = heap1 + W6_BASE_OFF + 344 + 8 * 0 by omega, hw22, hx5_9, hx5_8, Nat.mul_zero, Nat.add_zero,
        show rdW s7 _ = rdW s4 _ by unfold rdW MachineState.getMem; rw [hms7_s4], hpos_rd, dp_signExtend12_lit _ (by decide), bv64_add]
  have hx5_14v : s14.getReg .x5 = BitVec.ofNat 64 (pos + 1) := by
    rw [hx5_14, hr13 .x5 w14dec, hx5_12, hx6_13, Nat.mul_zero, Nat.add_zero,
        show rdW s11 _ = rdW s10 _ by unfold rdW MachineState.getMem; rw [hm11],
        show rdW s12 _ = rdW s10 _ by unfold rdW MachineState.getMem; rw [hm12, hm11],
        hfr22 _ (hlt64_c 320 w14dec) (by omega), hfr22 _ (hlt64_c 264 w14dec) (by omega),
        show rdW s9 _ = rdW s4 _ by unfold rdW MachineState.getMem; rw [hm9, hm8, hms7_s4],
        hpos_rd, show rdW s9 (heap1 + W6_BASE_OFF + 264) = rdW s4 (heap1 + W6_BASE_OFF + 264) by unfold rdW MachineState.getMem; rw [hm9, hm8, hms7_s4],
        hm_rd]; exact bv64_add pos 1
  obtain ⟨s15, r27, hp15, hm15, hr15⟩ := step_bge_taken_ex (regions := regs1) (hf 27 w14dec w14dec w14dec s14 (by simpa only [Nat.add_assoc, base] using hp14))
    (by simpa only [Nat.add_assoc, base] using hp14)
    (by rw [hx10_14, hx5_14v, bv64_toInt_small (by omega), bv64_toInt_small (by omega)]; omega)
    (dp_pcAt_br base hb40 w14dec w14dec)
  -- `33..34`: restore `ra` and return!
  have hx28_s15 : s15.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) :=
    (hr15 .x28).trans ((hr14 .x28 w14dec).trans ((hr13 .x28 w14dec).trans ((hr12 .x28 w14dec).trans ((hr11 .x28 w14dec).trans hx28_s10))))
  obtain ⟨s16, r33, hp16, hm16, hx1_16, hr16⟩ := step_ld_buf_ex (regions := regs1) (hf 33 w14dec w14dec w14dec s15 hp15) hp15
    (dp_ctrl_buf hw hkp hp 312 w14dec w14dec false) (i := 0) w14dec
    (by rw [hx28_s15, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat w14dec) w14dec
  have hx1_v : s16.getReg .x1 = retPC := by
    rw [hx1_16, Nat.mul_zero, Nat.add_zero,
        show rdW s15 _ = rdW s10 _ by unfold rdW MachineState.getMem; rw [hm15, hm14, hm13, hm12, hm11],
        hfr22 _ (hlt64_c 312 w14dec) (by omega),
        show rdW s9 _ = rdW s4 _ by unfold rdW MachineState.getMem; rw [hm9, hm8, hms7_s4],
        hfr3 _ (hlt64_c 312 w14dec) (by omega), hfr2 _ (hlt64_c 312 w14dec) (by omega), hfr1 _ (hlt64_c 312 w14dec) (by omega),
        show heap1 + W6_BASE_OFF + 312 = heap1 + W6_BASE_OFF + 312 + 8 * 0 by omega, hw0, hra]
  obtain ⟨sf, r34, hpf, hmf, hrf⟩ := step_jalr_x0_ex (regions := regs1) (targetPc := retPC &&& ~~~1#64) (hf 34 w14dec w14dec w14dec s16 (by simpa only [Nat.add_assoc, base] using hp16))
    (by simpa only [Nat.add_assoc, base] using hp16)
    (by rw [hx1_v, sext12_zero, BitVec.add_zero])
  refine ⟨sf, guardedRuns_to_cps ((((((((((((((((r0.thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r20).thenDo r21).thenDo r22).thenDo r23).thenDo r24).thenDo r25).thenDo r26).thenDo r27).thenDo r33).thenDo r34),
    hpf,
    (hrf .x28).trans ((hr16 .x28 w14dec).trans hx28_s15),
    (hrf .x29).trans ((hr16 .x29 w14dec).trans ((hr15 .x29).trans ((hr14 .x29 w14dec).trans ((hr13 .x29 w14dec).trans ((hr12 .x29 w14dec).trans ((hr11 .x29 w14dec).trans ((hr10 .x29).trans ((hr9 .x29 w14dec).trans ((hr8 .x29 w14dec).trans ((hr6 .x29).trans ((hr5 .x29 w14dec).trans ((hr4 .x29 w14dec).trans ((hr3 .x29).trans ((hr2 .x29).trans ((hr1 .x29).trans ((hr0 .x29).trans hx29)))))))))))))))),
    (hrf .x30).trans ((hr16 .x30 w14dec).trans ((hr15 .x30).trans ((hr14 .x30 w14dec).trans ((hr13 .x30 w14dec).trans ((hr12 .x30 w14dec).trans ((hr11 .x30 w14dec).trans ((hr10 .x30).trans ((hr9 .x30 w14dec).trans ((hr8 .x30 w14dec).trans ((hr6 .x30).trans ((hr5 .x30 w14dec).trans ((hr4 .x30 w14dec).trans ((hr3 .x30).trans ((hr2 .x30).trans ((hr1 .x30).trans (hr0 .x30)))))))))))))))),
    fun addr ha h312 h320 h264 h272 h344 => by
      rw [show rdW sf addr = rdW s10 addr by unfold rdW MachineState.getMem; rw [hmf, hm16, hm15, hm14, hm13, hm12, hm11],
          hfr22 addr ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h344),
          show rdW s9 addr = rdW s4 addr by unfold rdW MachineState.getMem; rw [hm9, hm8, hms7_s4],
          hfr3 addr ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h272),
          hfr2 addr ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h264),
          hfr1 addr ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h320),
          hfr0 addr ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h312)]⟩

/-! ## Section 1: Half-2 Primal-HKZ (`w14_dp_hkz2_at`, `118..144 → 145`) -/

/-- Half-2 Primal-HKZ loop (`118..144 → 145`): runs `hChild.call (pos + i) (s_len - i)` for
`i = m .. s_len - 2` (`2 ≤ s_len - i ≤ b2`), exiting at `base + 145` with `x4 = w6StackAddr heap1 (sp - 1) 0`! -/
theorem w14DB1_cps_refl (image : Image) (regions : Option MemoryRegions) (s : State) :
    Cps image regions s s 0 0 := by
  intro fuel
  rw [Nat.zero_add]
  exact (charge_zero (execute image fuel s regions)).symm

theorem w14DB1_fp_refl (heap sp : Nat) (s : State) : W6FramePreserved heap sp s s :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem w14DB1_list_sum_range (g : Nat → Nat) (m : Nat) :
    ((List.range m).map g).sum = ∑ j ∈ Finset.range m, g j := by
  induction m with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem w14DB1_sum_rev (f : Nat → Nat) (b2 : Nat) (hb : 1 ≤ b2) :
    ((List.range (b2 - 1)).map fun j => f (b2 - j)).sum = ((List.range' 2 (b2 - 1)).map f).sum := by
  obtain ⟨n, rfl⟩ : ∃ n, b2 = n + 1 := ⟨b2 - 1, by omega⟩
  rw [Nat.add_sub_cancel, List.range'_eq_map_range, List.map_map, w14DB1_list_sum_range,
    w14DB1_list_sum_range]
  have hr := Finset.sum_range_reflect (fun j => f (j + 2)) n
  refine Eq.trans ?_ (hr.trans ?_)
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    refine congrArg f ?_
    omega
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Function.comp]
    refine congrArg f ?_
    omega



theorem w14DBF_L16_lt : ∀ c ∈ w14DBF_L16, c < 64 := by decide

theorem w14DBF_sub7 : ∀ c ∈ ([CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_TMP0, CTRL_TMP1, CTRL_TMP2, CTRL_RA_SAVE] : List Nat),
    c ∈ w14DBF_L16 := by decide
theorem w14DBF_sub16 : ∀ c ∈ ([CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_TMP0, CTRL_TMP1, CTRL_TMP2, CTRL_RA_SAVE,
    CTRL_DP_M, CTRL_DP_R, CTRL_DP_SSTART, CTRL_DP_SVP_RA, CTRL_DP_HKZ_RA, CTRL_DP_A, CTRL_DP_Q, CTRL_DP_KP, CTRL_DP_SR_I] : List Nat),
    c ∈ w14DBF_L16 := by decide
theorem w14DBF_sub3 : ∀ c ∈ ([CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES] : List Nat), c ∈ w14DBF_L16 := by decide
theorem w14DBF_sub2a : ∀ c ∈ ([CTRL_TMP0, CTRL_RA_SAVE] : List Nat), c ∈ w14DBF_L16 := by decide
theorem w14DBF_sub2b : ∀ c ∈ ([CTRL_MODE, CTRL_RET_PC] : List Nat), c ∈ w14DBF_L16 := by decide

theorem w14DBF_sp_ne : ∀ c ∈ w14DBF_L16, CTRL_SP * 8 ≠ c * 8 := by decide

theorem w14DBF_stk_ne (sp1 f : Nat) : ∀ c ∈ w14DBF_L16, W6_STACK_OFF + (sp1 * W6_FRAME_WORDS + f) * 8 ≠ c * 8 := by
  intro c hc
  have h1 := w14DBF_L16_lt c hc
  have h2 : W6_STACK_OFF = 512 := rfl
  omega

theorem w14DBF_cat_ne {off sp1 : Nat}
    (hcat : off ∈ ([CTRL_OUTER_T * 8, CTRL_OUTER_I * 8, CTRL_N * 8, CTRL_HEAP * 8, CTRL_PHASE * 8] : List Nat) ∨
      (W6_STACK_OFF ≤ off ∧ off < W6_STACK_OFF + sp1 * W6_FRAME_WORDS * 8) ∨ (W6_CE_OFF ≤ off ∧ off < W6_B_OFF)) :
    ∀ c ∈ w14DBF_L16, off ≠ c * 8 := by
  intro c hc
  have h1 := w14DBF_L16_lt c hc
  have h512 : W6_STACK_OFF = 512 := rfl
  have h9480 : W6_CE_OFF = 9480 := rfl
  have hct : ∀ c ∈ ([CTRL_OUTER_T * 8, CTRL_OUTER_I * 8, CTRL_N * 8, CTRL_HEAP * 8, CTRL_PHASE * 8] : List Nat),
      ∀ d ∈ w14DBF_L16, c ≠ d * 8 := by decide
  rcases hcat with h | ⟨h2a, _⟩ | ⟨h3a, _⟩
  · exact hct off h c hc
  · omega
  · omega



theorem w14DBF_code0_eq : w14SolveBlockTopDPCode 0 0 0 = w14DBF_code0lit := rfl

theorem w14DBF_code0_len : w14DBF_code0lit.length = 225 := rfl


theorem w14DBF_idxOk_lt {idx : Nat} (hc : w14DBF_idxOk idx = true) :
    idx < w14DBF_code0lit.length := by
  unfold w14DBF_idxOk at hc
  have hP := of_decide_eq_true hc
  rw [w14DBF_code0_len]; exact hP.1

theorem w14DBF_fetch_state {cfg1 : W6Config} {b2 tInner : Nat}
    (hslTop : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTopDP) (w14SolveBlockTopDPCode (w14EntryBase cfg1) b2 tInner))
    (idx : Nat) (hc : w14DBF_idxOk idx = true) (st : State)
    (hst : st.pc = pcAt (w14EntryBase cfg1 + w14OffTopDP + idx)) :
    fetchAt (w6Image cfg1) st.pc = some (w14DBF_code0lit[idx]'(w14DBF_idxOk_lt hc)) := by
  have hlt := w14DBF_idxOk_lt hc
  unfold w14DBF_idxOk at hc
  obtain ⟨hidx, h1, h13, h29, h44, h66, h76, h100, h134, h148, h160, h171, h181, h195, h207, h216, h221, h223, h224⟩ :=
    of_decide_eq_true hc
  have h := fetch_of_slice hslTop (k := idx) (by rw [w14SolveBlockTopDPCode_length]; omega) hst
  rw [dp_static_idx_eq (w14EntryBase cfg1) b2 tInner idx hidx h1 h13 h29 h44 h66 h76 h100 h134 h148 h160 h171 h181 h195 h207 h216 h221 h223 h224] at h
  rw [List.getElem_of_eq w14DBF_code0_eq] at h
  exact h

theorem w14_dp_hkz2_at {maxDim S a b p k n pos s_len b2 tInner m sp : Nat} {cfg1 : W6Config}
    {cBound : Nat → Nat}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hs2 : 2 ≤ s_len) (hs175 : s_len ≤ 175) (hstop : pos + s_len ≤ n)
    (hb2 : 2 ≤ b2) (hm1 : 1 ≤ m) (hmb : m + b2 = s_len) (hsp1 : 1 ≤ sp) (hsp5 : sp ≤ 5)
    (hChild : W6ChildSpec cfg1 maxDim S a b p k n sp b2 cBound)
    (hslTop : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTopDP) (w14SolveBlockTopDPCode (w14EntryBase cfg1) b2 tInner))
    (st0 : Core.State n n) (vals0 : Heap) (s0 : State)
    (hpc : s0.pc = pcAt (w14EntryBase cfg1 + w14OffTopDP + 118))
    (hx28 : s0.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx29 : s0.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hslot2 : s0.getMem (slotAddress (w6Heap cfg1 p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN : s0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hsp_m : s0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hfr_pos : s0.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 0) = BitVec.ofNat 64 pos)
    (hfr_s : s0.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 1) = BitVec.ofNat 64 s_len)
    (hfr_i0 : s0.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 7) = BitVec.ofNat 64 m)
    (hreal : Realizes s0 (w6Heap cfg1 p k a b) vals0)
    (hview : Controller64.NativeView (project vals0) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants vals0)
    (hred0 : PrefixSizeReduced st0.b (pos + m))
    (hce : W6CEValid s0 (w6Heap cfg1 p k a b) b2) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    let base := w14EntryBase cfg1 + w14OffTopDP
    let hkz2Cy := ((List.range' 2 (b2 - 1)).map cBound).sum
    ∃ t stp cy valsOut stOut,
      Cps (w6Image cfg1) (some regs1) s0 t stp cy ∧
      t.pc = pcAt (base + 145) ∧
      t.getReg .x4 = w6StackAddr heap1 (sp - 1) 0 ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      t.getReg .x30 = s0.getReg .x30 ∧
      Realizes t heap1 valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      PrefixSizeReduced stOut.b (pos + s_len) ∧
      (∀ bound (hb1 : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan st0.b stOut.b (pos + m) (bound - (pos + m))) ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos + m ∨ pos + s_len ≤ j.1) → D stOut j = D st0 j) ∧
      (∀ i, m ≤ i → i < s_len - 1 → W6ApproxSVP stOut (pos + i) (s_len - i)) ∧
      t.getMem (w6CtrlAddr heap1 CTRL_SP) = BitVec.ofNat 64 sp ∧
      (∀ f < 16, f ≠ 7 → t.getMem (w6StackAddr heap1 (sp - 1) f) = s0.getMem (w6StackAddr heap1 (sp - 1) f)) ∧
      W14DPPreserved heap1 (sp - 1) s0 t ∧
      stp ≤ hkz2Cy + 40 * b2 + 20 ∧
      cy ≤ hkz2Cy + 40 * b2 + 20 := by
  intro heap1 regs1 base hkz2Cy
  have hb40 : base < 2 ^ 40 := by have := hw.hs1.entry_lt_2p20; unfold base w14OffTopDP; omega
  have hsp_lt := (hw.hs1.layout_facts hkp hp).2.2.2.1
  have hfr_ok : ∀ f < 16, W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8 + 8 ≤ W6_EXTRA_BYTES ∧
      (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8) % 8 = 0 := fun f hf =>
    dp_stack_off_ok (sp1 := sp - 1) (field := f) (by omega) hf
  have hlt64_c : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → heap1 + W6_BASE_OFF + off < 2 ^ 64 := fun off hoff => by
    have h1 := hw.w14_space_lt hkp hp
    have h2 : W6_BASE_OFF + off < w14TotalScratchBytes := by
      unfold w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF CA_BASE_OFF W6_BASE_OFF CA_GUARD_BYTES; omega
    have h3 : heap1 = w6Heap cfg1 p k a b := rfl
    omega
  have hfst : ∀ idx (hc : w14DBF_idxOk idx = true) (st : State),
      st.pc = pcAt (base + idx) →
      fetchAt (w6Image cfg1) st.pc = some (w14DBF_code0lit[idx]'(w14DBF_idxOk_lt hc)) :=
    fun idx hc st hst => w14DBF_fetch_state hslTop idx hc st hst
  have hfa : ∀ idx (hc : w14DBF_idxOk idx = true),
      fetchAt (w6Image cfg1) (pcAt (base + idx)) = some (w14DBF_code0lit[idx]'(w14DBF_idxOk_lt hc)) :=
    fun idx hc => hfst idx hc { s0 with pc := pcAt (base + idx) } rfl
  -- Induction on `d = i - m ∈ [0 .. b2 - 1]`:
  have hloop : ∀ d, d ≤ b2 - 1 →
      ∃ u stP cyP vals st,
        Cps (w6Image cfg1) (some regs1) s0 u stP cyP ∧
        u.pc = pcAt (base + 118) ∧
        u.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
        u.getReg .x29 = BitVec.ofNat 64 heap1 ∧
        u.getReg .x30 = s0.getReg .x30 ∧
        Realizes u heap1 vals ∧
        Controller64.NativeView (project vals) st ∧
        TargetBounds.Boundary st ∧
        CellLovasz64.Constants vals ∧
        PrefixSizeReduced st.b (if d = 0 then pos + m else pos + m + d + 1) ∧
        (∀ bound (hb1 : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan st0.b st.b (pos + m) (bound - (pos + m))) ∧
        Hex.GramSchmidt.Int.gramDet st.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
        (∀ v, Hex.Matrix.memLattice st.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
        (∀ j : Fin (n + 1), (j.1 ≤ pos + m ∨ pos + s_len ≤ j.1) → D st j = D st0 j) ∧
        (∀ i, m ≤ i → i < m + d → W6ApproxSVP st (pos + i) (s_len - i)) ∧
        u.getMem (w6CtrlAddr heap1 CTRL_SP) = BitVec.ofNat 64 sp ∧
        u.getMem (w6StackAddr heap1 (sp - 1) 7) = BitVec.ofNat 64 (m + d) ∧
        (∀ f < 16, f ≠ 7 → u.getMem (w6StackAddr heap1 (sp - 1) f) = s0.getMem (w6StackAddr heap1 (sp - 1) f)) ∧
        W14DPPreserved heap1 (sp - 1) s0 u ∧
        stP ≤ ((List.range d).map fun j => cBound (b2 - j) + 40).sum ∧
        cyP ≤ ((List.range d).map fun j => cBound (b2 - j) + 40).sum := by
    intro d
    induction d with
    | zero =>
      intro _
      exact ⟨s0, 0, 0, vals0, st0, w14DB1_cps_refl _ _ _, hpc, hx28, hx29, rfl, hreal, hview, hbdry, hconst,
        by simpa using hred0, fun bound hb1 hb2' => BlockSubspaceSpan.refl st0.b (pos + m) (bound - (pos + m)) (by omega), rfl, fun _ => Iff.rfl,
        fun _ _ => rfl, fun i hi1 hi2 => by omega, hsp_m, by simpa using hfr_i0, fun _ _ _ => rfl,
        W14DPPreserved.refl _ _ _, le_rfl, le_rfl⟩
    | succ d' ih =>
      intro hd
      obtain ⟨u, stP, cyP, vals, st, cPrev, hpu, hx28u, hx29u, hx30u, hrealu, hviewu, hbdryu, hconstu, hredu,
              hspanu, hgdu, hlatu, hDoutu, hsvpu, hspu, hfriu, hfr_othu, hfpu, hstP, hcyP⟩ := ih (by omega)
      let iCur := m + d'
      -- `118..123`: load frame pointer `x4`
      obtain ⟨u1, rFr1, hp1, hm1, _, hx4_1, hr1⟩ :=
        w14_dp_load_frame_x4_at hw hkp hp hsp1 (by omega) (idx := base + 118)
          (hfa 118 rfl)
          (hfa 119 rfl)
          (hfa 120 rfl)
          (hfa 121 rfl)
          (hfa 122 rfl)
          (hfa 123 rfl)
          hpu hx28u hspu
      have hstack_rd : ∀ f < 16, rdW u1 (heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8)) =
          u.getMem (w6StackAddr heap1 (sp - 1) f) := fun f _ => by
        unfold rdW MachineState.getMem; rw [hm1, dp_stack_addr_eq]
      -- `124..128`: load `pos, s_len, iCur`, check `iCur < s_len - 1`:
      obtain ⟨u2, r124, hp2, hm2, hx5_2, hr2⟩ := step_ld_buf_ex (regions := regs1) (hfst 124 rfl u1 (by simpa only [Nat.add_assoc, base] using hp1))
        (by simpa only [Nat.add_assoc, base] using hp1) (dp_ctrl_buf hw hkp hp _ (hfr_ok 0 w14dec).1 (hfr_ok 0 w14dec).2 false) (i := 0) w14dec
        (by rw [hx4_1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat w14dec) w14dec
      obtain ⟨u3, r125, hp3, hm3, hx6_3, hr3⟩ := step_ld_buf_ex (regions := regs1) (hfst 125 rfl u2 (by simpa only [Nat.add_assoc, base] using hp2))
        (by simpa only [Nat.add_assoc, base] using hp2) (dp_ctrl_buf hw hkp hp _ (hfr_ok 1 w14dec).1 (hfr_ok 1 w14dec).2 false) (i := 0) w14dec
        (by rw [hr2 .x4 w14dec, hx4_1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (off := 8) w14dec).trans ?_; refine congrArg (BitVec.ofNat 64) ?_; omega) w14dec
      obtain ⟨u4, r126, hp4, hm4, hx10_4, hr4⟩ := step_ld_buf_ex (regions := regs1) (hfst 126 rfl u3 (by simpa only [Nat.add_assoc, base] using hp3))
        (by simpa only [Nat.add_assoc, base] using hp3) (dp_ctrl_buf hw hkp hp _ (hfr_ok 7 w14dec).1 (hfr_ok 7 w14dec).2 false) (i := 0) w14dec
        (by rw [hr3 .x4 w14dec, hr2 .x4 w14dec, hx4_1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (off := 56) w14dec).trans ?_; refine congrArg (BitVec.ofNat 64) ?_; omega) w14dec
      obtain ⟨u5, r127, hp5, hm5, hx11_5, hr5⟩ := step_addi_ex (regions := regs1) (hfst 127 rfl u4 (by simpa only [Nat.add_assoc, base] using hp4))
        (by simpa only [Nat.add_assoc, base] using hp4) w14dec
      have hmu5 : u5.mem = u.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
      have hx5_v : u5.getReg .x5 = BitVec.ofNat 64 pos := by
        rw [hr5 .x5 w14dec, hr4 .x5 w14dec, hr3 .x5 w14dec, hx5_2, Nat.mul_zero, Nat.add_zero, hstack_rd 0 w14dec, hfr_othu 0 w14dec w14dec, hfr_pos]
      have hx6_v : u5.getReg .x6 = BitVec.ofNat 64 s_len := by
        rw [hr5 .x6 w14dec, hr4 .x6 w14dec, hx6_3, Nat.mul_zero, Nat.add_zero,
            show rdW u2 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hm2], hstack_rd 1 w14dec, hfr_othu 1 w14dec w14dec, hfr_s]
      have hx10_v : u5.getReg .x10 = BitVec.ofNat 64 iCur := by
        rw [hr5 .x10 w14dec, hx10_4, Nat.mul_zero, Nat.add_zero,
            show rdW u3 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hm3, hm2], hstack_rd 7 w14dec, hfriu]
      have hx11_v : u5.getReg .x11 = BitVec.ofNat 64 (s_len - 1) := by
        rw [hx11_5, hr4 .x6 w14dec, hx6_3, Nat.mul_zero, Nat.add_zero,
            show rdW u2 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hm2], hstack_rd 1 w14dec, hfr_othu 1 w14dec w14dec, hfr_s, dp_add_neg1 s_len (by omega) (by omega)]
      obtain ⟨u6, r128, hp6, hm6, hr6⟩ := step_bge_nt_ex (regions := regs1) (hfst 128 rfl u5 (by simpa only [Nat.add_assoc, base] using hp5))
        (by simpa only [Nat.add_assoc, base] using hp5)
        (by rw [hx10_v, hx11_v, bv64_toInt_small (by omega), bv64_toInt_small (by omega)]; dsimp only [iCur]; omega)
      -- `129..134`: store `CTRL_CUR_POS := pos + iCur`, `CTRL_CUR_S := s_len - iCur`, `CTRL_CUR_IS_TOP := 0`, JAL `LBL_fn_solve_block`!
      obtain ⟨u7, r129, hp7, hm7, hx12_7, hr7⟩ := step_add_ex (regions := regs1) (hfst 129 rfl u6 (by simpa only [Nat.add_assoc, base] using hp6))
        (by simpa only [Nat.add_assoc, base] using hp6) w14dec
      have hx28_u7 : u7.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) :=
        (hr7 .x28 w14dec).trans ((hr6 .x28).trans ((hr5 .x28 w14dec).trans ((hr4 .x28 w14dec).trans ((hr3 .x28 w14dec).trans ((hr2 .x28 w14dec).trans ((hr1 .x28 w14dec w14dec w14dec).trans hx28u))))))
      obtain ⟨u8, r130, hp8, hwu8, hfu8, hr8⟩ := step_sd_buf_ex (regions := regs1) (hfst 130 rfl u7 (by simpa only [Nat.add_assoc, base] using hp7))
        (by simpa only [Nat.add_assoc, base] using hp7) (dp_ctrl_buf hw hkp hp 64 w14dec w14dec true) (i := 0) w14dec
        (by rw [hx28_u7, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat w14dec)
      obtain ⟨u9, r131, hp9, hm9, hx13_9, hr9⟩ := step_sub_ex (regions := regs1) (hfst 131 rfl u8 (by simpa only [Nat.add_assoc, base] using hp8))
        (by simpa only [Nat.add_assoc, base] using hp8) w14dec
      obtain ⟨u10, r132, hp10, hwu10, hfu10, hr10⟩ := step_sd_buf_ex (regions := regs1) (hfst 132 rfl u9 (by simpa only [Nat.add_assoc, base] using hp9))
        (by simpa only [Nat.add_assoc, base] using hp9) (dp_ctrl_buf hw hkp hp 72 w14dec w14dec true) (i := 0) w14dec
        (by rw [hr9 .x28 w14dec, hr8 .x28, hx28_u7, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat w14dec)
      obtain ⟨u11, r133, hp11, hwu11, hfu11, hr11⟩ := step_sd_buf_ex (regions := regs1) (hfst 133 rfl u10 (by simpa only [Nat.add_assoc, base] using hp10))
        (by simpa only [Nat.add_assoc, base] using hp10) (dp_ctrl_buf hw hkp hp 88 w14dec w14dec true) (i := 0) w14dec
        (by rw [hr10 .x28, hr9 .x28 w14dec, hr8 .x28, hx28_u7, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat w14dec)
      have hf134 : fetchAt (w6Image cfg1) u11.pc = some (w14JalAbs .x1 (w14EntryBase cfg1 + 3550) LBL_fn_solve_block) := by
        have h := fetch_of_slice hslTop (k := 134) (by rw [w14SolveBlockTopDPCode_length]; decide) (by simpa only [Nat.add_assoc, base] using hp11)
        rwa [dp_slot_134 (w14EntryBase cfg1) b2 tInner] at h
      have hu11_pc : u11.pc = pcAt (w14EntryBase cfg1 + 3550) := by
        refine hp11.trans (congrArg pcAt ?_); show _ = w14EntryBase cfg1 + 3550; unfold w14OffTopDP; omega
      obtain ⟨u12, r134, hp12, hm12, hx1_12, hr12⟩ := step_jal_ex (regions := regs1) hf134 hu11_pc
        (w14JalAbs_target (w14EntryBase cfg1 + 3550) LBL_fn_solve_block (by have := hw.hs1.entry_lt_2p20; omega) (by unfold LBL_fn_solve_block; decide)) w14dec
      have hmu12 : ∀ a, a < 2 ^ 64 → a ≠ heap1 + W6_BASE_OFF + 64 → a ≠ heap1 + W6_BASE_OFF + 72 → a ≠ heap1 + W6_BASE_OFF + 88 →
          rdW u12 a = rdW u a := fun a ha h64 h72 h88 => by
        rw [show rdW u12 a = rdW u11 a by unfold rdW MachineState.getMem; rw [hm12],
            hfu11 a ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h88),
            hfu10 a ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h72),
            show rdW u9 a = rdW u8 a by unfold rdW MachineState.getMem; rw [hm9],
            hfu8 a ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h64)]
        unfold rdW MachineState.getMem; rw [hm7, hm6, hmu5]
      have hfp_u12 : W6FramePreserved heap1 (sp - 1) u u12 := by
        refine ⟨fun sl hsl => ?_, fun off hoff hal hcat => ?_⟩
        · have hsl64 : sl < 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; omega
          have h1 := hmu12 (slotAddress heap1 sl).toNat (slotAddress heap1 sl).isLt
            (by have h := w6CtrlAddr_ne_slot (heap := heap1) (idx := CTRL_CUR_POS) (slot := sl) w14dec hsl64 hsp_lt
                intro heq; apply h; apply BitVec.eq_of_toNat_eq; rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_CUR_POS; rw [bv64_toNat_eq (hlt64_c 64 w14dec)]; exact heq.symm)
            (by have h := w6CtrlAddr_ne_slot (heap := heap1) (idx := CTRL_CUR_S) (slot := sl) w14dec hsl64 hsp_lt
                intro heq; apply h; apply BitVec.eq_of_toNat_eq; rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_CUR_S; rw [bv64_toNat_eq (hlt64_c 72 w14dec)]; exact heq.symm)
            (by have h := w6CtrlAddr_ne_slot (heap := heap1) (idx := CTRL_CUR_IS_TOP) (slot := sl) w14dec hsl64 hsp_lt
                intro heq; apply h; apply BitVec.eq_of_toNat_eq; rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_CUR_IS_TOP; rw [bv64_toNat_eq (hlt64_c 88 w14dec)]; exact heq.symm)
          unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
        · have hne : off ≠ 64 ∧ off ≠ 72 ∧ off ≠ 88 := by
            rcases hcat with h1 | ⟨h2a, _⟩ | ⟨h3a, _⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
              rcases h1 with rfl|rfl|rfl|rfl|rfl <;> (try simp only [CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE]) <;> omega
            · omega
            · have : W6_CE_OFF = 9480 := rfl; omega
          have h1 := hmu12 _ (hlt64_c off hoff) (by omega) (by omega) (by omega); unfold rdW at h1; exact h1
      have hreal_u12 : Realizes u12 heap1 vals := by
        intro cell hpl; have hhold := hrealu cell hpl
        have hfr : CellHeap64.Frame u u12 heap1 cell := fun idx hidx => by
          have hlt := dp_wordAddress_lt (heap := heap1) hpl hidx (hw.hs1.layout_facts hkp hp).2.2.2.2
          have hsb : CellLayout64.scratchBytes = 297132359760 := rfl
          have h1 := hmu12 _ (cell.wordAddress heap1 idx).isLt (by unfold W6_BASE_OFF; omega) (by unfold W6_BASE_OFF; omega) (by unfold W6_BASE_OFF; omega)
          unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
        exact ⟨CellHeap64.Frame.valid hfr hhold.1, (CellHeap64.Frame.value hfr hhold.1).trans hhold.2⟩
      have hret135 : pcAt (w14EntryBase cfg1 + 3550 + 1) = pcAt (base + 135) := by refine congrArg pcAt ?_; show _ = w14EntryBase cfg1 + w14OffTopDP + 135; unfold w14OffTopDP; omega
      have hsub_s : s_len - iCur = b2 - d' := by dsimp only [iCur]; omega
      have hred_call : PrefixSizeReduced st.b (pos + iCur) := by
        by_cases hd0 : d' = 0
        · subst hd0; simpa only [iCur, Nat.add_zero, ↓reduceIte] using hredu
        · rw [if_neg hd0] at hredu; exact hredu.mono (by dsimp only [iCur]; omega)
      -- Call `hChild.call (pos + iCur) (s_len - iCur)` (`134 → 135`)!
      obtain ⟨v0, stCh, cyCh, vals1, st1, cCh, hpv0, hx28_v0, hx29_v0, hx30_v0, hreal1, hview1, hbdry1, hconst1, hred1,
              hspan1, hgd1, hlat1, hDout1, hsvp1, hsp_v0, hslots_v0, hext_v0, hstCh, hcyCh⟩ :=
        hChild.call (pos + iCur) (s_len - iCur) (by dsimp only [iCur]; omega) (by dsimp only [iCur]; omega) (by dsimp only [iCur]; omega)
          st vals u12 (pcAt (base + 135)) hp12 (by rw [hx1_12, hret135]) (dp_pc_even (base + 135) (by omega))
          ((hr12 .x28 w14dec).trans ((hr11 .x28).trans ((hr10 .x28).trans ((hr9 .x28 w14dec).trans ((hr8 .x28).trans hx28_u7)))))
          ((hr12 .x29 w14dec).trans ((hr11 .x29).trans ((hr10 .x29).trans ((hr9 .x29 w14dec).trans ((hr8 .x29).trans ((hr7 .x29 w14dec).trans ((hr6 .x29).trans ((hr5 .x29 w14dec).trans ((hr4 .x29 w14dec).trans ((hr3 .x29 w14dec).trans ((hr2 .x29 w14dec).trans ((hr1 .x29 w14dec w14dec w14dec).trans hx29u))))))))))))
          ((hfp_u12.1 2 (by simp)).trans ((hfpu.1 2 (by simp)).trans hslot2))
          ((hfp_u12.2 (CTRL_N * 8) w14dec w14dec (Or.inl (by simp))).trans ((hfpu.2 (CTRL_N * 8) w14dec w14dec (Or.inl (by simp))).trans hctrlN))
          (by rw [w6CtrlAddr_eq]; change rdW u12 (heap1 + W6_BASE_OFF + 40) = _; rw [hmu12 _ (hlt64_c 40 w14dec) (by omega) (by omega) (by omega)]; exact hspu)
          (by rw [w6CtrlAddr_eq]; change rdW u12 (heap1 + W6_BASE_OFF + 64) = _
              rw [show rdW u12 _ = rdW u11 _ by unfold rdW MachineState.getMem; rw [hm12], hfu11 _ (hlt64_c 64 w14dec) (by omega), hfu10 _ (hlt64_c 64 w14dec) (by omega),
                  show rdW u9 _ = rdW u8 _ by unfold rdW MachineState.getMem; rw [hm9], show heap1 + W6_BASE_OFF + 64 = heap1 + W6_BASE_OFF + 64 + 8 * 0 by omega, hwu8, hx12_7, hr6 .x5, hx5_v, hr6 .x10, hx10_v, bv64_add])
          (by rw [w6CtrlAddr_eq]; change rdW u12 (heap1 + W6_BASE_OFF + 72) = _
              rw [show rdW u12 _ = rdW u11 _ by unfold rdW MachineState.getMem; rw [hm12], hfu11 _ (hlt64_c 72 w14dec) (by omega),
                  show heap1 + W6_BASE_OFF + 72 = heap1 + W6_BASE_OFF + 72 + 8 * 0 by omega, hwu10, hx13_9, hr8 .x6, hr7 .x6 w14dec, hr6 .x6, hx6_v, hr8 .x10, hr7 .x10 w14dec, hr6 .x10, hx10_v]
              apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by (try dsimp only [iCur]); omega), bv64_toNat_eq (by omega)]; (try dsimp only [iCur]); omega)
          (by rw [w6CtrlAddr_eq]; change rdW u12 (heap1 + W6_BASE_OFF + 88) = _; rw [show rdW u12 _ = rdW u11 _ by unfold rdW MachineState.getMem; rw [hm12], show heap1 + W6_BASE_OFF + 88 = heap1 + W6_BASE_OFF + 88 + 8 * 0 by omega, hwu11, Compressor.Common.getReg_x0])
          hreal_u12 hviewu hbdryu hconstu hred_call ((hfpu.trans (W14DPPreserved.of_framePreserved hfp_u12)).ceValid (by omega) hce)
      have hv0_fr : ∀ f < 16, v0.getMem (w6StackAddr heap1 (sp - 1) f) = u.getMem (w6StackAddr heap1 (sp - 1) f) := fun f hf => by
        have hok := hfr_ok f hf
        have h1 := hext_v0 _ hok.1 hok.2 (Or.inr (Or.inl ⟨by have : W6_STACK_OFF = 512 := rfl; omega, by (try simp only [W6_STACK_OFF, W6_FRAME_WORDS, W6_CTRL_OFF, W6_CTRL_WORDS]); omega⟩))
        have h2 := hmu12 _ (hlt64_c _ hok.1) (by have : W6_STACK_OFF = 512 := rfl; omega) (by have : W6_STACK_OFF = 512 := rfl; omega) (by have : W6_STACK_OFF = 512 := rfl; omega)
        unfold rdW at h2; exact h1.trans h2
      -- `135..144 → 118`: increment `frame[7] := iCur + 1` and jump to `118`!
      obtain ⟨w1, rFr2, hpw1, hmw1, _, hx4_w1, hrw1⟩ :=
        w14_dp_load_frame_x4_at hw hkp hp hsp1 (by omega) (idx := base + 135)
          (hfa 135 rfl)
          (hfa 136 rfl)
          (hfa 137 rfl)
          (hfa 138 rfl)
          (hfa 139 rfl)
          (hfa 140 rfl)
          hpv0 hx28_v0 hsp_v0
      obtain ⟨w2, r141, hpw2, hmw2, hx10_w2, hrw2⟩ := step_ld_buf_ex (regions := regs1) (hfst 141 rfl w1 (by simpa only [Nat.add_assoc, base] using hpw1))
        (by simpa only [Nat.add_assoc, base] using hpw1) (dp_ctrl_buf hw hkp hp _ (hfr_ok 7 w14dec).1 (hfr_ok 7 w14dec).2 false) (i := 0) w14dec
        (by rw [hx4_w1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (off := 56) w14dec).trans ?_; refine congrArg (BitVec.ofNat 64) ?_; omega) w14dec
      obtain ⟨w3, r142, hpw3, hmw3, hx10_w3, hrw3⟩ := step_addi_ex (regions := regs1) (hfst 142 rfl w2 (by simpa only [Nat.add_assoc, base] using hpw2))
        (by simpa only [Nat.add_assoc, base] using hpw2) w14dec
      obtain ⟨w4, r143, hpw4, hww4, hfw4, hrw4⟩ := step_sd_buf_ex (regions := regs1) (hfst 143 rfl w3 (by simpa only [Nat.add_assoc, base] using hpw3))
        (by simpa only [Nat.add_assoc, base] using hpw3) (dp_ctrl_buf hw hkp hp _ (hfr_ok 7 w14dec).1 (hfr_ok 7 w14dec).2 true) (i := 0) w14dec
        (by rw [hrw3 .x4 w14dec, hrw2 .x4 w14dec, hx4_w1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (off := 56) w14dec).trans ?_; refine congrArg (BitVec.ofNat 64) ?_; omega)
      obtain ⟨w5, r144, hpw5, hmw5, hrw5⟩ := step_j_ex (regions := regs1) (hfst 144 rfl w4 (by simpa only [Nat.add_assoc, base] using hpw4))
        (by simpa only [Nat.add_assoc, base] using hpw4) (dp_pcAt_jal base hb40 w14dec w14dec)
      have hmw5_v0 : ∀ a, a < 2 ^ 64 → a ≠ heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 7) * 8) → rdW w5 a = rdW v0 a := fun a ha hne => by
        rw [show rdW w5 a = rdW w4 a by unfold rdW MachineState.getMem; rw [hmw5],
            hfw4 a ha (by simpa only [Nat.mul_zero, Nat.add_zero] using hne)]
        unfold rdW MachineState.getMem; rw [hmw3, hmw2, hmw1]
      have hreal_w5 : Realizes w5 heap1 vals1 := by
        intro cell hpl; have hhold := hreal1 cell hpl
        have hfr : CellHeap64.Frame v0 w5 heap1 cell := fun idx hidx => by
          have hlt := dp_wordAddress_lt (heap := heap1) hpl hidx (hw.hs1.layout_facts hkp hp).2.2.2.2
          have hsb : CellLayout64.scratchBytes = 297132359760 := rfl
          have h1 := hmw5_v0 _ (cell.wordAddress heap1 idx).isLt (by unfold W6_BASE_OFF; omega)
          unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
        exact ⟨CellHeap64.Frame.valid hfr hhold.1, (CellHeap64.Frame.value hfr hhold.1).trans hhold.2⟩
      -- Transfer earlier `W6ApproxSVP` for `m ≤ i < m + d'` to `st1` via `w6_approxSVP_transfer`!
      have hsvp_all : ∀ i, m ≤ i → i < m + (d' + 1) → W6ApproxSVP st1 (pos + i) (s_len - i) := fun i hi1 hi2 => by
        by_cases heq : i = iCur
        · subst heq; exact hsvp1
        · have hlt : i < m + d' := by dsimp only [iCur] at heq; omega
          have hspan_i := hspan1 (pos + s_len) (by dsimp only [iCur]; omega) hstop
          have hD_i : D st1 ⟨pos + i, by omega⟩ = D st ⟨pos + i, by omega⟩ ∧
              D st1 ⟨pos + i + 1, by omega⟩ = D st ⟨pos + i + 1, by omega⟩ :=
            ⟨hDout1 ⟨pos + i, by omega⟩ (Or.inl (by dsimp only [iCur]; omega)),
             hDout1 ⟨pos + i + 1, by omega⟩ (Or.inl (by dsimp only [iCur]; omega))⟩
          exact w6_approxSVP_transfer hbdryu hbdry1 (by omega) (by omega)
            (BlockSubspaceSpan.of_subblock (by dsimp only [iCur]; omega) (by omega) (by omega) hspan_i
              (fun r h1 h2 => absurd h2 (by omega)))
            hD_i.1 hD_i.2 (hsvpu i hi1 hlt)
      have hspan_all : ∀ bound (hb1 : pos + s_len ≤ bound) (hb2' : bound ≤ n),
          BlockSubspaceSpan st0.b st1.b (pos + m) (bound - (pos + m)) := fun bound hb1 hb2' =>
        (hspanu bound hb1 hb2').trans (BlockSubspaceSpan.of_subblock (by dsimp only [iCur]; omega) (by omega) (by omega)
          (hspan1 bound (by dsimp only [iCur]; omega) hb2') (fun r h1 h2 => absurd h2 (by omega)))
      have hfp_w5 : W14DPPreserved heap1 (sp - 1) s0 w5 :=
        ((hfpu.trans (W14DPPreserved.of_framePreserved hfp_u12)).trans (W14DPPreserved.of_framePreserved (w14DA_fp_mono (Nat.sub_le sp 1) ⟨hslots_v0, hext_v0⟩))).trans (W14DPPreserved.of_framePreserved ⟨fun sl hsl => by
          have hsl64 : sl < 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; omega
          have hne : (slotAddress heap1 sl).toNat ≠ heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 7) * 8) := by
            have : (slotAddress heap1 sl).toNat = heap1 + 8 * sl := by
              unfold slotAddress; rw [bv64_toNat_eq (by have h1 := hw.w14_space_lt hkp hp; have h2 := w14TotalScratchBytes_val; have h3 : heap1 = w6Heap cfg1 p k a b := rfl; omega)]
            have : W6_BASE_OFF = 297132359760 := rfl; omega
          have h1 := hmw5_v0 _ (slotAddress heap1 sl).isLt hne; unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1,
        fun off hoff hal hcat => by
          have hne : off ≠ W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 7) * 8 :=
            dp_hne_stack (sp - 1) 7 off (by clear * - hsp5; omega) w14dec hcat
          have h1 := hmw5_v0 _ (hlt64_c off hoff) (by omega); unfold rdW at h1; exact h1⟩)
      have cPre := guardedRuns_to_cps ((((((((((((rFr1.thenDo r124).thenDo r125).thenDo r126).thenDo r127).thenDo r128).thenDo r129).thenDo r130).thenDo r131).thenDo r132).thenDo r133).thenDo r134))
      have cPost := guardedRuns_to_cps ((((rFr2.thenDo r141).thenDo r142).thenDo r143).thenDo r144)
      have hsum_succ : ((List.range (d' + 1)).map fun j => cBound (b2 - j) + 40).sum =
          ((List.range d').map fun j => cBound (b2 - j) + 40).sum + (cBound (b2 - d') + 40) := by
        rw [List.range_succ, List.map_append, List.sum_append]; simp
      refine ⟨w5, _, _, vals1, st1, ((cPrev.trans cPre).trans cCh).trans cPost, hpw5,
        (hrw5 .x28).trans ((hrw4 .x28).trans ((hrw3 .x28 w14dec).trans ((hrw2 .x28 w14dec).trans ((hrw1 .x28 w14dec w14dec w14dec).trans hx28_v0)))),
        (hrw5 .x29).trans ((hrw4 .x29).trans ((hrw3 .x29 w14dec).trans ((hrw2 .x29 w14dec).trans ((hrw1 .x29 w14dec w14dec w14dec).trans hx29_v0)))),
        (hrw5 .x30).trans ((hrw4 .x30).trans ((hrw3 .x30 w14dec).trans ((hrw2 .x30 w14dec).trans ((hrw1 .x30 w14dec w14dec w14dec).trans (hx30_v0.trans ((hr12 .x30 w14dec).trans ((hr11 .x30).trans ((hr10 .x30).trans ((hr9 .x30 w14dec).trans ((hr8 .x30).trans ((hr7 .x30 w14dec).trans ((hr6 .x30).trans ((hr5 .x30 w14dec).trans ((hr4 .x30 w14dec).trans ((hr3 .x30 w14dec).trans ((hr2 .x30 w14dec).trans ((hr1 .x30 w14dec w14dec w14dec).trans hx30u))))))))))))))))),
        hreal_w5, hview1, hbdry1, hconst1,
        by rw [if_neg (Nat.succ_ne_zero d')]; simpa only [show pos + iCur + 2 = pos + m + (d' + 1) + 1 by dsimp only [iCur]; omega] using hred1,
        hspan_all, hgd1.trans hgdu, fun v => (hlat1 v).trans (hlatu v),
        fun j hj => (hDout1 j (by rcases hj with h | h; exact Or.inl (by dsimp only [iCur]; omega); exact Or.inr (by dsimp only [iCur]; omega))).trans (hDoutu j hj),
        hsvp_all,
        by rw [w6CtrlAddr_eq]; change rdW w5 (heap1 + W6_BASE_OFF + 40) = _; rw [hmw5_v0 _ (hlt64_c 40 w14dec) (by have : W6_STACK_OFF = 512 := rfl; omega)]; exact hsp_v0,
        by rw [dp_stack_addr_eq]; change rdW w5 _ = _
           rw [show rdW w5 _ = rdW w4 _ by unfold rdW MachineState.getMem; rw [hmw5],
               show heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 7) * 8) =
                    heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 7) * 8) + 8 * 0 by omega,
               hww4, hx10_w3, hx10_w2, Nat.mul_zero, Nat.add_zero]
           have h1 : rdW w1 (heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 7) * 8)) = v0.getMem (w6StackAddr heap1 (sp - 1) 7) := by
             unfold rdW MachineState.getMem; rw [hmw1, dp_stack_addr_eq]
           rw [h1, hv0_fr 7 (by decide), hfriu, dp_signExtend12_lit _ (by decide), bv64_add]; exact congrArg (BitVec.ofNat 64) (Nat.add_assoc m d' 1),
        fun f hf h7 => by
          rw [dp_stack_addr_eq]; change rdW w5 _ = _; rw [hmw5_v0 _ (hlt64_c _ (hfr_ok f hf).1) (by omega)]
          change v0.getMem (w6StackAddr heap1 (sp - 1) f) = _; exact (hv0_fr f hf).trans (hfr_othu f hf h7),
        hfp_w5,
        by rw [hsum_succ]; rw [hsub_s] at hstCh; omega,
        by rw [hsum_succ]; rw [hsub_s] at hcyCh; omega⟩
  -- Exit loop at `d = b2 - 1` (`118..128 → 145`, preserving `x4 = w6StackAddr heap1 (sp - 1) 0`!):
  obtain ⟨u, stP, cyP, valsOut, stOut, cP, hpu, hx28u, hx29u, hx30u, hrealu, hviewu, hbdryu, hconstu, hredu,
          hspanu, hgdu, hlatu, hDoutu, hsvpu, hspu, hfriu, hfr_othu, hfpu, hstP, hcyP⟩ := hloop (b2 - 1) le_rfl
  obtain ⟨u1, rFr, hp1, hm1, _, hx4_1, hr1⟩ :=
    w14_dp_load_frame_x4_at hw hkp hp hsp1 (by omega) (idx := base + 118)
      (hfa 118 rfl)
      (hfa 119 rfl)
      (hfa 120 rfl)
      (hfa 121 rfl)
      (hfa 122 rfl)
      (hfa 123 rfl)
      hpu hx28u hspu
  have hstack_rd : ∀ f < 16, rdW u1 (heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8)) =
      u.getMem (w6StackAddr heap1 (sp - 1) f) := fun f _ => by
    unfold rdW MachineState.getMem; rw [hm1, dp_stack_addr_eq]
  obtain ⟨u2, r124, hp2, hm2, _, hr2⟩ := step_ld_buf_ex (regions := regs1) (hfst 124 rfl u1 (by simpa only [Nat.add_assoc, base] using hp1))
    (by simpa only [Nat.add_assoc, base] using hp1) (dp_ctrl_buf hw hkp hp _ (hfr_ok 0 w14dec).1 (hfr_ok 0 w14dec).2 false) (i := 0) w14dec
    (by rw [hx4_1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat w14dec) w14dec
  obtain ⟨u3, r125, hp3, hm3, hx6_3, hr3⟩ := step_ld_buf_ex (regions := regs1) (hfst 125 rfl u2 (by simpa only [Nat.add_assoc, base] using hp2))
    (by simpa only [Nat.add_assoc, base] using hp2) (dp_ctrl_buf hw hkp hp _ (hfr_ok 1 w14dec).1 (hfr_ok 1 w14dec).2 false) (i := 0) w14dec
    (by rw [hr2 .x4 w14dec, hx4_1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (off := 8) w14dec).trans ?_; refine congrArg (BitVec.ofNat 64) ?_; omega) w14dec
  obtain ⟨u4, r126, hp4, hm4, hx10_4, hr4⟩ := step_ld_buf_ex (regions := regs1) (hfst 126 rfl u3 (by simpa only [Nat.add_assoc, base] using hp3))
    (by simpa only [Nat.add_assoc, base] using hp3) (dp_ctrl_buf hw hkp hp _ (hfr_ok 7 w14dec).1 (hfr_ok 7 w14dec).2 false) (i := 0) w14dec
    (by rw [hr3 .x4 w14dec, hr2 .x4 w14dec, hx4_1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; refine (bv64_add_sext12_nat (off := 56) w14dec).trans ?_; refine congrArg (BitVec.ofNat 64) ?_; omega) w14dec
  obtain ⟨u5, r127, hp5, hm5, hx11_5, hr5⟩ := step_addi_ex (regions := regs1) (hfst 127 rfl u4 (by simpa only [Nat.add_assoc, base] using hp4))
    (by simpa only [Nat.add_assoc, base] using hp4) w14dec
  have hx10_v : u5.getReg .x10 = BitVec.ofNat 64 (s_len - 1) := by
    rw [hr5 .x10 w14dec, hx10_4, Nat.mul_zero, Nat.add_zero,
        show rdW u3 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hm3, hm2], hstack_rd 7 w14dec, hfriu]
    congr 1; omega
  have hx11_v : u5.getReg .x11 = BitVec.ofNat 64 (s_len - 1) := by
    rw [hx11_5, hr4 .x6 w14dec, hx6_3, Nat.mul_zero, Nat.add_zero,
        show rdW u2 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hm2], hstack_rd 1 w14dec, hfr_othu 1 w14dec w14dec, hfr_s, dp_add_neg1 s_len (by omega) (by omega)]
  obtain ⟨tf, r128, hptf, hmtf, hrtf⟩ := step_bge_taken_ex (regions := regs1) (hfst 128 rfl u5 (by simpa only [Nat.add_assoc, base] using hp5))
    (by simpa only [Nat.add_assoc, base] using hp5) (by rw [hx10_v, hx11_v]) (dp_pcAt_br base hb40 w14dec w14dec)
  have hmeq : tf.mem = u.mem := hmtf.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
  -- Convert `((List.range (b2 - 1)).map (fun j => cBound (b2 - j) + 40)).sum` to `hkz2Cy + 40 * (b2 - 1)`:
  have hsum_eq : ((List.range (b2 - 1)).map fun j => cBound (b2 - j) + 40).sum =
      hkz2Cy + 40 * (b2 - 1) := by
    have hsplit : ∀ (l : List Nat), (l.map fun j => cBound (b2 - j) + 40).sum =
        (l.map fun j => cBound (b2 - j)).sum + 40 * l.length := fun l => by
      induction l with
      | nil => simp
      | cons a tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
    rw [hsplit, List.length_range]
    congr 1
    exact w14DB1_sum_rev cBound b2 (by omega)
  refine ⟨tf, stP + 11, cyP + 11, valsOut, stOut,
    cP.trans (guardedRuns_to_cps (((((rFr.thenDo r124).thenDo r125).thenDo r126).thenDo r127).thenDo r128)),
    hptf,
    (hrtf .x4).trans ((hr5 .x4 w14dec).trans ((hr4 .x4 w14dec).trans ((hr3 .x4 w14dec).trans ((hr2 .x4 w14dec).trans hx4_1)))),
    (hrtf .x28).trans ((hr5 .x28 w14dec).trans ((hr4 .x28 w14dec).trans ((hr3 .x28 w14dec).trans ((hr2 .x28 w14dec).trans ((hr1 .x28 w14dec w14dec w14dec).trans hx28u))))),
    (hrtf .x29).trans ((hr5 .x29 w14dec).trans ((hr4 .x29 w14dec).trans ((hr3 .x29 w14dec).trans ((hr2 .x29 w14dec).trans ((hr1 .x29 w14dec w14dec w14dec).trans hx29u))))),
    (hrtf .x30).trans ((hr5 .x30 w14dec).trans ((hr4 .x30 w14dec).trans ((hr3 .x30 w14dec).trans ((hr2 .x30 w14dec).trans ((hr1 .x30 w14dec w14dec w14dec).trans hx30u))))),
    realizes_of_memory hrealu hmeq, hviewu, hbdryu, hconstu,
    by rw [if_neg (by omega)] at hredu; simpa only [show pos + m + (b2 - 1) + 1 = pos + s_len by omega] using hredu,
    hspanu, hgdu, hlatu, hDoutu,
    fun i hi1 hi2 => hsvpu i hi1 (by omega),
    by unfold MachineState.getMem; rw [hmeq]; exact hspu,
    fun f hf h7 => by unfold MachineState.getMem; rw [hmeq]; exact hfr_othu f hf h7,
    hfpu.trans ⟨fun _ _ => by unfold MachineState.getMem; rw [hmeq], fun _ _ _ _ => by unfold MachineState.getMem; rw [hmeq]⟩,
    by rw [hsum_eq] at hstP; omega, by rw [hsum_eq] at hcyP; omega⟩

/-! ## Section 2: Complete `D+P` Loop (`w14_dp_loop_at`, `91..182 → 183`) -/


theorem w14DB2_ceil_from_lll {n pos s_len : Nat} {st_ref : Core.State n n} (hstop : pos + s_len ≤ n) (hs1 : 1 ≤ s_len) (hs172 : s_len ≤ 172)
    (hbdry_ref : TargetBounds.Boundary st_ref)
    (hceil_ref_blk : ∀ t < s_len, caBSq st_ref pos t ≤ (2 : ℝ) ^ (925 : Nat))
    (hceil_ref_out : ∀ j < n, (j < pos ∨ pos + s_len ≤ j) → caBSq st_ref 0 j ≤ (2 : ℝ) ^ (945 : Nat)) :
    ∀ (st1 : Core.State n n), TargetBounds.Boundary st1 →
      PrefixSizeReduced st1.b (pos + s_len) →
      (∀ r (hr1 : pos < r) (hr2 : r < pos + s_len) (hrn : r < n), LLLBounds.Lovasz st1 ⟨r, hrn⟩ (by dsimp; omega)) →
      BlockSubspaceSpan st_ref.b st1.b pos s_len →
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D st1 j = D st_ref j) →
      ∀ j < n, caBSq st1 0 j ≤ (2 : ℝ) ^ (1000 : Nat) := by
  intro st1 hb1 hred1 hlov1 hspan1 hD1 j hjn
  by_cases hblk : pos ≤ j ∧ j < pos + s_len
  · -- Inside `[pos, pos + s_len)`: `caBSq st1 pos (s_len - 1) ≤ 2^925`, chain backwards via `99/100`-LLL (`(100/74)^171 ≤ 2^75`)!
    have hlast_le : caBSq st1 pos (s_len - 1) ≤ (2 : ℝ) ^ (925 : Nat) := by
      have hspan_bk : BlockSubspaceSpan st1.b st_ref.b pos s_len hstop :=
        w14_blockSubspaceSpan_symm_of_D hbdry_ref hb1 hstop hspan1 (hD1 ⟨pos + s_len, by omega⟩ (Or.inr le_rfl))
      have h1 := w14_block_last_gs_le_max_entry hb1 hbdry_ref hs1 hstop hspan1.1
        (fun row hrow => by
          by_cases hrp : row.val < pos
          · refine ⟨fun idx => if idx.val = row.val then 1 else 0, fun col => ?_⟩
            rw [hspan1.1 row hrp, Finset.sum_eq_single ⟨row.val, hrow⟩]
            · simp
            · intro idx _ hne; have hne' : idx.val ≠ row.val := fun h => hne (Fin.ext h)
              simp [hne']
            · intro h; exact absurd (Finset.mem_univ _) h
          · exact hspan1.2 row (by omega) hrow)
        (fun row hrow => by
          by_cases hrp : row.val < pos
          · refine ⟨fun idx => if idx.val = row.val then 1 else 0, fun col => ?_⟩
            rw [hspan_bk.1 row hrp, Finset.sum_eq_single ⟨row.val, hrow⟩]
            · simp
            · intro idx _ hne; have hne' : idx.val ≠ row.val := fun h => hne (Fin.ext h)
              simp [hne']
            · intro h; exact absurd (Finset.mem_univ _) h
          · exact hspan_bk.2 row (by omega) hrow)
        (by positivity : (0 : ℝ) < (2 : ℝ) ^ (925 : Nat))
        (fun t ht => hceil_ref_blk t ht)
      simpa only [caBSq, Nat.zero_add, show pos + (s_len - 1) = pos + s_len - 1 by omega] using h1
    have hlll_step : ∀ u, u + 1 < s_len → caBSq st1 pos u ≤ (100 / 74 : ℝ) * caBSq st1 pos (u + 1) := fun u hu => by
      have h := w14_lovasz_to_caBSq_ratio hb1 (by omega) (hred1.mono (by omega))
        (hlov1 (pos + u + 1) (by omega) (by omega) (by omega))
      simpa only [show pos + u + 1 - pos - 1 = u by omega, show pos + u + 1 - pos = u + 1 by omega] using h
    have hdown : ∀ d, d ≤ s_len - 1 → caBSq st1 pos (s_len - 1 - d) ≤ ((100 / 74 : ℝ) ^ d) * (2 : ℝ) ^ (925 : Nat) := by
      intro d; induction d with
      | zero => intro _; simpa using hlast_le
      | succ d' ih =>
        intro hd
        have h1 := hlll_step (s_len - 1 - (d' + 1)) (by omega)
        rw [show s_len - 1 - (d' + 1) + 1 = s_len - 1 - d' by omega] at h1
        have h2 := ih (by omega)
        have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 100 / 74))
        rwa [← mul_assoc, ← pow_succ'] at h3
    have hpow171 : ((100 : ℝ) / 74) ^ (171 : Nat) ≤ (2 : ℝ) ^ (75 : Nat) := by
      have h23 : ((100 : ℝ) / 74) ^ 23 ≤ (2 : ℝ) ^ 10 := by norm_num
      have h10 : ((100 : ℝ) / 74) ^ 10 ≤ (2 : ℝ) ^ 5 := by norm_num
      calc ((100 : ℝ) / 74) ^ (171 : Nat) = (((100 : ℝ) / 74) ^ 23) ^ 7 * ((100 : ℝ) / 74) ^ 10 := by rw [← pow_mul, ← pow_add]
        _ ≤ ((2 : ℝ) ^ (10 : Nat)) ^ 7 * (2 : ℝ) ^ (5 : Nat) := mul_le_mul (pow_le_pow_left₀ (by positivity) h23 7) h10 (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (75 : Nat) := by norm_num
    have hpow_le : ((100 / 74 : ℝ) ^ (s_len - 1 - (j - pos))) ≤ (2 : ℝ) ^ (75 : Nat) :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 100 / 74) (by omega)).trans hpow171
    have hj_eq : caBSq st1 0 j = caBSq st1 pos (j - pos) := by
      have hc1 : 0 + j + 1 ≤ n := by omega
      have hc2 : pos + (j - pos) + 1 ≤ n := by omega
      unfold caBSq; rw [dif_pos hc1, dif_pos hc2]
      have ha : pos + (j - pos) = j := by omega
      simp only [Nat.zero_add, ha]
    rw [hj_eq, show j - pos = s_len - 1 - (s_len - 1 - (j - pos)) by omega]
    calc caBSq st1 pos (s_len - 1 - (s_len - 1 - (j - pos)))
        ≤ ((100 / 74 : ℝ) ^ (s_len - 1 - (j - pos))) * (2 : ℝ) ^ (925 : Nat) := hdown (s_len - 1 - (j - pos)) (by omega)
      _ ≤ (2 : ℝ) ^ (75 : Nat) * (2 : ℝ) ^ (925 : Nat) := mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = (2 : ℝ) ^ (1000 : Nat) := by rw [← pow_add]
  · -- Outside `[pos, pos + s_len)`: `D` matches `st_ref`!
    have heq : caBSq st1 0 j = caBSq st_ref 0 j := by
      have hc1 : 0 + j + 1 ≤ n := by omega
      unfold caBSq; rw [dif_pos hc1, dif_pos hc1]
      have hj1 : j ≤ pos ∨ pos + s_len ≤ j := by omega
      have hj2 : j + 1 ≤ pos ∨ pos + s_len ≤ j + 1 := by omega
      simp only [Nat.zero_add, hD1 ⟨j, by omega⟩ hj1, hD1 ⟨j + 1, by omega⟩ hj2]
    rw [heq]; exact (hceil_ref_out j hjn (by omega)).trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) w14dec)

theorem w14DB2_mk_post {n pos s_len m b2 tInner : Nat} {stPre : Core.State n n}
    (hs2 : 2 ≤ s_len) (hstop : pos + s_len ≤ n) (hm1 : 1 ≤ m) (hmb : m + b2 = s_len) (hb2 : 2 ≤ b2) (hb125 : b2 ≤ 132)
    (hbdry : TargetBounds.Boundary stPre)
    (hpotPre : blockPot stPre pos s_len hstop m ≤ ((gsIterUQ24 s_len b2 tInner).getD m 0 : ℝ) / (D24 : ℝ)) :
    ∀ (st2 : Core.State n n) (hb2' : TargetBounds.Boundary st2)
      (hred2 : PrefixSizeReduced st2.b (pos + s_len))
    (hD0 : D st2 ⟨pos, by omega⟩ = D stPre ⟨pos, by omega⟩)
    (hDs : D st2 ⟨pos + s_len, by omega⟩ = D stPre ⟨pos + s_len, by omega⟩)
    (hDm_le : D st2 ⟨pos + m, by omega⟩ ≤ D stPre ⟨pos + m, by omega⟩)
    (hlov_lo : ∀ i < m - 1, Real.log (caBSq st2 pos i) - Real.log (caBSq st2 pos (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ))
    (hce_dual_lo : ∀ j, 2 ≤ j → j ≤ m → ∀ k', 2 ≤ k' → k' ≤ j →
      (∑ u ∈ Finset.Ico (j - k') (j - 1), Real.log (caBSq st2 pos u)) -
        ((k' - 1 : Nat) : ℝ) * Real.log (caBSq st2 pos (j - 1)) ≤
          ((k' : Int) * ((lnGbCENat180 k' : Int) + 4096) : ℝ) / (D24 : ℝ))
    (hsvp2 : ∀ i, m ≤ i → i < s_len - 1 → W6ApproxSVP st2 (pos + i) (s_len - i))
    (hbdry_seam : Real.log (((D st2 ⟨pos + m, by omega⟩ : Int) : ℝ) / ((D st2 ⟨pos + m - 1, by omega⟩ : Int) : ℝ)) -
                  Real.log (((D st2 ⟨pos + m + 1, by omega⟩ : Int) : ℝ) / ((D st2 ⟨pos + m, by omega⟩ : Int) : ℝ)) ≤
                    (LN_BDRY34_Q24 : ℝ) / (D24 : ℝ)),
    let Df (q : Nat) : ℝ := if hq : pos + q ≤ n then ((D st2 ⟨pos + q, by omega⟩ : Int) : ℝ) else 1
    ((s_len - m : Nat) : ℝ) * Real.log (Df m / Df 0) - (m : ℝ) * Real.log (Df s_len / Df m) ≤
      ((s_len : Int) * ((gsIterUQ24 s_len b2 tInner).getD m 0 : Int) : ℝ) / (D24 : ℝ) ∧
    (∀ i < m - 1, Real.log (Df (i + 1) / Df i) - Real.log (Df (i + 2) / Df (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) ∧
    (∀ i, m ≤ i → i < s_len - 1 → Real.log (Df (i + 1) / Df i) - Real.log (Df (i + 2) / Df (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) ∧
    (∀ j, 2 ≤ j → j ≤ m → ∀ k', 2 ≤ k' → k' ≤ j →
      (∑ u ∈ Finset.Ico (j - k') (j - 1), Real.log (Df (u + 1) / Df u)) -
        ((k' - 1 : Nat) : ℝ) * Real.log (Df j / Df (j - 1)) ≤
          ((k' : Int) * ((lnGbCENat180 k' : Int) + 4096) : ℝ) / (D24 : ℝ)) ∧
    (∀ i, m ≤ i → i < s_len - 1 → ∀ k', 2 ≤ k' → i + k' ≤ s_len →
      ((k' - 1 : Nat) : ℝ) * Real.log (Df (i + 1) / Df i) - ∑ j ∈ Finset.Ico (i + 1) (i + k'), Real.log (Df (j + 1) / Df j) ≤
        ((k' : Int) * ((lnGbCENat180 k' : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) ∧
    Real.log (Df m / Df (m - 1)) - Real.log (Df (m + 1) / Df m) ≤ (LN_BDRY34_Q24 : ℝ) / (D24 : ℝ) := by
  intro st2 hb2' hred2 hD0 hDs hDm_le hlov_lo hce_dual_lo hsvp2 hbdry_seam Df
  have hDf_bsq : ∀ u < s_len, Df (u + 1) / Df u = caBSq st2 pos u := fun u hu => by
    dsimp only [Df, caBSq]; rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
    simp only [show pos + (u + 1) = pos + u + 1 by omega]
  have hpot_m : blockPot st2 pos s_len hstop m ≤ ((gsIterUQ24 s_len b2 tInner).getD m 0 : ℝ) / (D24 : ℝ) :=
    (blockPot_mono_D hbdry hb2' hstop (by omega) hD0 hDs hDm_le).trans hpotPre
  have hsplit : ((s_len - m : Nat) : ℝ) * Real.log (Df m / Df 0) - (m : ℝ) * Real.log (Df s_len / Df m) ≤
      ((s_len : Int) * ((gsIterUQ24 s_len b2 tInner).getD m 0 : Int) : ℝ) / (D24 : ℝ) := by
    unfold blockPot at hpot_m; rw [dif_pos (by omega)] at hpot_m
    have hs_pos : (0 : ℝ) < (s_len : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul := mul_le_mul_of_nonneg_left hpot_m hs_pos.le
    have hD0p : (0 : ℝ) < Df 0 := by dsimp only [Df]; rw [dif_pos (by omega)]; exact_mod_cast (hb2'.determinant ⟨pos + 0, by omega⟩).1
    have hDmp : (0 : ℝ) < Df m := by dsimp only [Df]; rw [dif_pos (by omega)]; exact_mod_cast (hb2'.determinant ⟨pos + m, by omega⟩).1
    have hDsp : (0 : ℝ) < Df s_len := by dsimp only [Df]; rw [dif_pos (by omega)]; exact_mod_cast (hb2'.determinant ⟨pos + s_len, by omega⟩).1
    have hlog_sub : Real.log (Df s_len / Df m) = Real.log (Df s_len / Df 0) - Real.log (Df m / Df 0) := by
      rw [← Real.log_div (div_pos hDsp hD0p).ne' (div_pos hDmp hD0p).ne']; congr 1; field_simp [hD0p.ne', hDmp.ne']
    have hlhs : ((s_len - m : Nat) : ℝ) * Real.log (Df m / Df 0) - (m : ℝ) * Real.log (Df s_len / Df m) =
        (s_len : ℝ) * (Real.log (Df m / Df 0) - (m : ℝ) / (s_len : ℝ) * Real.log (Df s_len / Df 0)) := by
      rw [hlog_sub, Nat.cast_sub (by omega : m ≤ s_len)]; field_simp [hs_pos.ne']; ring
    rw [hlhs]; dsimp only [Df] at hmul ⊢
    rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
    simp only [Nat.add_zero] at hmul ⊢
    push_cast at hmul ⊢; rw [mul_div_assoc]; linarith
  refine ⟨hsplit,
    fun i hi => by rw [hDf_bsq i (by omega), hDf_bsq (i + 1) (by omega)]; exact hlov_lo i hi,
    fun i hi1 hi2 => by
      have h := approxSVP_to_hlovasz hb2' (by omega) (by omega) (hred2.mono (by omega)) (hsvp2 i hi1 hi2)
      dsimp only [Df]; rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
      simpa only [show pos + (i + 1) = pos + i + 1 by omega, show pos + (i + 2) = pos + i + 2 by omega] using h,
    fun j hj1 hj2 k' hk1 hk2 => by
      have hsum : ∑ u ∈ Finset.Ico (j - k') (j - 1), Real.log (Df (u + 1) / Df u) =
          ∑ u ∈ Finset.Ico (j - k') (j - 1), Real.log (caBSq st2 pos u) :=
        Finset.sum_congr rfl fun u hu => by rw [hDf_bsq u (by have := Finset.mem_Ico.mp hu; omega)]
      rw [hsum, show Df j / Df (j - 1) = caBSq st2 pos (j - 1) by simpa only [show j - 1 + 1 = j by omega] using hDf_bsq (j - 1) (by omega)]
      exact hce_dual_lo j hj1 hj2 k' hk1 hk2,
    fun i hi1 hi2 k' hk1 hk2 => by
      have h := approxSVP_to_hce hb2' (by omega) hk1 (by omega) (by omega) (hsvp2 i hi1 hi2)
      have heq180 : lnGbCENat180 k' = lnGbCENat160 k' := lnGbCENat180_eq_160 (by omega)
      rw [heq180]
      have hsum : ∑ j ∈ Finset.Ico (i + 1) (i + k'), Real.log (Df (j + 1) / Df j) =
          ∑ u ∈ Finset.Ico 1 k', Real.log (if hj : pos + i + u + 1 ≤ n then
            ((D st2 ⟨pos + i + u + 1, by omega⟩ : Int) : ℝ) / ((D st2 ⟨pos + i + u, by omega⟩ : Int) : ℝ) else 1) := by
        refine Finset.sum_bij (fun j _ => j - i) (fun j hj => Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hj; omega))
          (fun a ha b hb h => by have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega)
          (fun j hj => ⟨i + j, Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hj; omega), by omega⟩) (fun j hj => ?_)
        have hj' := Finset.mem_Ico.mp hj
        have e1 : pos + (j + 1) ≤ n := by omega
        have e2 : pos + j ≤ n := by omega
        have e3 : pos + i + (j - i) + 1 ≤ n := by omega
        have ha : pos + (j + 1) = pos + i + (j - i) + 1 := by omega
        have hb : pos + j = pos + i + (j - i) := by omega
        dsimp only [Df]; rw [dif_pos e1, dif_pos e2, dif_pos e3]
        simp only [ha, hb]
      rw [hsum]
      have e0 : pos + i + 0 + 1 ≤ n := by omega
      have hh : Df (i + 1) / Df i = ((D st2 ⟨pos + i + 0 + 1, by omega⟩ : Int) : ℝ) / ((D st2 ⟨pos + i + 0, by omega⟩ : Int) : ℝ) := by
        dsimp only [Df]; rw [dif_pos (show pos + (i + 1) ≤ n by omega), dif_pos (show pos + i ≤ n by omega)]; rfl
      rw [hh]
      dsimp only at h
      rw [dif_pos e0] at h
      exact h,
    by dsimp only [Df]; rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
       simpa only [show pos + (m - 1) = pos + m - 1 by omega, show pos + (m + 1) = pos + m + 1 by omega] using hbdry_seam⟩


/-- **Complete `D+P` Loop (`91..182 → 183`):**
Alternates `fn_local_lll(pos, pos + s_len)` + `fn_dual_hkz(pos, m)` + Half-2 Primal-HKZ (`w14_dp_hkz2_at`)
+ `99/100` & `3/4` seam check/swap until the seam Lovász `3/4` check passes, terminating in at most
`K_max = (67 * (m * b2)) / 64` swaps via `dm2hkz_top34_swaps_le`! -/
theorem w14_dp_loop_at {maxDim S a b p k n pos s_len b2 tInner m bMax2 sp : Nat} {cfg1 : W6Config}
    {cBound cBound2 : Nat → Nat}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hs2 : 2 ≤ s_len) (hs172 : s_len ≤ 172) (hstop : pos + s_len ≤ n)
    (hb2 : 2 ≤ b2) (hb125 : b2 ≤ 132) (hb2_beta : b2 ≤ cfg1.beta) (hm1 : 1 ≤ m) (hm47 : m ≤ 47) (hmb : m + b2 = s_len)
    (hmMax2 : m ≤ bMax2) (hbMax2 : bMax2 ≤ cfg1.beta) (hsp1 : 1 ≤ sp) (hsp5 : sp ≤ 5)
    (hcMono2 : ∀ x y, x ≤ y → y ≤ 47 → cBound2 x ≤ cBound2 y)
    (hChild : W6ChildSpec cfg1 maxDim S a b p k n sp b2 cBound)
    (hChild2 : ∀ k', 2 ≤ k' → k' ≤ m → W6ChildSpec cfg1 maxDim (w14TightS maxDim cfg1 a b) a b p k k' 0 bMax2 cBound2)
    (hslTramp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTramp) w14TrampCode)
    (hslNest : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffEntryLoop) (w14NestedHandlerCode (w14EntryBase cfg1)))
    (hslUnpkR : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffUnpackRows) w14UnpackBlockRowsCode)
    (hslPackR : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffPackRows) w14PackBlockRowsCode)
    (hslSvp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualSvp) (w14DualSvpModeBCode (w14EntryBase cfg1)))
    (hslHkz : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualHkz) (w14DualHkzCode (w14EntryBase cfg1)))
    (hslTop : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTopDP) (w14SolveBlockTopDPCode (w14EntryBase cfg1) b2 tInner))
    (hslLib : W14LibSlices (w6Image cfg1) (w14EntryBase cfg1 + w14OffLib))
    (hslEucl : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffEuclid) Compressor.Adapters.dualEuclidCode)
    (st_ref st_floor stPre : Core.State n n) (valsPre : Heap) (sPre : State)
    (s_orig : Nat) (hs_orig : s_len ≤ s_orig) (hstop_orig : pos + s_orig ≤ n)
    (hbdry_ref : TargetBounds.Boundary st_ref)
    (hceil_ref_blk : ∀ t < s_len, caBSq st_ref pos t ≤ (2 : ℝ) ^ (925 : Nat))
    (hceil_ref_out : ∀ j < n, (j < pos ∨ pos + s_len ≤ j) → caBSq st_ref 0 j ≤ (2 : ℝ) ^ (945 : Nat))
    (hspan_ref : BlockSubspaceSpan st_ref.b stPre.b pos s_len)
    (hD_ref_out : ∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stPre j = D st_ref j)
    (hbdry_floor : TargetBounds.Boundary st_floor)
    (hfloor_orig : ∀ t < s_orig, ((2 : ℝ) ^ (223 : Nat))⁻¹ ≤ caBSq st_floor pos t)
    (hspan_floor : BlockSubspaceSpan st_floor.b stPre.b pos s_orig)
    (hpc : sPre.pc = pcAt (w14EntryBase cfg1 + w14OffTopDP + 91))
    (hx28 : sPre.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx29 : sPre.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hslot2 : sPre.getMem (slotAddress (w6Heap cfg1 p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN : sPre.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hsp_m : sPre.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hfr_pos : sPre.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 0) = BitVec.ofNat 64 pos)
    (hfr_s : sPre.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 1) = BitVec.ofNat 64 s_len)
    (hfr_m : sPre.getMem (w6StackAddr (w6Heap cfg1 p k a b) (sp - 1) 4) = BitVec.ofNat 64 m)
    (hreal : Realizes sPre (w6Heap cfg1 p k a b) valsPre)
    (hview : Controller64.NativeView (project valsPre) stPre)
    (hbdry : TargetBounds.Boundary stPre)
    (hconst : CellLovasz64.Constants valsPre)
    (hredPre : PrefixSizeReduced stPre.b (pos + s_len))
    (hlovPre : ∀ r (hr1 : pos < r) (hr2 : r < pos + s_len) (hrn : r < n), LLLBounds.Lovasz stPre ⟨r, hrn⟩ (by dsimp; omega))
    (hpotPre : blockPot stPre pos s_len hstop m ≤ ((gsIterUQ24 s_len b2 tInner).getD m 0 : ℝ) / (D24 : ℝ))
    (hce : W6CEValid sPre (w6Heap cfg1 p k a b) cfg1.beta)
    (hx30 : sPre.getReg .x30 = BitVec.ofNat 64 n) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    let base := w14EntryBase cfg1 + w14OffTopDP
    let K_max := (67 * (m * b2)) / 64
    let iterCy := w14DPLoopIterCy cBound cBound2 b2 cfg1.beta
    ∃ t stp cy valsOut stOut,
      Cps (w6Image cfg1) (some regs1) sPre t stp cy ∧
      t.pc = pcAt (base + 183) ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      t.getReg .x30 = sPre.getReg .x30 ∧
      Realizes t heap1 valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      PrefixSizeReduced stOut.b (pos + s_len) ∧
      (∀ bound (hb1 : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan stPre.b stOut.b pos (bound - pos)) ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet stPre.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice stPre.b v) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stOut j = D stPre j) ∧
      (let Df (q : Nat) : ℝ := if hq : pos + q ≤ n then ((D stOut ⟨pos + q, by omega⟩ : Int) : ℝ) else 1
       ((s_len - m : Nat) : ℝ) * Real.log (Df m / Df 0) - (m : ℝ) * Real.log (Df s_len / Df m) ≤
         ((s_len : Int) * ((gsIterUQ24 s_len b2 tInner).getD m 0 : Int) : ℝ) / (D24 : ℝ) ∧
       (∀ i < m - 1, Real.log (Df (i + 1) / Df i) - Real.log (Df (i + 2) / Df (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) ∧
       (∀ i, m ≤ i → i < s_len - 1 → Real.log (Df (i + 1) / Df i) - Real.log (Df (i + 2) / Df (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) ∧
       (∀ j, 2 ≤ j → j ≤ m → ∀ k', 2 ≤ k' → k' ≤ j →
         (∑ u ∈ Finset.Ico (j - k') (j - 1), Real.log (Df (u + 1) / Df u)) -
           ((k' - 1 : Nat) : ℝ) * Real.log (Df j / Df (j - 1)) ≤
             ((k' : Int) * ((lnGbCENat180 k' : Int) + 4096) : ℝ) / (D24 : ℝ)) ∧
       (∀ i, m ≤ i → i < s_len - 1 → ∀ k', 2 ≤ k' → i + k' ≤ s_len →
         ((k' - 1 : Nat) : ℝ) * Real.log (Df (i + 1) / Df i) - ∑ j ∈ Finset.Ico (i + 1) (i + k'), Real.log (Df (j + 1) / Df j) ≤
           ((k' : Int) * ((lnGbCENat180 k' : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) ∧
       Real.log (Df m / Df (m - 1)) - Real.log (Df (m + 1) / Df m) ≤ (LN_BDRY34_Q24 : ℝ) / (D24 : ℝ)) ∧
      t.getMem (w6CtrlAddr heap1 CTRL_SP) = BitVec.ofNat 64 sp ∧
      (∀ f < 16, f ≠ 7 → t.getMem (w6StackAddr heap1 (sp - 1) f) = sPre.getMem (w6StackAddr heap1 (sp - 1) f)) ∧
      W14DPPreserved heap1 (sp - 1) sPre t ∧
      stp ≤ (K_max + 1) * iterCy ∧
      cy ≤ (K_max + 1) * iterCy := by
  intro heap1 regs1 base K_max iterCy
  have hb40 : base < 2 ^ 40 := by have := hw.hs1.entry_lt_2p20; unfold base w14OffTopDP; omega
  have hsp_lt := (hw.hs1.layout_facts hkp hp).2.2.2.1
  have hspace := hw.w14_space_lt hkp hp
  have hh1 : heap1 = w6Heap cfg1 p k a b := rfl
  have hTot : w14TotalScratchBytes = 297267280648 := w14TotalScratchBytes_val
  have hbo : W6_BASE_OFF = 297132359760 := rfl
  have hsb : CellLayout64.scratchBytes = 297132359760 := w14dec
  have hexb := w6_extra_bytes_val
  have hfw16 : W6_FRAME_WORDS = 16 := rfl
  have hsfw : (sp - 1) * W6_FRAME_WORDS ≤ 64 := by rw [hfw16]; omega
  have hso512 : W6_STACK_OFF = 512 := rfl
  have hlogd1280 : W6_LOGD_OFF = 1280 := rfl
  have hce9480 : W6_CE_OFF = 9480 := rfl
  have hb10928 : W6_B_OFF = 10928 := rfl
  have hbeta180 : cfg1.beta ≤ 180 := hw.hs1.cfg_valid.2.2.2.2.2.2.1
  have hfr_ok : ∀ f < 16, W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8 + 8 ≤ W6_EXTRA_BYTES ∧
      (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8) % 8 = 0 := fun f hf =>
    dp_stack_off_ok (sp1 := sp - 1) (field := f) (by omega) hf
  have hlt64_c : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → heap1 + W6_BASE_OFF + off < 2 ^ 64 := fun off hoff => by
    have h1 := hw.w14_space_lt hkp hp
    have h2 : W6_BASE_OFF + off < w14TotalScratchBytes := by
      unfold w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF CA_BASE_OFF W6_BASE_OFF CA_GUARD_BYTES; omega
    have h3 : heap1 = w6Heap cfg1 p k a b := rfl
    omega
  have hfst : ∀ idx (hc : w14DBF_idxOk idx = true) (st : State),
      st.pc = pcAt (base + idx) →
      fetchAt (w6Image cfg1) st.pc = some (w14DBF_code0lit[idx]'(w14DBF_idxOk_lt hc)) :=
    fun idx hc st hst => w14DBF_fetch_state hslTop idx hc st hst
  have hfa : ∀ idx (hc : w14DBF_idxOk idx = true),
      fetchAt (w6Image cfg1) (pcAt (base + idx)) = some (w14DBF_code0lit[idx]'(w14DBF_idxOk_lt hc)) :=
    fun idx hc => hfst idx hc { sPre with pc := pcAt (base + idx) } rfl
  -- Initial `50/37` LLL ratio bound on `stPre` for `dm2hkz_top34_swaps_le`!
  have hlllPre : ∀ i (_hi : i < s_len - 1),
      ((Hex.GramSchmidt.Int.gramDet stPre.b (pos + i + 1) (by omega) : ℝ) /
       (Hex.GramSchmidt.Int.gramDet stPre.b (pos + i) (by omega) : ℝ)) ≤
      ((50 : ℝ) / 37) *
      ((Hex.GramSchmidt.Int.gramDet stPre.b (pos + i + 2) (by omega) : ℝ) /
       (Hex.GramSchmidt.Int.gramDet stPre.b (pos + i + 1) (by omega) : ℝ)) := by
    intro i hi
    have h1 := (lovasz_to_50_37_and_log hbdry (by omega : 1 ≤ pos + i + 1) (by omega : pos + i + 1 < n)
      (hredPre.mono (by omega)) (hlovPre (pos + i + 1) (by omega) (by omega) (by omega))).1
    have hdeq : ∀ q (hq : q ≤ n), ((D stPre ⟨q, by omega⟩ : Int) : ℝ) = (Hex.GramSchmidt.Int.gramDet stPre.b q hq : ℝ) := fun q hq => by
      have h := hbdry.valid.d_eq q (by omega); unfold D; exact_mod_cast h
    have h1' : ((D stPre ⟨pos + i + 1, by omega⟩ : Int) : ℝ) / ((D stPre ⟨pos + i, by omega⟩ : Int) : ℝ) ≤
        ((50 : ℝ) / 37) * (((D stPre ⟨pos + i + 2, by omega⟩ : Int) : ℝ) / ((D stPre ⟨pos + i + 1, by omega⟩ : Int) : ℝ)) := by
      simpa only [show pos + i + 1 - 1 = pos + i by omega, show pos + i + 1 + 1 = pos + i + 2 by omega] using h1
    rw [← hdeq (pos + i + 1) (by omega), ← hdeq (pos + i) (by omega), ← hdeq (pos + i + 2) (by omega)]; exact h1'
  have hcap_red : CapacityBudget.phaseCap + 50 ≤ W6_C_RED_TEST := Nat.le_of_ble_eq_true w14dec
  have hcap_sw : CapacityBudget.swapCap + 36 ≤ W6_C_SWAP := Nat.le_of_ble_eq_true w14dec
  have hcap_lov34 : 60000000000 ≤ W6_C_LOV34 := Nat.le_of_ble_eq_true w14dec
  have hsmeq : s_len - m = b2 := by omega
  let rFin : Fin n := ⟨pos + m, by omega⟩
  -- Helper: assemble the `D+P` postcondition at exit (`183`)!
  have hmk_post := @w14DB2_mk_post n pos s_len m b2 tInner stPre hs2 hstop hm1 hmb hb2 hb125 hbdry hpotPre
  -- Helper: `caBSq st1 0 j ≤ 2^1000` after `fn_local_lll(pos, pos + s_len)` from `hceil_ref_blk` (`≤ 2^925`) & `hceil_ref_out` (`≤ 2^945`)!
  have hceil_from_lll : ∀ (st1 : Core.State n n), TargetBounds.Boundary st1 →
      PrefixSizeReduced st1.b (pos + s_len) →
      (∀ r (hr1 : pos < r) (hr2 : r < pos + s_len) (hrn : r < n), LLLBounds.Lovasz st1 ⟨r, hrn⟩ (by dsimp; omega)) →
      BlockSubspaceSpan st_ref.b st1.b pos s_len →
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D st1 j = D st_ref j) →
      ∀ j < n, caBSq st1 0 j ≤ (2 : ℝ) ^ (1000 : Nat) := by
    exact fun st1 hb1 hred1 hlov1 hspan1 hD1 => w14DB2_ceil_from_lll hstop (by omega) hs172 hbdry_ref hceil_ref_blk hceil_ref_out st1 hb1 hred1 hlov1 hspan1 hD1
  -- Induction on remaining swaps `rem = K_max - swaps`:
  have hiter : ∀ (rem swaps : Nat), swaps + rem = K_max →
      ∀ (stC : Core.State n n) (valsC : Heap) (sC : State),
        sC.pc = pcAt (base + 91) →
        sC.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) →
        sC.getReg .x29 = BitVec.ofNat 64 heap1 →
        sC.getReg .x30 = BitVec.ofNat 64 n →
        sC.getMem (slotAddress heap1 2) = BitVec.ofNat 64 n →
        sC.getMem (w6CtrlAddr heap1 CTRL_N) = BitVec.ofNat 64 n →
        sC.getMem (w6CtrlAddr heap1 CTRL_SP) = BitVec.ofNat 64 sp →
        sC.getMem (w6StackAddr heap1 (sp - 1) 0) = BitVec.ofNat 64 pos →
        sC.getMem (w6StackAddr heap1 (sp - 1) 1) = BitVec.ofNat 64 s_len →
        sC.getMem (w6StackAddr heap1 (sp - 1) 4) = BitVec.ofNat 64 m →
        Realizes sC heap1 valsC →
        Controller64.NativeView (project valsC) stC →
        TargetBounds.Boundary stC →
        CellLovasz64.Constants valsC →
        PrefixSizeReduced stC.b (pos + m) →
        (∀ bound (hb1 : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan stPre.b stC.b pos (bound - pos)) →
        Hex.GramSchmidt.Int.gramDet stC.b n le_rfl = Hex.GramSchmidt.Int.gramDet stPre.b n le_rfl →
        (∀ v, Hex.Matrix.memLattice stC.b v ↔ Hex.Matrix.memLattice stPre.b v) →
        (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stC j = D stPre j) →
        D stC ⟨pos + m, by omega⟩ ≤ D stPre ⟨pos + m, by omega⟩ →
        ((D stC ⟨pos + m, by omega⟩ : Int) : ℝ) ≤ ((3 : ℝ) / 4) ^ swaps * ((D stPre ⟨pos + m, by omega⟩ : Int) : ℝ) →
        W6CEValid sC heap1 cfg1.beta →
        ∃ t stp cy valsOut stOut,
          Cps (w6Image cfg1) (some regs1) sC t stp cy ∧
          t.pc = pcAt (base + 183) ∧
          t.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
          t.getReg .x29 = BitVec.ofNat 64 heap1 ∧
          t.getReg .x30 = sC.getReg .x30 ∧
          Realizes t heap1 valsOut ∧
          Controller64.NativeView (project valsOut) stOut ∧
          TargetBounds.Boundary stOut ∧
          CellLovasz64.Constants valsOut ∧
          PrefixSizeReduced stOut.b (pos + s_len) ∧
          (∀ bound (hb1 : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan stPre.b stOut.b pos (bound - pos)) ∧
          Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet stPre.b n le_rfl ∧
          (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice stPre.b v) ∧
          (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stOut j = D stPre j) ∧
          (let Df (q : Nat) : ℝ := if hq : pos + q ≤ n then ((D stOut ⟨pos + q, by omega⟩ : Int) : ℝ) else 1
           ((s_len - m : Nat) : ℝ) * Real.log (Df m / Df 0) - (m : ℝ) * Real.log (Df s_len / Df m) ≤
             ((s_len : Int) * ((gsIterUQ24 s_len b2 tInner).getD m 0 : Int) : ℝ) / (D24 : ℝ) ∧
           (∀ i < m - 1, Real.log (Df (i + 1) / Df i) - Real.log (Df (i + 2) / Df (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) ∧
           (∀ i, m ≤ i → i < s_len - 1 → Real.log (Df (i + 1) / Df i) - Real.log (Df (i + 2) / Df (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) ∧
           (∀ j, 2 ≤ j → j ≤ m → ∀ k', 2 ≤ k' → k' ≤ j →
             (∑ u ∈ Finset.Ico (j - k') (j - 1), Real.log (Df (u + 1) / Df u)) -
               ((k' - 1 : Nat) : ℝ) * Real.log (Df j / Df (j - 1)) ≤
                 ((k' : Int) * ((lnGbCENat180 k' : Int) + 4096) : ℝ) / (D24 : ℝ)) ∧
           (∀ i, m ≤ i → i < s_len - 1 → ∀ k', 2 ≤ k' → i + k' ≤ s_len →
             ((k' - 1 : Nat) : ℝ) * Real.log (Df (i + 1) / Df i) - ∑ j ∈ Finset.Ico (i + 1) (i + k'), Real.log (Df (j + 1) / Df j) ≤
               ((k' : Int) * ((lnGbCENat180 k' : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) ∧
           Real.log (Df m / Df (m - 1)) - Real.log (Df (m + 1) / Df m) ≤ (LN_BDRY34_Q24 : ℝ) / (D24 : ℝ)) ∧
          t.getMem (w6CtrlAddr heap1 CTRL_SP) = BitVec.ofNat 64 sp ∧
          (∀ f < 16, f ≠ 7 → t.getMem (w6StackAddr heap1 (sp - 1) f) = sC.getMem (w6StackAddr heap1 (sp - 1) f)) ∧
          W14DPPreserved heap1 (sp - 1) sC t ∧
          stp ≤ (rem + 1) * iterCy ∧
          cy ≤ (rem + 1) * iterCy := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | _ rem ih =>
      intro swaps hsum stC valsC sC hpcC hx28C hx29C hx30C hsl2C hNC hspC hfrP hfrS hfrM
        hrealC hviewC hbdryC hconstC hredC hspanC hdetC hlatC hDoutC hDmC hdropC hceC
      -- Identical prefix (`91..161`), plus swap (`162..171`) + reduce_test (`172..182`) → `ih (swaps + 1)`!
      obtain ⟨a1, rFr0, hpa1, hma1, _, hx4_a1, hra1⟩ :=
        w14_dp_load_frame_x4_at hw hkp hp hsp1 (by omega) (idx := base + 91)
          (hfa 91 rfl)
          (hfa 92 rfl)
          (hfa 93 rfl)
          (hfa 94 rfl)
          (hfa 95 rfl)
          (hfa 96 rfl)
          hpcC hx28C hspC
      obtain ⟨a2, r97, hpa2, hma2, hx10_a2, hra2⟩ := step_ld_buf_ex (regions := regs1) (hfst 97 rfl a1 (by simpa only [Nat.add_assoc, base] using hpa1))
        (by simpa only [Nat.add_assoc, base] using hpa1) (dp_ctrl_buf hw hkp hp _ (hfr_ok 0 w14dec).1 (hfr_ok 0 w14dec).2 false) (i := 0) w14dec
        (by rw [hx4_a1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat w14dec) w14dec
      obtain ⟨a3, r98, hpa3, hma3, hx9_a3, hra3⟩ := step_ld_buf_ex (regions := regs1) (hfst 98 rfl a2 (by simpa only [Nat.add_assoc, base] using hpa2))
        (by simpa only [Nat.add_assoc, base] using hpa2) (dp_ctrl_buf hw hkp hp _ (hfr_ok 1 w14dec).1 (hfr_ok 1 w14dec).2 false) (i := 0) w14dec
        (by rw [hra2 .x4 w14dec, hx4_a1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; w14db2_at 8) w14dec
      obtain ⟨a4, r99, hpa4, hma4, hx11_a4, hra4⟩ := step_add_ex (regions := regs1) (hfst 99 rfl a3 (by simpa only [Nat.add_assoc, base] using hpa3))
        (by simpa only [Nat.add_assoc, base] using hpa3) w14dec
      have hf100 : fetchAt (w6Image cfg1) a4.pc = some (w14JalAbs .x1 (w14EntryBase cfg1 + 3516) LBL_fn_local_lll) := by
        have h := fetch_of_slice hslTop (k := 100) (by rw [w14SolveBlockTopDPCode_length]; decide) (by simpa only [Nat.add_assoc, base] using hpa4)
        rwa [dp_slot_100 (w14EntryBase cfg1) b2 tInner] at h
      have ha4_pc : a4.pc = pcAt (w14EntryBase cfg1 + 3516) := by
        rw [hpa4]; refine congrArg pcAt ?_; unfold w14OffTopDP; omega
      obtain ⟨a5, r100, hpa5, hma5, hx1_a5, hra5⟩ := step_jal_ex (regions := regs1) hf100 ha4_pc
        (w14JalAbs_target (w14EntryBase cfg1 + 3516) LBL_fn_local_lll (by have := hw.hs1.entry_lt_2p20; omega) (by unfold LBL_fn_local_lll; decide)) w14dec
      have hma5_C : a5.mem = sC.mem := hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))
      have hret101 : pcAt (w14EntryBase cfg1 + 3516 + 1) = pcAt (base + 101) := by refine congrArg pcAt ?_; unfold base w14OffTopDP; omega
      have hx10_a5 : a5.getReg .x10 = BitVec.ofNat 64 pos := by
        rw [hra5 .x10 w14dec, hra4 .x10 w14dec, hra3 .x10 w14dec, hx10_a2, Nat.mul_zero, Nat.add_zero]
        unfold rdW MachineState.getMem; rw [hma1]; exact hfrP
      have hx11_a5 : a5.getReg .x11 = BitVec.ofNat 64 (pos + s_len) := by
        rw [hra5 .x11 w14dec, hx11_a4, hra3 .x10 w14dec, hx10_a2, hx9_a3, Nat.mul_zero, Nat.add_zero]
        have h1 : rdW a1 (heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 0) * 8)) = BitVec.ofNat 64 pos := by
          unfold rdW MachineState.getMem; rw [hma1]; exact hfrP
        have h2 : rdW a2 (heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 1) * 8) + 0) = BitVec.ofNat 64 s_len := by
          unfold rdW MachineState.getMem; rw [hma2, hma1]; exact hfrS
        rw [h1, h2, bv64_add]
      obtain ⟨b0, stL, cyL, valsL, stLll, cL, hpb0, hx28_b0, hx29_b0, hx30_b0, hrealL, hviewL, hbdryL, hconstL, hredL,
              hlovL, hDleL, hDoutL, hgdL, hlatL, hspanL, hslotsL, hextL, hstL, hcyL⟩ :=
        w6_local_lll_span_at hw.hs1 hkp hp n pos (pos + s_len) valsC stC a5 (pcAt (base + 101)) hpa5
          (by rw [hx1_a5, hret101]) (dp_pc_even (base + 101) (by omega)) hx10_a5 hx11_a5
          ((hra5 .x28 w14dec).trans ((hra4 .x28 w14dec).trans ((hra3 .x28 w14dec).trans ((hra2 .x28 w14dec).trans ((hra1 .x28 w14dec w14dec w14dec).trans hx28C)))))
          ((hra5 .x29 w14dec).trans ((hra4 .x29 w14dec).trans ((hra3 .x29 w14dec).trans ((hra2 .x29 w14dec).trans ((hra1 .x29 w14dec w14dec w14dec).trans hx29C)))))
          (by omega) hstop hn (by unfold MachineState.getMem; rw [hma5_C]; exact hsl2C)
          (realizes_of_memory hrealC hma5_C) hviewC hbdryC hconstC (hredC.mono (by omega))
      have hfp_b0 : W14DPPreserved heap1 (sp - 1) sC b0 :=
        W14DPPreserved.of_framePreserved (w14DA_fp_of_mem_eq_left (localLLL_preserves_frame (sp := sp - 1) (by omega) hslotsL hextL).1 hma5_C)
      have hb0_sp : b0.getMem (w6CtrlAddr heap1 CTRL_SP) = BitVec.ofNat 64 sp := by
        rw [w6CtrlAddr_eq]; exact (hextL (CTRL_SP * 8) w14dec w14dec (fun c hc => w14DBF_sp_ne c (w14DBF_sub7 c hc))).trans (by unfold MachineState.getMem; rw [hma5_C]; exact hspC)
      have hb0_fr : ∀ f < 16, b0.getMem (w6StackAddr heap1 (sp - 1) f) = sC.getMem (w6StackAddr heap1 (sp - 1) f) := fun f hf => by
        have hok := hfr_ok f hf; unfold w6StackAddr
        exact (hextL _ hok.1 hok.2 (fun c hc => w14DBF_stk_ne _ _ c (w14DBF_sub7 c hc))).trans (by unfold MachineState.getMem; rw [hma5_C])
      obtain ⟨b1, rFr1, hpb1, hmb1, _, hx4_b1, hrb1⟩ :=
        w14_dp_load_frame_x4_at hw hkp hp hsp1 (by omega) (idx := base + 101)
          (hfa 101 rfl)
          (hfa 102 rfl)
          (hfa 103 rfl)
          (hfa 104 rfl)
          (hfa 105 rfl)
          (hfa 106 rfl)
          hpb0 hx28_b0 hb0_sp
      obtain ⟨b2s, r107, hpb2, hmb2, hx10_b2, hrb2⟩ := step_ld_buf_ex (regions := regs1) (hfst 107 rfl b1 (by simpa only [Nat.add_assoc, base] using hpb1))
        (by simpa only [Nat.add_assoc, base] using hpb1) (dp_ctrl_buf hw hkp hp _ (hfr_ok 0 w14dec).1 (hfr_ok 0 w14dec).2 false) (i := 0) w14dec
        (by rw [hx4_b1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat w14dec) w14dec
      obtain ⟨b3, r108, hpb3, hmb3, hx11_b3, hrb3⟩ := step_ld_buf_ex (regions := regs1) (hfst 108 rfl b2s (by simpa only [Nat.add_assoc, base] using hpb2))
        (by simpa only [Nat.add_assoc, base] using hpb2) (dp_ctrl_buf hw hkp hp _ (hfr_ok 4 w14dec).1 (hfr_ok 4 w14dec).2 false) (i := 0) w14dec
        (by rw [hrb2 .x4 w14dec, hx4_b1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; w14db2_at 32) w14dec
      obtain ⟨b4, r109, hpb4, hmb4, hx1_b4, hrb4⟩ := step_jal_ex (regions := regs1)
        (hfst 109 rfl b3 (by simpa only [Nat.add_assoc, base] using hpb3))
        (by simpa only [Nat.add_assoc, base] using hpb3) (dp_jal_to_hkz (w14EntryBase cfg1) (by have := hw.hs1.entry_lt_2p20; omega)) w14dec
      have hmb4_b0 : b4.mem = b0.mem := hmb4.trans (hmb3.trans (hmb2.trans hmb1))
      have hx10_b4 : b4.getReg .x10 = BitVec.ofNat 64 pos := by
        rw [hrb4 .x10 w14dec, hrb3 .x10 w14dec, hx10_b2, Nat.mul_zero, Nat.add_zero]
        unfold rdW MachineState.getMem; rw [hmb1]; exact (hb0_fr 0 w14dec).trans hfrP
      have hx11_b4 : b4.getReg .x11 = BitVec.ofNat 64 m := by
        rw [hrb4 .x11 w14dec, hx11_b3, Nat.mul_zero, Nat.add_zero]
        unfold rdW MachineState.getMem; rw [hmb2, hmb1]; exact (hb0_fr 4 w14dec).trans hfrM
      have hspan_ref_L : BlockSubspaceSpan st_ref.b stLll.b pos s_len :=
        hspan_ref.trans (by simpa only [Nat.add_sub_cancel_left] using (hspanC (pos + s_len) le_rfl hstop).trans (hspanL (pos + s_len) le_rfl hstop))
      have hD_ref_L : ∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stLll j = D st_ref j := fun j hj =>
        (hDoutL j hj).trans ((hDoutC j hj).trans (hD_ref_out j hj))
      have hceil_L : ∀ j < n, caBSq stLll 0 j ≤ (2 : ℝ) ^ (1000 : Nat) :=
        hceil_from_lll stLll hbdryL hredL hlovL hspan_ref_L hD_ref_L
      have hret110 : pcAt (base + 101 + 6 + 1 + 1 + 1) = pcAt (base + 110) := by refine congrArg pcAt ?_; omega
      have hx30_b4 : b4.getReg .x30 = sC.getReg .x30 :=
        (hrb4 .x30 w14dec).trans ((hrb3 .x30 w14dec).trans ((hrb2 .x30 w14dec).trans
          ((hrb1 .x30 w14dec w14dec w14dec).trans (hx30_b0.trans ((hra5 .x30 w14dec).trans
            ((hra4 .x30 w14dec).trans ((hra3 .x30 w14dec).trans ((hra2 .x30 w14dec).trans
              (hra1 .x30 w14dec w14dec w14dec)))))))))
      have hhkz_res : ∃ c0 stH1 cyH1 valsH1 stH1_s,
          Cps (w6Image cfg1) (some regs1) b4 c0 stH1 cyH1 ∧
          c0.pc = pcAt (base + 110) ∧
          c0.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
          c0.getReg .x29 = BitVec.ofNat 64 heap1 ∧
          c0.getReg .x30 = sC.getReg .x30 ∧
          Realizes c0 heap1 valsH1 ∧
          Controller64.NativeView (project valsH1) stH1_s ∧
          TargetBounds.Boundary stH1_s ∧
          CellLovasz64.Constants valsH1 ∧
          PrefixSizeReduced stH1_s.b (pos + m) ∧
          (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + m ≤ j.1) → D stH1_s j = D stLll j) ∧
          Hex.GramSchmidt.Int.gramDet stH1_s.b n le_rfl = Hex.GramSchmidt.Int.gramDet stLll.b n le_rfl ∧
          (∀ v, Hex.Matrix.memLattice stH1_s.b v ↔ Hex.Matrix.memLattice stLll.b v) ∧
          (∀ bound (hb1 : pos + m ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan stLll.b stH1_s.b pos (bound - pos)) ∧
          (∀ i < m - 1, Real.log (caBSq stH1_s pos i) - Real.log (caBSq stH1_s pos (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) ∧
          (∀ j, 2 ≤ j → j ≤ m → ∀ k', 2 ≤ k' → k' ≤ j →
            (∑ u ∈ Finset.Ico (j - k') (j - 1), Real.log (caBSq stH1_s pos u)) -
              ((k' - 1 : Nat) : ℝ) * Real.log (caBSq stH1_s pos (j - 1)) ≤
                ((k' : Int) * ((lnGbCENat180 k' : Int) + 4096) : ℝ) / (D24 : ℝ)) ∧
          c0.getMem (w6CtrlAddr heap1 CTRL_SP) = BitVec.ofNat 64 sp ∧
          (∀ f < 16, c0.getMem (w6StackAddr heap1 (sp - 1) f) = b0.getMem (w6StackAddr heap1 (sp - 1) f)) ∧
          W14DPPreserved heap1 (sp - 1) b0 c0 ∧
          stH1 ≤ w14DualHkzBudget cBound2 cfg1.beta ∧
          cyH1 ≤ w14DualHkzBudget cBound2 cfg1.beta := by
        by_cases hm1eq : m = 1
        · subst hm1eq
          obtain ⟨c0, cM1, hpc0, hx28_c0, hx29_c0, hx30_c0, hmem_c0⟩ :=
            w14_dual_hkz_m1_at hw hkp hp (by omega) hslHkz hpb4 (by rw [hx1_b4, hret110]) (dp_pc_align (base + 110) (by omega))
              hx10_b4 hx11_b4
              ((hrb4 .x28 w14dec).trans ((hrb3 .x28 w14dec).trans ((hrb2 .x28 w14dec).trans ((hrb1 .x28 w14dec w14dec w14dec).trans hx28_b0))))
              ((hrb4 .x29 w14dec).trans ((hrb3 .x29 w14dec).trans ((hrb2 .x29 w14dec).trans ((hrb1 .x29 w14dec w14dec w14dec).trans hx29_b0))))
          have hreal_c0 : Realizes c0 heap1 valsL := by
            intro cell hpl; have hhold := hrealL cell hpl
            have hfr : CellHeap64.Frame b0 c0 heap1 cell := fun idx hidx => by
              have hlt : (cell.wordAddress heap1 idx).toNat < heap1 + CellLayout64.scratchBytes := dp_wordAddress_lt (heap := heap1) hpl hidx (hw.hs1.layout_facts hkp hp).2.2.2.2
              have h1 := hmem_c0 _ (cell.wordAddress heap1 idx).isLt (by unfold W6_BASE_OFF; omega) (by unfold W6_BASE_OFF; omega) (by unfold W6_BASE_OFF; omega) (by unfold W6_BASE_OFF; omega) (by unfold W6_BASE_OFF; omega)
              unfold rdW MachineState.getMem at h1; rw [hmb4_b0] at h1; unfold MachineState.getMem; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
            exact ⟨CellHeap64.Frame.valid hfr hhold.1, (CellHeap64.Frame.value hfr hhold.1).trans hhold.2⟩
          refine ⟨c0, 17, 17, valsL, stLll, cM1,
            by rw [hpc0, dp_pc_even (base + 110) (by omega)], hx28_c0, hx29_c0, hx30_c0.trans hx30_b4,
            hreal_c0, hviewL, hbdryL, hconstL, hredL.mono (by omega),
            fun _ _ => rfl, rfl, fun _ => Iff.rfl, fun _ hb1 hb2' => BlockSubspaceSpan.refl _ _ _ (by omega),
            fun i hi => by omega, fun j hj1 hj2 => by omega,
            by rw [w6CtrlAddr_eq]; change rdW c0 (heap1 + W6_BASE_OFF + 40) = _; rw [hmem_c0 _ (hlt64_c 40 w14dec) (by omega) (by omega) (by omega) (by omega) (by omega), show rdW b4 _ = rdW b0 _ by unfold rdW MachineState.getMem; rw [hmb4_b0]]; exact hb0_sp,
            fun f hf => by rw [dp_stack_addr_eq]; change rdW c0 _ = _; rw [hmem_c0 _ (hlt64_c _ (hfr_ok f hf).1) (by have : W6_STACK_OFF = 512 := rfl; omega) (by have : W6_STACK_OFF = 512 := rfl; omega) (by have : W6_STACK_OFF = 512 := rfl; omega) (by have : W6_STACK_OFF = 512 := rfl; omega) (by have : W6_STACK_OFF = 512 := rfl; omega), show rdW b4 _ = rdW b0 _ by unfold rdW MachineState.getMem; rw [hmb4_b0]],
            ⟨fun sl hsl => by
              have hsl64 : sl < 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; omega
              have hne : ∀ idx, idx < 64 → (slotAddress heap1 sl).toNat ≠ heap1 + W6_BASE_OFF + idx * 8 := fun idx _ => by
                have : (slotAddress heap1 sl).toNat = heap1 + 8 * sl := by
                  unfold slotAddress; rw [bv64_toNat_eq (by omega)]
                have : W6_BASE_OFF = 297132359760 := rfl; omega
              have h1 := hmem_c0 _ (slotAddress heap1 sl).isLt (hne 39 w14dec) (hne 40 w14dec) (hne 33 w14dec) (hne 34 w14dec) (hne 43 w14dec)
              unfold rdW MachineState.getMem at h1; rw [hmb4_b0] at h1; unfold MachineState.getMem; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1,
            fun off hoff hal hcat => by
              have hne : off ≠ 312 ∧ off ≠ 320 ∧ off ≠ 264 ∧ off ≠ 272 ∧ off ≠ 344 := by
                have : W6_STACK_OFF = 512 := rfl; have : W6_CE_OFF = 9480 := rfl
                rcases hcat with h1 | ⟨h2a, _⟩ | ⟨h3a, _⟩
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
                  rcases h1 with rfl|rfl|rfl|rfl|rfl <;> (try dsimp only [CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE]) <;> omega
                · omega
                · omega
              have h1 := hmem_c0 _ (hlt64_c off hoff) (by omega) (by omega) (by omega) (by omega) (by omega)
              unfold rdW MachineState.getMem at h1; rw [hmb4_b0] at h1; exact h1⟩,
            by unfold w14DualHkzBudget; omega, by unfold w14DualHkzBudget; omega⟩
        · obtain ⟨c0, stH1, cyH1, valsH1, stH1_s, cH1, hpc0, hx28_c0, hx29_c0, hx30_c0, hrealH1, hviewH1, hbdryH1, hconstH1,
                  hredH1, hDH1, hgdH1, hlatH1, hspanH1, hlovH1, hceH1, hslotsH1, hextH1, hstH1, hcyH1⟩ :=
            w14_dual_hkz_at hw hkp hp hn (by omega) hm47 hmMax2 hbMax2 (by omega) hstop_orig hcMono2 hChild2
              hslTramp hslNest hslUnpkR hslPackR hslSvp hslHkz hslLib hslEucl hpb4 (by rw [hx1_b4, hret110]) (dp_pc_align (base + 110) (by omega))
              hx10_b4 hx11_b4
              ((hrb4 .x28 w14dec).trans ((hrb3 .x28 w14dec).trans ((hrb2 .x28 w14dec).trans ((hrb1 .x28 w14dec w14dec w14dec).trans hx28_b0))))
              ((hrb4 .x29 w14dec).trans ((hrb3 .x29 w14dec).trans ((hrb2 .x29 w14dec).trans ((hrb1 .x29 w14dec w14dec w14dec).trans hx29_b0))))
              (by unfold MachineState.getMem; rw [hmb4_b0]; exact (hfp_b0.1 2 (by simp)).trans hsl2C)
              (by unfold MachineState.getMem; rw [hmb4_b0]; exact (hfp_b0.2 (CTRL_N * 8) w14dec w14dec (Or.inl (by simp))).trans hNC)
              (realizes_of_memory hrealL hmb4_b0) hviewL hbdryL hconstL
              (fun r hr1 hr2 => by unfold MachineState.getMem; rw [hmb4_b0]; exact (hfp_b0.ceValid hbeta180 hceC) r hr1 hr2)
              (hredL.mono (by omega)) (fun u hu => by
                have h := w14_lovasz_to_caBSq_ratio hbdryL (by omega) (hredL.mono (by omega))
                  (hlovL (pos + u + 1) (by omega) (by omega) (by omega))
                simpa only [show pos + u + 1 - pos - 1 = u by omega, show pos + u + 1 - pos = u + 1 by omega] using h)
              hceil_L hbdry_floor
              (hspan_floor.trans (by simpa only [Nat.add_sub_cancel_left] using (hspanC (pos + s_orig) (by omega) hstop_orig).trans (hspanL (pos + s_orig) (by omega) hstop_orig)))
              hfloor_orig
          have hfp_c0 : W14DPPreserved heap1 (sp - 1) b0 c0 :=
            ⟨fun sl hsl => (hslotsH1 sl hsl).trans (by unfold MachineState.getMem; rw [hmb4_b0]),
             fun off hoff hal hcat => (hextH1 off (by
               rcases hcat with h1 | ⟨_, h2b⟩ | h3
               · left; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
                 rcases h1 with rfl|rfl|rfl|rfl|rfl <;> (try dsimp only [CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE]) <;> omega
               · left; omega
               · right; exact h3) hal (fun c hc => w14DBF_cat_ne hcat c (w14DBF_sub16 c hc))).trans (by unfold MachineState.getMem; rw [hmb4_b0])⟩
          refine ⟨c0, stH1, cyH1, valsH1, stH1_s, cH1,
            hpc0, hx28_c0, hx29_c0, hx30_c0.trans hx30C.symm,
            hrealH1, hviewH1, hbdryH1, hconstH1, hredH1, hDH1, hgdH1, hlatH1, hspanH1, hlovH1, hceH1,
            by rw [w6CtrlAddr_eq]; exact (hextH1 (CTRL_SP * 8) (Or.inl (by decide)) (by decide) (fun c hc => w14DBF_sp_ne c (w14DBF_sub16 c hc))).trans (by unfold MachineState.getMem; rw [hmb4_b0]; exact hb0_sp),
            fun f hf => by
              have hok := hfr_ok f hf; unfold w6StackAddr
              exact (hextH1 _ (Or.inl (by omega)) hok.2 (fun c hc => w14DBF_stk_ne _ _ c (w14DBF_sub16 c hc))).trans (by unfold MachineState.getMem; rw [hmb4_b0]),
            hfp_c0, hstH1, hcyH1⟩
      obtain ⟨c0, stH1, cyH1, valsH1, stH1_s, cH1, hpc0, hx28_c0, hx29_c0, hx30_c0, hrealH1, hviewH1, hbdryH1, hconstH1,
              hredH1, hDH1, hgdH1, hlatH1, hspanH1, hlovH1, hceH1, hc0_sp, hc0_fr, hfp_c0, hstH1, hcyH1⟩ := hhkz_res
      obtain ⟨c1, rFr2, hpc1, hmc1, _, hx4_c1, hrc1⟩ :=
        w14_dp_load_frame_x4_at hw hkp hp hsp1 (by omega) (idx := base + 110)
          (hfa 110 rfl)
          (hfa 111 rfl)
          (hfa 112 rfl)
          (hfa 113 rfl)
          (hfa 114 rfl)
          (hfa 115 rfl)
          hpc0 hx28_c0 hc0_sp
      obtain ⟨c2, r116, hpc2, hmc2, hx9_c2, hrc2⟩ := step_ld_buf_ex (regions := regs1) (hfst 116 rfl c1 (by simpa only [Nat.add_assoc, base] using hpc1))
        (by simpa only [Nat.add_assoc, base] using hpc1) (dp_ctrl_buf hw hkp hp _ (hfr_ok 4 w14dec).1 (hfr_ok 4 w14dec).2 false) (i := 0) w14dec
        (by rw [hx4_c1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; w14db2_at 32) w14dec
      obtain ⟨c3, r117, hpc3, hwc3, hfc3, hrc3⟩ := step_sd_buf_ex (regions := regs1) (hfst 117 rfl c2 (by simpa only [Nat.add_assoc, base] using hpc2))
        (by simpa only [Nat.add_assoc, base] using hpc2) (dp_ctrl_buf hw hkp hp _ (hfr_ok 7 w14dec).1 (hfr_ok 7 w14dec).2 true) (i := 0) w14dec
        (by rw [hrc2 .x4 w14dec, hx4_c1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; w14db2_at 56)
      have hmc3_c0 : ∀ a, a < 2 ^ 64 → a ≠ heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 7) * 8) → rdW c3 a = rdW c0 a := fun a ha hne => by
        rw [hfc3 a ha (by simpa only [Nat.mul_zero, Nat.add_zero] using hne)]; unfold rdW MachineState.getMem; rw [hmc2, hmc1]
      have hreal_c3 : Realizes c3 heap1 valsH1 := by
        intro cell hpl; have hhold := hrealH1 cell hpl
        have hfr : CellHeap64.Frame c0 c3 heap1 cell := fun idx hidx => by
          have hlt : (cell.wordAddress heap1 idx).toNat < heap1 + CellLayout64.scratchBytes := dp_wordAddress_lt (heap := heap1) hpl hidx (hw.hs1.layout_facts hkp hp).2.2.2.2
          have h1 := hmc3_c0 _ (cell.wordAddress heap1 idx).isLt (by unfold W6_BASE_OFF; omega)
          unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
        exact ⟨CellHeap64.Frame.valid hfr hhold.1, (CellHeap64.Frame.value hfr hhold.1).trans hhold.2⟩
      have hfp_c3 : W14DPPreserved heap1 (sp - 1) c0 c3 :=
        ⟨fun sl hsl => by
          have hsl64 : sl < 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; omega
          have hne : (slotAddress heap1 sl).toNat ≠ heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 7) * 8) := by
            have : (slotAddress heap1 sl).toNat = heap1 + 8 * sl := by
              unfold slotAddress; rw [bv64_toNat_eq (by omega)]
            have : W6_BASE_OFF = 297132359760 := rfl; omega
          have h1 := hmc3_c0 _ (slotAddress heap1 sl).isLt hne; unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1,
        fun off hoff hal hcat => by
          have hne : off ≠ W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 7) * 8 := by
            have : W6_STACK_OFF = 512 := rfl; have : W6_FRAME_WORDS = 16 := rfl; have : W6_CE_OFF = 9480 := rfl
            rcases hcat with h1 | ⟨_, h2b⟩ | ⟨h3a, _⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
              rcases h1 with rfl|rfl|rfl|rfl|rfl <;> (try dsimp only [CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE]) <;> omega
            · omega
            · omega
          have h1 := hmc3_c0 _ (hlt64_c off hoff) (by omega); unfold rdW at h1; exact h1⟩
      have hfp_C_c3 : W14DPPreserved heap1 (sp - 1) sC c3 := (hfp_b0.trans hfp_c0).trans hfp_c3
      have hc3_fr_oth : ∀ f < 16, f ≠ 7 → c3.getMem (w6StackAddr heap1 (sp - 1) f) = sC.getMem (w6StackAddr heap1 (sp - 1) f) := fun f hf h7 => by
        rw [dp_stack_addr_eq]; change rdW c3 _ = _; rw [hmc3_c0 _ (hlt64_c _ (hfr_ok f hf).1) (by omega)]
        change c0.getMem (w6StackAddr heap1 (sp - 1) f) = _; exact (hc0_fr f hf).trans (hb0_fr f hf)
      have hc3_fr7 : c3.getMem (w6StackAddr heap1 (sp - 1) 7) = BitVec.ofNat 64 m := by
        rw [dp_stack_addr_eq]; change rdW c3 _ = _
        rw [show heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 7) * 8) =
                heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 7) * 8) + 8 * 0 by omega, hwc3, hx9_c2, Nat.mul_zero, Nat.add_zero]
        unfold rdW MachineState.getMem; rw [hmc1]; exact (hc0_fr 4 w14dec).trans ((hb0_fr 4 w14dec).trans hfrM)
      obtain ⟨d0, stH2, cyH2, valsH2, stH2_s, cH2, hpd0, hx4_d0, hx28_d0, hx29_d0, hx30_d0, hrealH2, hviewH2, hbdryH2, hconstH2,
              hredH2, hspanH2, hgdH2, hlatH2, hDH2, hsvpH2, hd0_sp, hd0_fr, hfp_d0, hstH2, hcyH2⟩ :=
        w14_dp_hkz2_at hw hkp hp hn hs2 (by omega) hstop hb2 hm1 hmb hsp1 hsp5 hChild hslTop
          stH1_s valsH1 c3 (by simpa only [Nat.add_assoc, base] using hpc3)
          ((hrc3 .x28).trans ((hrc2 .x28 w14dec).trans ((hrc1 .x28 w14dec w14dec w14dec).trans hx28_c0)))
          ((hrc3 .x29).trans ((hrc2 .x29 w14dec).trans ((hrc1 .x29 w14dec w14dec w14dec).trans hx29_c0)))
          ((hfp_C_c3.1 2 (by simp)).trans hsl2C)
          ((hfp_C_c3.2 (CTRL_N * 8) w14dec w14dec (Or.inl (by simp))).trans hNC)
          (by rw [w6CtrlAddr_eq]; change rdW c3 (heap1 + W6_BASE_OFF + 40) = _; rw [hmc3_c0 _ (hlt64_c 40 w14dec) (by have : W6_STACK_OFF = 512 := rfl; omega)]; exact hc0_sp)
          ((hc3_fr_oth 0 w14dec w14dec).trans hfrP)
          ((hc3_fr_oth 1 w14dec w14dec).trans hfrS)
          hc3_fr7 hreal_c3 hviewH1 hbdryH1 hconstH1 hredH1 (W6CEValid.mono hb2_beta (hfp_C_c3.ceValid hbeta180 hceC))
      have hlovH2_lo : ∀ i < m - 1, Real.log (caBSq stH2_s pos i) - Real.log (caBSq stH2_s pos (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ) := fun i hi => by
        have h1 : caBSq stH2_s pos i = caBSq stH1_s pos i := by
          unfold caBSq; rw [dif_pos (by omega), dif_pos (by omega), hDH2 ⟨pos + i + 1, by omega⟩ (Or.inl (by dsimp; omega)), hDH2 ⟨pos + i, by omega⟩ (Or.inl (by dsimp; omega))]
        have h2 : caBSq stH2_s pos (i + 1) = caBSq stH1_s pos (i + 1) := by
          unfold caBSq; rw [dif_pos (by omega), dif_pos (by omega), hDH2 ⟨pos + (i + 1) + 1, by omega⟩ (Or.inl (by dsimp; omega)), hDH2 ⟨pos + (i + 1), by omega⟩ (Or.inl (by dsimp; omega))]
        rw [h1, h2]; exact hlovH1 i hi
      have hceH2_lo : ∀ j, 2 ≤ j → j ≤ m → ∀ k', 2 ≤ k' → k' ≤ j →
          (∑ u ∈ Finset.Ico (j - k') (j - 1), Real.log (caBSq stH2_s pos u)) -
            ((k' - 1 : Nat) : ℝ) * Real.log (caBSq stH2_s pos (j - 1)) ≤
              ((k' : Int) * ((lnGbCENat180 k' : Int) + 4096) : ℝ) / (D24 : ℝ) := fun j hj1 hj2 k' hk1 hk2 => by
        have hca : ∀ u < m, caBSq stH2_s pos u = caBSq stH1_s pos u := fun u hu => by
          unfold caBSq; rw [dif_pos (by omega), dif_pos (by omega), hDH2 ⟨pos + u + 1, by omega⟩ (Or.inl (by dsimp; omega)), hDH2 ⟨pos + u, by omega⟩ (Or.inl (by dsimp; omega))]
        have hsum : ∑ u ∈ Finset.Ico (j - k') (j - 1), Real.log (caBSq stH2_s pos u) =
            ∑ u ∈ Finset.Ico (j - k') (j - 1), Real.log (caBSq stH1_s pos u) :=
          Finset.sum_congr rfl fun u hu => by rw [hca u (by have := Finset.mem_Ico.mp hu; omega)]
        rw [hsum, hca (j - 1) (by omega)]; exact hceH1 j hj1 hj2 k' hk1 hk2
      have hD_H2_out : ∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stH2_s j = D stPre j := fun j hj =>
        (hDH2 j (by rcases hj with h | h; exact Or.inl (by omega); exact Or.inr h)).trans
          ((hDH1 j (by rcases hj with h | h; exact Or.inl h; exact Or.inr (by omega))).trans ((hDoutL j hj).trans (hDoutC j hj)))
      have hD_H2_m_le_C : D stH2_s ⟨pos + m, by omega⟩ ≤ D stC ⟨pos + m, by omega⟩ := by
        rw [hDH2 ⟨pos + m, by omega⟩ (Or.inl le_rfl), hDH1 ⟨pos + m, by omega⟩ (Or.inr le_rfl)]; exact hDleL ⟨pos + m, by omega⟩
      have hspan_H2 : ∀ bound (hb1 : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan stPre.b stH2_s.b pos (bound - pos) := fun bound hb1 hb2' =>
        ((hspanC bound hb1 hb2').trans (hspanL bound hb1 hb2')).trans
          ((hspanH1 bound (by omega) hb2').trans (BlockSubspaceSpan.of_subblock (by omega) (by omega) (by omega) (hspanH2 bound hb1 hb2') (fun r h1 h2 => absurd h2 (by omega))))
      have hdet_H2 : Hex.GramSchmidt.Int.gramDet stH2_s.b n le_rfl = Hex.GramSchmidt.Int.gramDet stPre.b n le_rfl :=
        hgdH2.trans (hgdH1.trans (hgdL.trans hdetC))
      have hlat_H2 : ∀ v, Hex.Matrix.memLattice stH2_s.b v ↔ Hex.Matrix.memLattice stPre.b v := fun v =>
        (hlatH2 v).trans ((hlatH1 v).trans ((hlatL v).trans (hlatC v)))
      have hfp_C_d0 : W14DPPreserved heap1 (sp - 1) sC d0 := hfp_C_c3.trans hfp_d0
      have hd0_fr_oth : ∀ f < 16, f ≠ 7 → d0.getMem (w6StackAddr heap1 (sp - 1) f) = sC.getMem (w6StackAddr heap1 (sp - 1) f) := fun f hf h7 =>
        (hd0_fr f hf h7).trans (hc3_fr_oth f hf h7)
      have hx30_d0s : d0.getReg .x30 = sC.getReg .x30 :=
        hx30_d0.trans ((hrc3 .x30).trans ((hrc2 .x30 w14dec).trans ((hrc1 .x30 w14dec w14dec w14dec).trans hx30_c0)))
      obtain ⟨d1, r145, hpd1, hmd1, hx5_d1, hrd1⟩ := step_ld_buf_ex (regions := regs1) (hfst 145 rfl d0 hpd0)
        hpd0 (dp_ctrl_buf hw hkp hp _ (hfr_ok 0 w14dec).1 (hfr_ok 0 w14dec).2 false) (i := 0) w14dec
        (by rw [hx4_d0, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat w14dec) w14dec
      obtain ⟨d2, r146, hpd2, hmd2, hx9_d2, hrd2⟩ := step_ld_buf_ex (regions := regs1) (hfst 146 rfl d1 (by simpa only [Nat.add_assoc, base] using hpd1))
        (by simpa only [Nat.add_assoc, base] using hpd1) (dp_ctrl_buf hw hkp hp _ (hfr_ok 4 w14dec).1 (hfr_ok 4 w14dec).2 false) (i := 0) w14dec
        (by rw [hrd1 .x4 w14dec, hx4_d0, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; w14db2_at 32) w14dec
      obtain ⟨d3, r147, hpd3, hmd3, hx10_d3, hrd3⟩ := step_add_ex (regions := regs1) (hfst 147 rfl d2 (by simpa only [Nat.add_assoc, base] using hpd2))
        (by simpa only [Nat.add_assoc, base] using hpd2) w14dec
      have hf148 : fetchAt (w6Image cfg1) d3.pc = some (w14JalAbs .x1 (w14EntryBase cfg1 + 3564) LBL_fn_call_reduce_test) := by
        have h := fetch_of_slice hslTop (k := 148) (by rw [w14SolveBlockTopDPCode_length]; decide) (by simpa only [Nat.add_assoc, base] using hpd3)
        rwa [dp_slot_148 (w14EntryBase cfg1) b2 tInner] at h
      have hd3_pc : d3.pc = pcAt (w14EntryBase cfg1 + 3564) := by
        rw [hpd3]; refine congrArg pcAt ?_; unfold w14OffTopDP; omega
      obtain ⟨d4, r148, hpd4, hmd4, hx1_d4, hrd4⟩ := step_jal_ex (regions := regs1) hf148 hd3_pc
        (w14JalAbs_target (w14EntryBase cfg1 + 3564) LBL_fn_call_reduce_test (by have := hw.hs1.entry_lt_2p20; omega) (by unfold LBL_fn_call_reduce_test; decide)) w14dec
      have hmd4_d0 : d4.mem = d0.mem := hmd4.trans (hmd3.trans (hmd2.trans hmd1))
      have hret149 : pcAt (w14EntryBase cfg1 + 3564 + 1) = pcAt (base + 149) := by refine congrArg pcAt ?_; unfold base w14OffTopDP; omega
      have hx10_d4 : d4.getReg .x10 = BitVec.ofNat 64 (pos + m) := by
        rw [hrd4 .x10 w14dec, hx10_d3, hrd2 .x5 w14dec, hx5_d1, hx9_d2, Nat.mul_zero, Nat.add_zero]
        have h1 : rdW d0 (heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 0) * 8)) = BitVec.ofNat 64 pos := by
          unfold rdW; exact (hd0_fr_oth 0 w14dec w14dec).trans hfrP
        have h2 : rdW d1 (heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 4) * 8) + 0) = BitVec.ofNat 64 m := by
          unfold rdW MachineState.getMem; rw [hmd1]; exact (hd0_fr_oth 4 w14dec w14dec).trans hfrM
        rw [h1, h2, bv64_add]
      have hps := w6_phase_safe_realized valsH2 stH2_s rFin hn hviewH2 hbdryH2 (hredH2.mono (by dsimp [rFin]; omega)) d0 heap1 hrealH2
      have hpv := CellReductionRow64.phase_native valsH2 stH2_s rFin hn hviewH2
      have hpb := hbdryH2.phase hn rFin
      have hpc3 := CellPersistent64.phase_constants valsH2 n (pos + m) hconstH2
      have hct : CellSafety64.Digits (CellReductionRow64.phase valsH2 n (pos + m) CellLovasz64.constantThree) 1 := by
        rw [hpc3.1]; norm_num [CellSafety64.Digits, TargetOperandBounds.Fits]
      have hcf : CellSafety64.Digits (CellReductionRow64.phase valsH2 n (pos + m) CellLovasz64.constantFifty) 1 := by
        rw [hpc3.2]; norm_num [CellSafety64.Digits, TargetOperandBounds.Fits]
      have hls := CellLovaszSafety64.native_safe (CellReductionRow64.phase valsH2 n (pos + m)) (stH2_s.sizeReduce (pos + m))
        rFin (by dsimp [rFin]; omega) hn hpv hpb hct hcf
      obtain ⟨e0, stR, cyR, cR, hpe0, hx28_e0, hx29_e0, hx30_e0, hrealR, hlov_res, hslotsR, hextR, hstR, hcyR⟩ :=
        w6_call_reduce_test_at hw.hs1 hkp hp n (pos + m) valsH2 d4 (pcAt (base + 149)) hpd4
          (by rw [hx1_d4, hret149]) (dp_pc_even (base + 149) (by omega)) hx10_d4
          ((hrd4 .x28 w14dec).trans ((hrd3 .x28 w14dec).trans ((hrd2 .x28 w14dec).trans ((hrd1 .x28 w14dec).trans hx28_d0))))
          ((hrd4 .x29 w14dec).trans ((hrd3 .x29 w14dec).trans ((hrd2 .x29 w14dec).trans ((hrd1 .x29 w14dec).trans hx29_d0))))
          hn (by omega) (by omega) (by unfold MachineState.getMem; rw [hmd4_d0]; exact (hfp_C_d0.1 2 (by simp)).trans hsl2C)
          (realizes_of_memory hrealH2 hmd4_d0) hps hls
      have hst_eq : stH2_s.sizeReduce (pos + m) = stH2_s :=
        sizeReduce_eq_self_of_prefixSizeReduced hbdryH2 (by omega) (hredH2.mono (by omega))
      let valsM := CellLovasz64.state (CellReductionRow64.phase valsH2 n (pos + m)) (pos + m)
      have hmv : Controller64.NativeView (project valsM) stH2_s := by
        have h1 := CellLovasz64.native_view (CellReductionRow64.phase valsH2 n (pos + m)) (pos + m) (stH2_s.sizeReduce (pos + m)) hpv
        rwa [hst_eq] at h1
      have hmc : CellLovasz64.Constants valsM := CellPersistent64.lovasz_constants (CellReductionRow64.phase valsH2 n (pos + m)) (pos + m) hpc3
      have hfp_C_e0 : W14DPPreserved heap1 (sp - 1) sC e0 :=
        hfp_C_d0.trans ⟨fun sl hsl => (hslotsR sl hsl).trans (by unfold MachineState.getMem; rw [hmd4_d0]),
          fun off h1 h2 h3 => (hextR off h1 h2 (fun c hc => w14DBF_cat_ne h3 c (w14DBF_sub3 c hc))).trans (by unfold MachineState.getMem; rw [hmd4_d0])⟩
      have he0_sp : e0.getMem (w6CtrlAddr heap1 CTRL_SP) = BitVec.ofNat 64 sp := by
        rw [w6CtrlAddr_eq]; exact (hextR (CTRL_SP * 8) w14dec w14dec (fun c hc => w14DBF_sp_ne c (w14DBF_sub3 c hc))).trans (by unfold MachineState.getMem; rw [hmd4_d0]; exact hd0_sp)
      have he0_fr : ∀ f < 16, f ≠ 7 → e0.getMem (w6StackAddr heap1 (sp - 1) f) = sC.getMem (w6StackAddr heap1 (sp - 1) f) := fun f hf h7 => by
        have hok := hfr_ok f hf; unfold w6StackAddr
        exact (hextR _ hok.1 hok.2 (fun c hc => w14DBF_stk_ne _ _ c (w14DBF_sub3 c hc))).trans (by unfold MachineState.getMem; rw [hmd4_d0]; exact hd0_fr_oth f hf h7)
      have hx30_e0s : e0.getReg .x30 = sC.getReg .x30 :=
        hx30_e0.trans ((hrd4 .x30 w14dec).trans ((hrd3 .x30 w14dec).trans ((hrd2 .x30 w14dec).trans ((hrd1 .x30 w14dec).trans hx30_d0s))))
      obtain ⟨e1, r149, hpe1, hme1, hx2_e1, hre1⟩ := step_ld_buf_ex (regions := regs1) (hfst 149 rfl e0 hpe0)
        hpe0 (dp_ctrl_buf hw hkp hp 16 w14dec w14dec false) (i := 0) w14dec
        (by rw [hx28_e0, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat w14dec) w14dec
      have hx2_neg : e1.getReg .x2 = if CellOuter64.negative (CellLovasz64.state (CellReductionRow64.phase valsH2 n (pos + m)) (pos + m)) then 1#64 else 0#64 := by
        rw [hx2_e1, Nat.mul_zero, Nat.add_zero]; unfold rdW
        have haddr : BitVec.ofNat 64 (heap1 + W6_BASE_OFF + 16) = w6CtrlAddr heap1 CTRL_LOVASZ_RES := by rw [w6CtrlAddr_eq]; rfl
        rw [haddr, hlov_res]
      have hgate : CellOuter64.negative (CellLovasz64.state (CellReductionRow64.phase valsH2 n (pos + m)) (pos + m)) ↔
          ¬ LLLBounds.Lovasz stH2_s rFin (by dsimp [rFin]; omega) := by
        have hcl := hpv.lovasz_classical _ _ rFin (by dsimp [rFin]; omega)
        have hiff := CellLovasz64.negative_iff_swap (CellReductionRow64.phase valsH2 n (pos + m)) (pos + m) hpc3
        have hiff' : CellOuter64.negative (CellLovasz64.state (CellReductionRow64.phase valsH2 n (pos + m)) (pos + m)) ↔
            Controller64.lovaszGuard (project (CellReductionRow64.phase valsH2 n (pos + m))) rFin.val (99 / 100) = false := hiff
        rw [hcl, show stH2_s.sizeReduce rFin.val = stH2_s from hst_eq] at hiff'
        exact ⟨fun h => decide_eq_false_iff_not.mp (hiff'.mp h), fun h => hiff'.mpr (decide_eq_false_iff_not.mpr h)⟩
      have hx2_pass : LLLBounds.Lovasz stH2_s rFin (by dsimp [rFin]; omega) → e1.getReg .x2 = 0#64 := fun h => by
        rw [hx2_neg, if_neg (fun hn => (hgate.mp hn) h)]
      have hx2_fail : ¬ LLLBounds.Lovasz stH2_s rFin (by dsimp [rFin]; omega) → e1.getReg .x2 = 1#64 := fun h => by
        rw [hx2_neg, if_pos (hgate.mpr h)]
      have cPre149 := ((((((guardedRuns_to_cps ((((rFr0.thenDo r97).thenDo r98).thenDo r99).thenDo r100)).trans cL).trans
        (guardedRuns_to_cps (((rFr1.thenDo r107).thenDo r108).thenDo r109))).trans cH1).trans
        (guardedRuns_to_cps ((rFr2.thenDo r116).thenDo r117))).trans cH2).trans
        ((guardedRuns_to_cps (((r145.thenDo r146).thenDo r147).thenDo r148)).trans cR)
      by_cases hlov99 : LLLBounds.Lovasz stH2_s rFin (by dsimp [rFin]; omega)
      · obtain ⟨tf, r150, hptf, hmtf, hrtf⟩ := step_beq_taken_ex (regions := regs1) (hfst 150 rfl e1 (by simpa only [Nat.add_assoc, base] using hpe1))
          (by simpa only [Nat.add_assoc, base] using hpe1) (by rw [hx2_pass hlov99, Compressor.Common.getReg_x0])
          (dp_pcAt_br base hb40 w14dec w14dec)
        have hmeq : tf.mem = e0.mem := hmtf.trans hme1
        have hseam := (lovasz_to_50_37_and_log (r := pos + m) hbdryH2 (by omega) (by omega) (hredH2.mono (by omega)) hlov99).2.trans
          (div_le_div_of_nonneg_right (show (LN_LLL_NAT : ℝ) ≤ (LN_BDRY34_Q24 : ℝ) by unfold LN_LLL_NAT LN_BDRY34_Q24 LN_BDRY34_NAT; norm_num) (by unfold D24; positivity))
        refine ⟨tf, _, _, valsM, stH2_s, cPre149.trans (guardedRuns_to_cps (r149.thenDo r150)), hptf,
          (hrtf .x28).trans ((hre1 .x28 w14dec).trans hx28_e0),
          (hrtf .x29).trans ((hre1 .x29 w14dec).trans hx29_e0),
          (hrtf .x30).trans ((hre1 .x30 w14dec).trans hx30_e0s),
          realizes_of_memory hrealR hmeq, hmv, hbdryH2, hmc, hredH2, hspan_H2, hdet_H2, hlat_H2, hD_H2_out,
          hmk_post stH2_s hbdryH2 hredH2 (hD_H2_out ⟨pos, by omega⟩ (Or.inl le_rfl)) (hD_H2_out ⟨pos + s_len, by omega⟩ (Or.inr le_rfl))
            (hD_H2_m_le_C.trans hDmC) hlovH2_lo hceH2_lo hsvpH2 (by simpa only [rFin, LN_BDRY34_Q24, Int.cast_natCast] using hseam),
          by unfold MachineState.getMem; rw [hmeq]; exact he0_sp,
          fun f hf h7 => by unfold MachineState.getMem; rw [hmeq]; exact he0_fr f hf h7,
          hfp_C_e0.trans ⟨fun _ _ => by unfold MachineState.getMem; rw [hmeq], fun _ _ _ _ => by unfold MachineState.getMem; rw [hmeq]⟩,
          by have h1 : iterCy ≤ (rem + 1) * iterCy := Nat.le_mul_of_pos_left _ (by omega); unfold iterCy w14DPLoopIterCy at h1 ⊢; omega,
          by have h1 : iterCy ≤ (rem + 1) * iterCy := Nat.le_mul_of_pos_left _ (by omega); unfold iterCy w14DPLoopIterCy at h1 ⊢; omega⟩
      · obtain ⟨e2, r150, hpe2, hme2, hre2⟩ := step_beq_nt_ex (regions := regs1) (hfst 150 rfl e1 (by simpa only [Nat.add_assoc, base] using hpe1))
          (by simpa only [Nat.add_assoc, base] using hpe1) (by rw [hx2_fail hlov99, Compressor.Common.getReg_x0]; decide)
        have hme2_e0 : e2.mem = e0.mem := hme2.trans hme1
        obtain ⟨f1, rFr3, hpf1, hmf1, _, hx4_f1, hrf1⟩ :=
          w14_dp_load_frame_x4_at hw hkp hp hsp1 (by omega) (idx := base + 151)
            (hfa 151 rfl)
            (hfa 152 rfl)
            (hfa 153 rfl)
            (hfa 154 rfl)
            (hfa 155 rfl)
            (hfa 156 rfl)
            (by simpa only [Nat.add_assoc, base] using hpe2) ((hre2 .x28).trans ((hre1 .x28 w14dec).trans hx28_e0)) (by unfold MachineState.getMem; rw [hme2_e0]; exact he0_sp)
        obtain ⟨f2, r157, hpf2, hmf2, hx5_f2, hrf2⟩ := step_ld_buf_ex (regions := regs1) (hfst 157 rfl f1 (by simpa only [Nat.add_assoc, base] using hpf1))
          (by simpa only [Nat.add_assoc, base] using hpf1) (dp_ctrl_buf hw hkp hp _ (hfr_ok 0 w14dec).1 (hfr_ok 0 w14dec).2 false) (i := 0) w14dec
          (by rw [hx4_f1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat w14dec) w14dec
        obtain ⟨f3, r158, hpf3, hmf3, hx9_f3, hrf3⟩ := step_ld_buf_ex (regions := regs1) (hfst 158 rfl f2 (by simpa only [Nat.add_assoc, base] using hpf2))
          (by simpa only [Nat.add_assoc, base] using hpf2) (dp_ctrl_buf hw hkp hp _ (hfr_ok 4 w14dec).1 (hfr_ok 4 w14dec).2 false) (i := 0) w14dec
          (by rw [hrf2 .x4 w14dec, hx4_f1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; w14db2_at 32) w14dec
        obtain ⟨f4, r159, hpf4, hmf4, hx10_f4, hrf4⟩ := step_add_ex (regions := regs1) (hfst 159 rfl f3 (by simpa only [Nat.add_assoc, base] using hpf3))
          (by simpa only [Nat.add_assoc, base] using hpf3) w14dec
        have hf160 : fetchAt (w6Image cfg1) f4.pc = some (w14JalAbs .x1 (w14EntryBase cfg1 + 3576) LBL_fn_test_lovasz34) := by
          have h := fetch_of_slice hslTop (k := 160) (by rw [w14SolveBlockTopDPCode_length]; decide) (by simpa only [Nat.add_assoc, base] using hpf4)
          rwa [dp_slot_160 (w14EntryBase cfg1) b2 tInner] at h
        have hf4_pc : f4.pc = pcAt (w14EntryBase cfg1 + 3576) := by
          rw [hpf4]; refine congrArg pcAt ?_; unfold w14OffTopDP; omega
        obtain ⟨f5, r160, hpf5, hmf5, hx1_f5, hrf5⟩ := step_jal_ex (regions := regs1) hf160 hf4_pc
          (w14JalAbs_target (w14EntryBase cfg1 + 3576) LBL_fn_test_lovasz34 (by have := hw.hs1.entry_lt_2p20; omega) (by unfold LBL_fn_test_lovasz34; decide)) w14dec
        have hmf5_e0 : f5.mem = e0.mem := hmf5.trans (hmf4.trans (hmf3.trans (hmf2.trans (hmf1.trans hme2_e0))))
        have hret161 : pcAt (w14EntryBase cfg1 + 3576 + 1) = pcAt (base + 161) := by refine congrArg pcAt ?_; unfold base w14OffTopDP; omega
        have hx10_f5 : f5.getReg .x10 = BitVec.ofNat 64 (pos + m) := by
          rw [hrf5 .x10 w14dec, hx10_f4, hrf3 .x5 w14dec, hx5_f2, hx9_f3, Nat.mul_zero, Nat.add_zero]
          have h1 : rdW f1 (heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 0) * 8)) = BitVec.ofNat 64 pos := by
            unfold rdW MachineState.getMem; rw [hmf1, hme2_e0]; exact (he0_fr 0 w14dec w14dec).trans hfrP
          have h2 : rdW f2 (heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 4) * 8) + 0) = BitVec.ofNat 64 m := by
            unfold rdW MachineState.getMem; rw [hmf2, hmf1, hme2_e0]; exact (he0_fr 4 w14dec w14dec).trans hfrM
          rw [h1, h2, bv64_add]
        obtain ⟨g0, st34, cy34, vals34, c34, hpg0, hx10_g0, hx28_g0, hx29_g0, hx30_g0, hreal34, hview34, hconst34, hslots34, hext34, hst34, hcy34⟩ :=
          w6_test_lovasz34_at hw.hs1 hkp hp n (pos + m) valsM stH2_s f5 (pcAt (base + 161)) hpf5
            (by rw [hx1_f5, hret161]) (dp_pc_even (base + 161) (by omega)) hx10_f5
            ((hrf5 .x28 w14dec).trans ((hrf4 .x28 w14dec).trans ((hrf3 .x28 w14dec).trans ((hrf2 .x28 w14dec).trans ((hrf1 .x28 w14dec w14dec w14dec).trans ((hre2 .x28).trans ((hre1 .x28 w14dec).trans hx28_e0)))))))
            ((hrf5 .x29 w14dec).trans ((hrf4 .x29 w14dec).trans ((hrf3 .x29 w14dec).trans ((hrf2 .x29 w14dec).trans ((hrf1 .x29 w14dec w14dec w14dec).trans ((hre2 .x29).trans ((hre1 .x29 w14dec).trans hx29_e0)))))))
            hn (by omega) (by omega) (realizes_of_memory hrealR hmf5_e0) hmv hbdryH2 hmc
        have hfp_C_g0 : W14DPPreserved heap1 (sp - 1) sC g0 :=
          hfp_C_e0.trans ⟨fun sl hsl => (hslots34 sl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; omega)).trans (by unfold MachineState.getMem; rw [hmf5_e0]),
            fun off h1 h2 h3 => (hext34 off h1 h2 (fun c hc => w14DBF_cat_ne h3 c (w14DBF_sub2a c hc))).trans (by unfold MachineState.getMem; rw [hmf5_e0])⟩
        have hg0_sp : g0.getMem (w6CtrlAddr heap1 CTRL_SP) = BitVec.ofNat 64 sp := by
          rw [w6CtrlAddr_eq]; exact (hext34 (CTRL_SP * 8) w14dec w14dec (fun c hc => w14DBF_sp_ne c (w14DBF_sub2a c hc))).trans (by unfold MachineState.getMem; rw [hmf5_e0]; exact he0_sp)
        have hg0_fr : ∀ f < 16, f ≠ 7 → g0.getMem (w6StackAddr heap1 (sp - 1) f) = sC.getMem (w6StackAddr heap1 (sp - 1) f) := fun f hf h7 => by
          have hok := hfr_ok f hf; unfold w6StackAddr
          exact (hext34 _ hok.1 hok.2 (fun c hc => w14DBF_stk_ne _ _ c (w14DBF_sub2a c hc))).trans (by unfold MachineState.getMem; rw [hmf5_e0]; exact he0_fr f hf h7)
        have hx30_g0s : g0.getReg .x30 = sC.getReg .x30 :=
          hx30_g0.trans ((hrf5 .x30 w14dec).trans ((hrf4 .x30 w14dec).trans ((hrf3 .x30 w14dec).trans ((hrf2 .x30 w14dec).trans ((hrf1 .x30 w14dec w14dec w14dec).trans ((hre2 .x30).trans ((hre1 .x30 w14dec).trans hx30_e0s)))))))
        have cPre161 := (cPre149.trans (guardedRuns_to_cps ((((((r149.thenDo r150).thenDo rFr3).thenDo r157).thenDo r158).thenDo r159).thenDo r160))).trans c34
        by_cases hfail34 : 4 * (D stH2_s rFin.succ * D stH2_s (Hex.GramSchmidt.prevRow rFin (by dsimp [rFin]; omega)).castSucc +
            Nu stH2_s rFin (Hex.GramSchmidt.prevRow rFin (by dsimp [rFin]; omega)) ^ 2) < 3 * (D stH2_s rFin.castSucc) ^ 2
        · -- 3/4 FAILED → `161` not taken, run `162..171` (`w6_call_swap_at`) + `172..182` (`w6_call_reduce_test_at`) → `91` and recurse `ih`!
          by_cases hrem0 : rem = 0
          · subst hrem0
            exfalso
            have hst99 : ¬ LLLBounds.Lovasz stH2_s rFin (by dsimp [rFin]; omega) := hlov99
            have hsw_lt := swapStep_D_lt_of_fail34 stH2_s hbdryH2 rFin (by dsimp [rFin]; omega) hfail34
            have hsw_bdry := hbdryH2.swap rFin (by dsimp [rFin]; omega) (lt_of_not_ge hst99)
            have hsw_span : BlockSubspaceSpan stPre.b (stH2_s.swapStep (pos + m)).b pos s_len := by
              have h1 := hspan_H2 (pos + s_len) le_rfl hstop
              have h2 := swapStep_blockSubspaceSpan stH2_s (pos := pos) (bound := pos + s_len) (k := pos + m) (by omega) (by omega) hstop
              simpa only [Nat.add_sub_cancel_left] using h1.trans h2
            have hdrop_next : (Hex.GramSchmidt.Int.gramDet (stH2_s.swapStep (pos + m)).b (pos + m) (by omega) : ℝ) ≤
                ((3 : ℝ) / 4) ^ (swaps + 1) * (Hex.GramSchmidt.Int.gramDet stPre.b (pos + m) (by omega) : ℝ) := by
              have hd_sw : (Hex.GramSchmidt.Int.gramDet (stH2_s.swapStep (pos + m)).b (pos + m) (by omega) : ℝ) = ((D (stH2_s.swapStep (pos + m)) ⟨pos + m, by omega⟩ : Int) : ℝ) := by
                have h := hsw_bdry.valid.d_eq (pos + m) (by omega); unfold D; exact_mod_cast h.symm
              have hd_pre : (Hex.GramSchmidt.Int.gramDet stPre.b (pos + m) (by omega) : ℝ) = ((D stPre ⟨pos + m, by omega⟩ : Int) : ℝ) := by
                have h := hbdry.valid.d_eq (pos + m) (by omega); unfold D; exact_mod_cast h.symm
              rw [hd_sw, hd_pre, pow_succ]
              have h1 : ((D (stH2_s.swapStep (pos + m)) ⟨pos + m, by omega⟩ : Int) : ℝ) ≤ ((3 : ℝ) / 4) * ((D stH2_s ⟨pos + m, by omega⟩ : Int) : ℝ) := by
                have hR : (4 : ℝ) * ((D (stH2_s.swapStep (pos + m)) ⟨pos + m, by omega⟩ : Int) : ℝ) < 3 * ((D stH2_s ⟨pos + m, by omega⟩ : Int) : ℝ) := by exact_mod_cast hsw_lt
                linarith only [hR]
              have h2 : ((D stH2_s ⟨pos + m, by omega⟩ : Int) : ℝ) ≤ ((D stC ⟨pos + m, by omega⟩ : Int) : ℝ) := by exact_mod_cast hD_H2_m_le_C
              nlinarith only [h1, h2, hdropC]
            have hcap := dm2hkz_top34_swaps_le hbdry.independent hsw_bdry.independent hstop hm1 (by omega) hsw_span hlllPre hdrop_next
            rw [hsmeq] at hcap; dsimp only [K_max] at hsum; omega
          obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
          obtain ⟨g1, r161, hpg1, hmg1, hrg1⟩ := step_beq_nt_ex (regions := regs1) (hfst 161 rfl g0 hpg0)
            hpg0 (by rw [hx10_g0, if_pos hfail34, Compressor.Common.getReg_x0]; decide)
          -- `162..171`: `w6_call_swap_at(pos + m)`
          obtain ⟨q1, rFr4, hpq1, hmq1, _, hx4_q1, hrq1⟩ :=
            w14_dp_load_frame_x4_at hw hkp hp hsp1 (by omega) (idx := base + 162)
              (hfa 162 rfl)
              (hfa 163 rfl)
              (hfa 164 rfl)
              (hfa 165 rfl)
              (hfa 166 rfl)
              (hfa 167 rfl)
              (by simpa only [Nat.add_assoc, base] using hpg1) ((hrg1 .x28).trans hx28_g0) (by unfold MachineState.getMem; rw [hmg1]; exact hg0_sp)
          obtain ⟨q2, r168, hpq2, hmq2, hx5_q2, hrq2⟩ := step_ld_buf_ex (regions := regs1) (hfst 168 rfl q1 (by simpa only [Nat.add_assoc, base] using hpq1))
            (by simpa only [Nat.add_assoc, base] using hpq1) (dp_ctrl_buf hw hkp hp _ (hfr_ok 0 w14dec).1 (hfr_ok 0 w14dec).2 false) (i := 0) w14dec
            (by rw [hx4_q1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat w14dec) w14dec
          obtain ⟨q3, r169, hpq3, hmq3, hx9_q3, hrq3⟩ := step_ld_buf_ex (regions := regs1) (hfst 169 rfl q2 (by simpa only [Nat.add_assoc, base] using hpq2))
            (by simpa only [Nat.add_assoc, base] using hpq2) (dp_ctrl_buf hw hkp hp _ (hfr_ok 4 w14dec).1 (hfr_ok 4 w14dec).2 false) (i := 0) w14dec
            (by rw [hrq2 .x4 w14dec, hx4_q1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; w14db2_at 32) w14dec
          obtain ⟨q4, r170, hpq4, hmq4, hx10_q4, hrq4⟩ := step_add_ex (regions := regs1) (hfst 170 rfl q3 (by simpa only [Nat.add_assoc, base] using hpq3))
            (by simpa only [Nat.add_assoc, base] using hpq3) w14dec
          have hf171 : fetchAt (w6Image cfg1) q4.pc = some (w14JalAbs .x1 (w14EntryBase cfg1 + 3587) LBL_fn_call_swap) := by
            have h := fetch_of_slice hslTop (k := 171) (by rw [w14SolveBlockTopDPCode_length]; decide) (by simpa only [Nat.add_assoc, base] using hpq4)
            rwa [dp_slot_171 (w14EntryBase cfg1) b2 tInner] at h
          have hq4_pc : q4.pc = pcAt (w14EntryBase cfg1 + 3587) := by
            rw [hpq4]; refine congrArg pcAt ?_; unfold w14OffTopDP; omega
          obtain ⟨q5, r171, hpq5, hmq5, hx1_q5, hrq5⟩ := step_jal_ex (regions := regs1) hf171 hq4_pc
            (w14JalAbs_target (w14EntryBase cfg1 + 3587) LBL_fn_call_swap (by have := hw.hs1.entry_lt_2p20; omega) (by unfold LBL_fn_call_swap; decide)) w14dec
          have hmq5_g0 : q5.mem = g0.mem := hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans (hmq1.trans hmg1))))
          have hret172 : pcAt (w14EntryBase cfg1 + 3587 + 1) = pcAt (base + 172) := by refine congrArg pcAt ?_; unfold base w14OffTopDP; omega
          have hx10_q5 : q5.getReg .x10 = BitVec.ofNat 64 (pos + m) := by
            rw [hrq5 .x10 w14dec, hx10_q4, hrq3 .x5 w14dec, hx5_q2, hx9_q3, Nat.mul_zero, Nat.add_zero]
            have h1 : rdW q1 (heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 0) * 8)) = BitVec.ofNat 64 pos := by
              unfold rdW MachineState.getMem; rw [hmq1, hmg1]; exact (hg0_fr 0 w14dec w14dec).trans hfrP
            have h2 : rdW q2 (heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 4) * 8) + 0) = BitVec.ofNat 64 m := by
              unfold rdW MachineState.getMem; rw [hmq2, hmq1, hmg1]; exact (hg0_fr 4 w14dec w14dec).trans hfrM
            rw [h1, h2, bv64_add]
          have hss := CellSwapSafety64.swap_safe vals34 stH2_s rFin (by dsimp [rFin]; omega) hn hview34 hbdryH2 (lt_of_not_ge hlov99)
          obtain ⟨q6, stSw, cySw, cSw, hpq6, hx28_q6, hx29_q6, hx30_q6, hrealSw, hslotsSw, hextSw, hstSw, hcySw⟩ :=
            w6_call_swap_at hw.hs1 hkp hp n (pos + m) vals34 q5 (pcAt (base + 172)) hpq5
              (by rw [hx1_q5, hret172]) (dp_pc_even (base + 172) (by omega)) hx10_q5
              ((hrq5 .x28 w14dec).trans ((hrq4 .x28 w14dec).trans ((hrq3 .x28 w14dec).trans ((hrq2 .x28 w14dec).trans ((hrq1 .x28 w14dec w14dec w14dec).trans ((hrg1 .x28).trans hx28_g0))))))
              ((hrq5 .x29 w14dec).trans ((hrq4 .x29 w14dec).trans ((hrq3 .x29 w14dec).trans ((hrq2 .x29 w14dec).trans ((hrq1 .x29 w14dec w14dec w14dec).trans ((hrg1 .x29).trans hx29_g0))))))
              hn (by omega) (by omega) (by unfold MachineState.getMem; rw [hmq5_g0]; exact (hfp_C_g0.1 2 (by simp)).trans hsl2C)
              (realizes_of_memory hreal34 hmq5_g0) hss
          let valsSw' := CellSwap64.state vals34 n (pos + m)
          let stSw' := stH2_s.swapStep (pos + m)
          have hsw_view : Controller64.NativeView (project valsSw') stSw' := CellSwap64.native vals34 stH2_s rFin (by dsimp [rFin]; omega) hn hview34
          have hsw_bdry : TargetBounds.Boundary stSw' := hbdryH2.swap rFin (by dsimp [rFin]; omega) (lt_of_not_ge hlov99)
          have hsw_const : CellLovasz64.Constants valsSw' := CellPersistent64.swap_constants vals34 n (pos + m) hconst34
          have hsw_red : PrefixSizeReduced stSw'.b (pos + m) :=
            swapStep_prefixSizeReduced_cb vals34 stH2_s hbdryH2 hn rFin (by dsimp [rFin]; omega) hview34 (hredH2.mono (by dsimp [rFin]; omega))
          have hfp_C_q6 : W14DPPreserved heap1 (sp - 1) sC q6 :=
            hfp_C_g0.trans ⟨fun sl hsl => (hslotsSw sl hsl).trans (by unfold MachineState.getMem; rw [hmq5_g0]),
              fun off h1 h2 h3 => (hextSw off h1 h2 (fun c hc => w14DBF_cat_ne h3 c (w14DBF_sub2b c hc))).trans (by unfold MachineState.getMem; rw [hmq5_g0])⟩
          have hq6_sp : q6.getMem (w6CtrlAddr heap1 CTRL_SP) = BitVec.ofNat 64 sp := by
            rw [w6CtrlAddr_eq]; exact (hextSw (CTRL_SP * 8) w14dec w14dec (fun c hc => w14DBF_sp_ne c (w14DBF_sub2b c hc))).trans (by unfold MachineState.getMem; rw [hmq5_g0]; exact hg0_sp)
          have hq6_fr : ∀ f < 16, f ≠ 7 → q6.getMem (w6StackAddr heap1 (sp - 1) f) = sC.getMem (w6StackAddr heap1 (sp - 1) f) := fun f hf h7 => by
            have hok := hfr_ok f hf; unfold w6StackAddr
            exact (hextSw _ hok.1 hok.2 (fun c hc => w14DBF_stk_ne _ _ c (w14DBF_sub2b c hc))).trans (by unfold MachineState.getMem; rw [hmq5_g0]; exact hg0_fr f hf h7)
          have hx30_q6s : q6.getReg .x30 = sC.getReg .x30 :=
            hx30_q6.trans ((hrq5 .x30 w14dec).trans ((hrq4 .x30 w14dec).trans ((hrq3 .x30 w14dec).trans ((hrq2 .x30 w14dec).trans ((hrq1 .x30 w14dec w14dec w14dec).trans ((hrg1 .x30).trans hx30_g0s))))))
          -- `172..182`: `w6_call_reduce_test_at(pos + m)` + `JAL x0, 91`!
          obtain ⟨r1, rFr5, hpr1, hmr1, _, hx4_r1, hrr1⟩ :=
            w14_dp_load_frame_x4_at hw hkp hp hsp1 (by omega) (idx := base + 172)
              (hfa 172 rfl)
              (hfa 173 rfl)
              (hfa 174 rfl)
              (hfa 175 rfl)
              (hfa 176 rfl)
              (hfa 177 rfl)
              hpq6 hx28_q6 hq6_sp
          obtain ⟨r2, r178, hpr2, hmr2, hx5_r2, hrr2⟩ := step_ld_buf_ex (regions := regs1) (hfst 178 rfl r1 (by simpa only [Nat.add_assoc, base] using hpr1))
            (by simpa only [Nat.add_assoc, base] using hpr1) (dp_ctrl_buf hw hkp hp _ (hfr_ok 0 w14dec).1 (hfr_ok 0 w14dec).2 false) (i := 0) w14dec
            (by rw [hx4_r1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat w14dec) w14dec
          obtain ⟨r3, r179, hpr3, hmr3, hx9_r3, hrr3⟩ := step_ld_buf_ex (regions := regs1) (hfst 179 rfl r2 (by simpa only [Nat.add_assoc, base] using hpr2))
            (by simpa only [Nat.add_assoc, base] using hpr2) (dp_ctrl_buf hw hkp hp _ (hfr_ok 4 w14dec).1 (hfr_ok 4 w14dec).2 false) (i := 0) w14dec
            (by rw [hrr2 .x4 w14dec, hx4_r1, dp_stack_addr_eq, Nat.mul_zero, Nat.add_zero]; w14db2_at 32) w14dec
          obtain ⟨r4, r180, hpr4, hmr4, hx10_r4, hrr4⟩ := step_add_ex (regions := regs1) (hfst 180 rfl r3 (by simpa only [Nat.add_assoc, base] using hpr3))
            (by simpa only [Nat.add_assoc, base] using hpr3) w14dec
          have hf181 : fetchAt (w6Image cfg1) r4.pc = some (w14JalAbs .x1 (w14EntryBase cfg1 + 3597) LBL_fn_call_reduce_test) := by
            have h := fetch_of_slice hslTop (k := 181) (by rw [w14SolveBlockTopDPCode_length]; decide) (by simpa only [Nat.add_assoc, base] using hpr4)
            rwa [dp_slot_181 (w14EntryBase cfg1) b2 tInner] at h
          have hr4_pc : r4.pc = pcAt (w14EntryBase cfg1 + 3597) := by
            rw [hpr4]; refine congrArg pcAt ?_; unfold w14OffTopDP; omega
          obtain ⟨r5, r181, hpr5, hmr5, hx1_r5, hrr5⟩ := step_jal_ex (regions := regs1) hf181 hr4_pc
            (w14JalAbs_target (w14EntryBase cfg1 + 3597) LBL_fn_call_reduce_test (by have := hw.hs1.entry_lt_2p20; omega) (by unfold LBL_fn_call_reduce_test; decide)) w14dec
          have hmr5_q6 : r5.mem = q6.mem := hmr5.trans (hmr4.trans (hmr3.trans (hmr2.trans hmr1)))
          have hret182 : pcAt (w14EntryBase cfg1 + 3597 + 1) = pcAt (base + 182) := by refine congrArg pcAt ?_; unfold base w14OffTopDP; omega
          have hx10_r5 : r5.getReg .x10 = BitVec.ofNat 64 (pos + m) := by
            rw [hrr5 .x10 w14dec, hx10_r4, hrr3 .x5 w14dec, hx5_r2, hx9_r3, Nat.mul_zero, Nat.add_zero]
            have h1 : rdW r1 (heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 0) * 8)) = BitVec.ofNat 64 pos := by
              unfold rdW MachineState.getMem; rw [hmr1]; exact (hq6_fr 0 w14dec w14dec).trans hfrP
            have h2 : rdW r2 (heap1 + W6_BASE_OFF + (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 4) * 8) + 0) = BitVec.ofNat 64 m := by
              unfold rdW MachineState.getMem; rw [hmr2, hmr1]; exact (hq6_fr 4 w14dec w14dec).trans hfrM
            rw [h1, h2, bv64_add]
          have hps2 := w6_phase_safe_realized valsSw' stSw' rFin hn hsw_view hsw_bdry hsw_red q6 heap1 hrealSw
          have hpv2 := CellReductionRow64.phase_native valsSw' stSw' rFin hn hsw_view
          have hpb2 := hsw_bdry.phase hn rFin
          have hpc3_2 := CellPersistent64.phase_constants valsSw' n (pos + m) hsw_const
          have hct2 : CellSafety64.Digits (CellReductionRow64.phase valsSw' n (pos + m) CellLovasz64.constantThree) 1 := by
            rw [hpc3_2.1]; norm_num [CellSafety64.Digits, TargetOperandBounds.Fits]
          have hcf2 : CellSafety64.Digits (CellReductionRow64.phase valsSw' n (pos + m) CellLovasz64.constantFifty) 1 := by
            rw [hpc3_2.2]; norm_num [CellSafety64.Digits, TargetOperandBounds.Fits]
          have hls2 := CellLovaszSafety64.native_safe (CellReductionRow64.phase valsSw' n (pos + m)) (stSw'.sizeReduce (pos + m))
            rFin (by dsimp [rFin]; omega) hn hpv2 hpb2 hct2 hcf2
          obtain ⟨r6, stR2, cyR2, cR2, hpr6, hx28_r6, hx29_r6, hx30_r6, hrealR2, _, hslotsR2, hextR2, hstR2, hcyR2⟩ :=
            w6_call_reduce_test_at hw.hs1 hkp hp n (pos + m) valsSw' r5 (pcAt (base + 182)) hpr5
              (by rw [hx1_r5, hret182]) (dp_pc_even (base + 182) (by omega)) hx10_r5
              ((hrr5 .x28 w14dec).trans ((hrr4 .x28 w14dec).trans ((hrr3 .x28 w14dec).trans ((hrr2 .x28 w14dec).trans ((hrr1 .x28 w14dec w14dec w14dec).trans hx28_q6)))))
              ((hrr5 .x29 w14dec).trans ((hrr4 .x29 w14dec).trans ((hrr3 .x29 w14dec).trans ((hrr2 .x29 w14dec).trans ((hrr1 .x29 w14dec w14dec w14dec).trans hx29_q6)))))
              hn (by omega) (by omega) (by unfold MachineState.getMem; rw [hmr5_q6]; exact (hfp_C_q6.1 2 (by simp)).trans hsl2C)
              (realizes_of_memory hrealSw hmr5_q6) hps2 hls2
          obtain ⟨sNext, r182, hpNext, hmNext, hrNext⟩ := step_j_ex (regions := regs1) (hfst 182 rfl r6 hpr6)
            hpr6 (dp_pcAt_jal base hb40 w14dec w14dec)
          let valsNext := CellLovasz64.state (CellReductionRow64.phase valsSw' n (pos + m)) (pos + m)
          let stNext := stSw'.sizeReduce (pos + m)
          have hfp_C_next : W14DPPreserved heap1 (sp - 1) sC sNext :=
            hfp_C_q6.trans ⟨fun sl hsl => by unfold MachineState.getMem; rw [hmNext]; exact (hslotsR2 sl hsl).trans (by unfold MachineState.getMem; rw [hmr5_q6]),
              fun off h1 h2 h3 => by
                unfold MachineState.getMem; rw [hmNext]
                exact (hextR2 off h1 h2 (fun c hc => w14DBF_cat_ne h3 c (w14DBF_sub3 c hc))).trans (by unfold MachineState.getMem; rw [hmr5_q6])⟩
          have hnext_sp : sNext.getMem (w6CtrlAddr heap1 CTRL_SP) = BitVec.ofNat 64 sp := by
            unfold MachineState.getMem; rw [hmNext, w6CtrlAddr_eq]
            exact (hextR2 (CTRL_SP * 8) w14dec w14dec (fun c hc => w14DBF_sp_ne c (w14DBF_sub3 c hc))).trans (by unfold MachineState.getMem; rw [hmr5_q6]; exact hq6_sp)
          have hnext_fr : ∀ f < 16, f ≠ 7 → sNext.getMem (w6StackAddr heap1 (sp - 1) f) = sC.getMem (w6StackAddr heap1 (sp - 1) f) := fun f hf h7 => by
            unfold MachineState.getMem; rw [hmNext]; have hok := hfr_ok f hf; unfold w6StackAddr
            exact (hextR2 _ hok.1 hok.2 (fun c hc => w14DBF_stk_ne _ _ c (w14DBF_sub3 c hc))).trans (by unfold MachineState.getMem; rw [hmr5_q6]; exact hq6_fr f hf h7)
          have hsw_lt := swapStep_D_lt_of_fail34 stH2_s hbdryH2 rFin (by dsimp [rFin]; omega) hfail34
          have hnext_Dm_lt : D stNext ⟨pos + m, by omega⟩ < D stH2_s ⟨pos + m, by omega⟩ := by
            rw [sizeReduce_D_eq_cb]; exact (by have h : 4 * D stSw' ⟨pos + m, by omega⟩ < 3 * D stH2_s ⟨pos + m, by omega⟩ := hsw_lt; have hp := (hbdryH2.determinant ⟨pos + m, by omega⟩).1; omega)
          have hnext_drop : ((D stNext ⟨pos + m, by omega⟩ : Int) : ℝ) ≤ ((3 : ℝ) / 4) ^ (swaps + 1) * ((D stPre ⟨pos + m, by omega⟩ : Int) : ℝ) := by
            rw [sizeReduce_D_eq_cb, pow_succ]
            have h1 : ((D stSw' ⟨pos + m, by omega⟩ : Int) : ℝ) ≤ ((3 : ℝ) / 4) * ((D stH2_s ⟨pos + m, by omega⟩ : Int) : ℝ) := by
              have hR : (4 : ℝ) * ((D stSw' ⟨pos + m, by omega⟩ : Int) : ℝ) < 3 * ((D stH2_s ⟨pos + m, by omega⟩ : Int) : ℝ) := by exact_mod_cast hsw_lt
              linarith only [hR]
            have h2 : ((D stH2_s ⟨pos + m, by omega⟩ : Int) : ℝ) ≤ ((D stC ⟨pos + m, by omega⟩ : Int) : ℝ) := by exact_mod_cast hD_H2_m_le_C
            nlinarith only [h1, h2, hdropC]
          have hnext_red : PrefixSizeReduced stNext.b (pos + m) :=
            (sizeReduce_prefixSizeReduced_cb stSw' hsw_bdry ⟨pos + m, by omega⟩ hsw_red).mono (Nat.le_succ _)
          have hnext_span : ∀ bound (hb1 : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan stPre.b stNext.b pos (bound - pos) := fun bound hb1 hb2' =>
            ((hspan_H2 bound hb1 hb2').trans (swapStep_blockSubspaceSpan stH2_s (pos := pos) (bound := bound) (k := pos + m) (by omega) (by omega) hb2')).trans
              (sizeReduce_blockSubspaceSpan stSw' (pos := pos) (bound := bound) (k := pos + m) (by omega) (by omega) hb2')
          have hnext_det : Hex.GramSchmidt.Int.gramDet stNext.b n le_rfl = Hex.GramSchmidt.Int.gramDet stPre.b n le_rfl := by
            have h1 : Hex.GramSchmidt.Int.gramDet stNext.b n le_rfl = Hex.GramSchmidt.Int.gramDet stSw'.b n le_rfl := by
              have ha := hpb2.valid.d_eq n (by omega); have hb := hsw_bdry.valid.d_eq n (by omega)
              have hc := sizeReduce_D_eq_cb stSw' rFin.val ⟨n, by omega⟩; unfold D at hc; show Hex.GramSchmidt.Int.gramDet (stSw'.sizeReduce rFin.val).b n le_rfl = _; omega
            have h2 : Hex.GramSchmidt.Int.gramDet stSw'.b n le_rfl = Hex.GramSchmidt.Int.gramDet stH2_s.b n le_rfl := by
              have ha := hsw_bdry.valid.d_eq n (by omega); have hb := hbdryH2.valid.d_eq n (by omega)
              have hc : D stSw' ⟨n, by omega⟩ = D stH2_s ⟨n, by omega⟩ := swapStep_D_eq_of_ne_cb stH2_s rFin (by dsimp [rFin]; omega) ⟨n, by omega⟩ (by dsimp [rFin]; omega); unfold D at hc; omega
            exact h1.trans (h2.trans hdet_H2)
          have hnext_lat : ∀ v, Hex.Matrix.memLattice stNext.b v ↔ Hex.Matrix.memLattice stPre.b v := fun v =>
            ((Hex.Internal.LLLState.sizeReduce_memLattice_iff stSw' (pos + m) v).trans (Hex.Internal.LLLState.swapStep_memLattice_iff stH2_s (pos + m) v)).trans (hlat_H2 v)
          have hnext_Dout : ∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stNext j = D stPre j := fun j hj => by
            rw [sizeReduce_D_eq_cb, swapStep_D_eq_of_ne_cb stH2_s rFin (by dsimp [rFin]; omega) j (by dsimp [rFin]; rcases hj with h | h <;> omega)]
            exact hD_H2_out j hj
          have hx30_nx : sNext.getReg .x30 = sC.getReg .x30 :=
            (hrNext .x30).trans (hx30_r6.trans ((hrr5 .x30 w14dec).trans ((hrr4 .x30 w14dec).trans ((hrr3 .x30 w14dec).trans ((hrr2 .x30 w14dec).trans ((hrr1 .x30 w14dec w14dec w14dec).trans hx30_q6s))))))
          obtain ⟨tf, stRec, cyRec, valsOut, stOut, cRec, hptf, hx28_f, hx29_f, hx30_f, hrealOut, hviewOut, hbdryOut, hconstOut,
                  hredOut, hspanOut, hdetOut, hlatOut, hDoutOut, hpostOut, hspOut, hfrOut, hfpOut, hstRec, hcyRec⟩ :=
            ih rem' (Nat.lt_succ_self _) (swaps + 1) (by omega) stNext valsNext sNext hpNext ((hrNext .x28).trans hx28_r6) ((hrNext .x29).trans hx29_r6)
              (hx30_nx.trans hx30C)
              ((hfp_C_next.1 2 (by simp)).trans hsl2C) ((hfp_C_next.2 (CTRL_N * 8) w14dec w14dec (Or.inl (by simp))).trans hNC)
              hnext_sp ((hnext_fr 0 w14dec w14dec).trans hfrP) ((hnext_fr 1 w14dec w14dec).trans hfrS)
              ((hnext_fr 4 w14dec w14dec).trans hfrM)
              (realizes_of_memory hrealR2 hmNext) (CellLovasz64.native_view (CellReductionRow64.phase valsSw' n (pos + m)) (pos + m) stNext hpv2)
              hpb2 (CellPersistent64.lovasz_constants (CellReductionRow64.phase valsSw' n (pos + m)) (pos + m) hpc3_2)
              hnext_red hnext_span hnext_det hnext_lat hnext_Dout (le_trans (le_of_lt hnext_Dm_lt) (hD_H2_m_le_C.trans hDmC))
              hnext_drop (hfp_C_next.ceValid hbeta180 hceC)
          have cThis := (((cPre161.trans (guardedRuns_to_cps (((((r161.thenDo rFr4).thenDo r168).thenDo r169).thenDo r170).thenDo r171))).trans cSw).trans
            (guardedRuns_to_cps ((((rFr5.thenDo r178).thenDo r179).thenDo r180).thenDo r181))).trans (cR2.trans (guardedRuns_to_cps r182))
          refine ⟨tf, _, _, valsOut, stOut, cThis.trans cRec, hptf, hx28_f, hx29_f,
            hx30_f.trans hx30_nx,
            hrealOut, hviewOut, hbdryOut, hconstOut, hredOut, hspanOut, hdetOut, hlatOut, hDoutOut, hpostOut, hspOut,
            fun f hf h7 => (hfrOut f hf h7).trans (hnext_fr f hf h7),
            hfp_C_next.trans hfpOut,
            by rw [show rem' + 1 + 1 = (rem' + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]; unfold iterCy w14DPLoopIterCy at hstRec ⊢; omega,
            by rw [show rem' + 1 + 1 = (rem' + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]; unfold iterCy w14DPLoopIterCy at hcyRec ⊢; omega⟩
        · -- 3/4 passes → `161 → 183` and EXIT!
          obtain ⟨tf, r161, hptf, hmtf, hrtf⟩ := step_beq_taken_ex (regions := regs1) (hfst 161 rfl g0 hpg0)
            hpg0 (by rw [hx10_g0, ite_eq_right hfail34, Compressor.Common.getReg_x0]) (dp_pcAt_br base hb40 w14dec w14dec)
          have hseam := lovasz34_to_log (r := pos + m) hbdryH2 (by omega) (by omega) (hredH2.mono (by omega)) hfail34
          refine ⟨tf, _, _, vals34, stH2_s, cPre161.trans (guardedRuns_to_cps r161), hptf,
            (hrtf .x28).trans hx28_g0, (hrtf .x29).trans hx29_g0, (hrtf .x30).trans hx30_g0s,
            realizes_of_memory hreal34 hmtf, hview34, hbdryH2, hconst34, hredH2, hspan_H2, hdet_H2, hlat_H2, hD_H2_out,
            hmk_post stH2_s hbdryH2 hredH2 (hD_H2_out ⟨pos, by omega⟩ (Or.inl le_rfl)) (hD_H2_out ⟨pos + s_len, by omega⟩ (Or.inr le_rfl))
              (hD_H2_m_le_C.trans hDmC) hlovH2_lo hceH2_lo hsvpH2 (by simpa only [rFin, LN_BDRY34_Q24, Int.cast_natCast] using hseam),
            by unfold MachineState.getMem; rw [hmtf]; exact hg0_sp,
            fun f hf h7 => by unfold MachineState.getMem; rw [hmtf]; exact hg0_fr f hf h7,
            hfp_C_g0.trans ⟨fun _ _ => by unfold MachineState.getMem; rw [hmtf], fun _ _ _ _ => by unfold MachineState.getMem; rw [hmtf]⟩,
            by have h1 : iterCy ≤ (rem + 1) * iterCy := Nat.le_mul_of_pos_left _ (by omega); unfold iterCy w14DPLoopIterCy at h1 ⊢; omega,
            by have h1 : iterCy ≤ (rem + 1) * iterCy := Nat.le_mul_of_pos_left _ (by omega); unfold iterCy w14DPLoopIterCy at h1 ⊢; omega⟩
  exact hiter K_max 0 (by omega) stPre valsPre sPre hpc hx28 hx29 hx30 hslot2 hctrlN hsp_m hfr_pos hfr_s hfr_m
    hreal hview hbdry hconst (hredPre.mono (by omega)) (fun _ hb1 hb2' => BlockSubspaceSpan.refl _ _ _ (by omega)) rfl
    (fun _ => Iff.rfl) (fun _ _ => rfl) le_rfl (by simp) hce

#print axioms w14_dual_hkz_m1_at
#print axioms w14_dp_hkz2_at
#print axioms w14_dp_loop_at

end HermiteSVP.W14.DualExecDPB
