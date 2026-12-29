import Submission.W6.W14Entry

/-!
# Wave-14 M2-DFIN169 + M3 Zero-`heap2` 10-Stage (`b_2 = 125`, `m ≤ 47`, `tInner = 25`, `T1 c = 70`, `52×20 → 96×25 → 125×200 → 169×45` + 5-Sweep Shrinking Causal Cone `[(848,169),(679,169),(510,169),(341,169),(172,169)]` + `d_fin = 169`) `dim-1024` Target (`gamma = 95089910 / 10000 = 9,508.9910`, `S = 2378474527464` bits ≈ `276.89 GiB`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.TargetDim1024

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate HermiteSVP.Lll
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W14.DualLayout HermiteSVP.W14.DualProgram HermiteSVP.W14.DualExecNested
open HermiteSVP.W14.HermiteDim1024 HermiteSVP.W14.Entry

def cfg1024 : W6Config := w14Cfg1024

def gammaNum1024 : Nat := W14_GAMMA_NUM
def gammaDen1024 : Nat := W14_GAMMA_DEN

def cycleBound1024 : Nat := w14TotalCycles w14SchedOpt 1024

def spaceBound1024 : Nat :=
  fixedSpaceBits 1024 1024 (w6Image cfg1024) gammaNum1024 gammaDen1024 +
    8 * w14TotalScratchBytes + 8

private theorem cycleBound1024_le : cycleBound1024 ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBound1024 MAX_CYCLES = true)

private theorem cycleBound1024_pos : 0 < cycleBound1024 := by
  unfold cycleBound1024 w14TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem w14SpaceOk_dim1024 :
    W14SpaceOk 1024 cfg1024 spaceBound1024 gammaNum1024 gammaDen1024 where
  hs1 := {
    maxDim_le := by decide
    dim_le_cfg := by decide
    cfg_valid := by
      unfold cfg1024 w14Cfg1024 w14DualConfig W6Config.valid
      refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, ?_, by decide, by decide⟩
      simp only [Option.map_some, Option.getD_some, Compressor.Common.encodeProgram, List.length_map,
        w14DualTail_length]
      decide
    outLimbs_le := by decide
    space_ge := by
      unfold spaceBound1024
      exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (by decide : w6TotalScratchBytes ≤ w14TotalScratchBytes)) _) _
    space_lt := by
      unfold spaceBound1024 fixedSpaceBits w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF CA_BASE_OFF CA_GUARD_BYTES COMP_ARENA_BYTES W6_EXTRA_BYTES
        gammaNum1024 gammaDen1024 W14_GAMMA_NUM W14_GAMMA_DEN
      have hsz : (w6Image cfg1024).byteSize = 4 * (w14EntryBase cfg1024 + w14DualTailLen w14SchedOpt) := by
        unfold Riscv.Image.byteSize
        have hl := w14Image_code_length w14Base1024 w14SchedOpt
        change (w6Image cfg1024).code.length = _ at hl
        have hd : (w6Image cfg1024).data = [] := (w6Image_patched cfg1024).data_empty
        rw [hl, hd]
        simp only [List.length_nil, Nat.add_zero]
        rfl
      rw [hsz]
      unfold cfg1024 w14Cfg1024 w14Base1024 w14DualConfig w14EntryBase LBL_w6_entry w14DualTailLen w14SchedOpt
      decide
  }
  hoff0 := rfl
  space_w14 := le_rfl

theorem cert_w6_dim1024 :
    RiscvPrefixCertificate 1024 (w6Image cfg1024) cycleBound1024 spaceBound1024 gammaNum1024 gammaDen1024 :=
  w14_prefix_certificate
    (hW_pos := cycleBound1024_pos)
    (hW_max := cycleBound1024_le)
    (hW_ge := le_rfl)
    (hw := w14SpaceOk_dim1024)

#print axioms cert_w6_dim1024

end HermiteSVP.W6.TargetDim1024
