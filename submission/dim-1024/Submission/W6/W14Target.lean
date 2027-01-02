import Submission.W6.W14Entry

/-!
# Wave-16 5-Level `D+P` (`45/90/114/130 -> beta <= 172`, `K = 415` CE `167..172`) `dim-1024` Target (`gamma = 1321112 / 147 = 8987.156462585034`)

Zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.Target

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate HermiteSVP.Lll
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W14.DualLayout HermiteSVP.W14.DualProgram HermiteSVP.W14.DualExecNested
open HermiteSVP.W14.EntryBase
open HermiteSVP.W14.HermiteTarget hiding W14_EPS_PRE W14_EPS_172
open HermiteSVP.W14.Entry

def cfgTarget : W6Config := w14CfgTarget

def gammaNumTarget : Nat := W14_GAMMA_NUM
def gammaDenTarget : Nat := W14_GAMMA_DEN

def cycleBoundTarget : Nat := w14TotalCycles w14SchedOpt 1024

def spaceBoundTarget : Nat :=
  fixedSpaceBits 1024 1024 (w6Image cfgTarget) gammaNumTarget gammaDenTarget +
    8 * w14TotalScratchBytes + 8

private theorem cycleBoundTarget_le : cycleBoundTarget ≤ MAX_CYCLES :=
  Nat.le_of_ble_eq_true (by decide : Nat.ble cycleBoundTarget MAX_CYCLES = true)

private theorem cycleBoundTarget_pos : 0 < cycleBoundTarget := by
  unfold cycleBoundTarget w14TotalCycles
  exact Nat.add_pos_right _ (by decide)

private theorem w14SpaceOk_target :
    W14SpaceOk 1024 cfgTarget spaceBoundTarget gammaNumTarget gammaDenTarget where
  hs1 := {
    maxDim_le := by decide
    dim_le_cfg := by decide
    cfg_valid := by
      unfold cfgTarget w14CfgTarget w14DualConfig W6Config.valid
      refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, ?_, by decide, by decide⟩
      simp only [Option.map_some, Option.getD_some, Compressor.Common.encodeProgram, List.length_map,
        w14DualTail_length]
      decide
    outLimbs_le := by decide
    space_ge := by
      unfold spaceBoundTarget
      exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (by decide : w6TotalScratchBytes ≤ w14TotalScratchBytes)) _) _
    space_lt := by
      unfold spaceBoundTarget fixedSpaceBits w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF CA_BASE_OFF CA_GUARD_BYTES COMP_ARENA_BYTES W6_EXTRA_BYTES
        gammaNumTarget gammaDenTarget W14_GAMMA_NUM W14_GAMMA_DEN
      have hsz : (w6Image cfgTarget).byteSize = 4 * (w14EntryBase cfgTarget + w14DualTailLen w14SchedOpt) := by
        unfold Riscv.Image.byteSize
        have hl := w14Image_code_length w14BaseTarget w14SchedOpt
        change (w6Image cfgTarget).code.length = _ at hl
        have hd : (w6Image cfgTarget).data = [] := (w6Image_patched cfgTarget).data_empty
        rw [hl, hd]
        simp only [List.length_nil, Nat.add_zero]
        rfl
      rw [hsz]
      unfold cfgTarget w14CfgTarget w14BaseTarget w14DualConfig w14EntryBase LBL_w6_entry w14DualTailLen w14SchedOpt
      decide
  }
  hoff0 := rfl
  space_w14 := le_rfl

theorem cert_w6_target :
    RiscvPrefixCertificate 1024 (w6Image cfgTarget) cycleBoundTarget spaceBoundTarget gammaNumTarget gammaDenTarget :=
  w14_prefix_certificate
    (hW_pos := cycleBoundTarget_pos)
    (hW_max := cycleBoundTarget_le)
    (hW_ge := le_rfl)
    (hw := w14SpaceOk_target)

#print axioms cert_w6_target

end HermiteSVP.W6.Target
