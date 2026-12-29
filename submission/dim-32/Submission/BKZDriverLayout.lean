import Submission.BKZDriverOracle
namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP
set_option autoImplicit false
set_option maxHeartbeats 0

namespace BKZLayout
variable {regions : MemoryRegions} {k inL outL : Nat} (L : BKZLayout regions k inL outL)

/-- Any aligned subinterval of the rectangular scratch layout is writable. -/
theorem rect_buf (s : State) {ptr n : Nat} (ha : ptr%8=0)
    (hlo : L.elay.sb≤ptr) (hhi : ptr+8*n≤(L.rect s).sbEnd) : BufOk regions ptr n true := by
  let off := (ptr-L.elay.sb)/8
  have hsb := L.hrect.1
  have hptr : L.elay.sb+8*off = ptr := by dsimp [off]; omega
  have hn : off+n ≤ 32 + 21*FP_L_W+(k+1)*k*FP_L_B+k*FP_L_BTMP+2+
      3*(k+1)*FP_L_W+(k+1)*k/2*FP_L_MU := by
    rw [(L.rect s).sbEnd_eq] at hhi
    change L.elay.sb+8*(32 + 21*FP_L_W+(k+1)*k*FP_L_B+k*FP_L_BTMP+2+
      3*(k+1)*FP_L_W+(k+1)*k/2*FP_L_MU) ≥ ptr+8*n at hhi
    omega
  rw [← hptr]
  exact L.hrect.sub hn

theorem rect_small (s : State) : (L.rect s).sbEnd < 2^63 :=
  (L.rectEnd_lt_ctrl s).trans_lt (by have := L.hsmall; dsimp [ctrl]; omega)

theorem rect_offsets (s : State) :
    (L.rect s).bBase=L.elay.bBase ∧ (L.rect s).bStride=L.elay.bStride ∧
    (L.rect s).btmpBase=L.elay.btmpBase+L.elay.bStride ∧
    (L.rect s).dBase=L.elay.dBase+L.elay.bStride+16 ∧
    (L.rect s).rBase=L.elay.rBase+L.elay.bStride+72 ∧
    (L.rect s).muRowBase=L.elay.muRowBase+L.elay.bStride+128 ∧
    (L.rect s).muBase=L.elay.muBase+L.elay.bStride+184 :=
  rect_layout_offsets L.elay.toFPLayout (L.rect s) rfl

theorem rect_btmp_small (s : State) : (L.rect s).btmpBase < 2^63 := by
  have hh := L.rect_small s
  simp only [RectLayout.sbEnd,RectLayout.muBase,RectLayout.muRowBase,RectLayout.rBase,RectLayout.dBase] at hh
  omega

theorem rect_btmp_sep (s : State) : (L.rect s).btmpBase+8*k≤L.ctrl := by
  have h := L.rectEnd_lt_ctrl s
  simp only [RectLayout.sbEnd,RectLayout.muBase,RectLayout.muRowBase,RectLayout.rBase,RectLayout.dBase,FP_L_BTMP] at h
  omega

theorem enum_coef_sep (s : State) : (L.rect s).btmpBase+8*k≤L.elay.bestXBase := by
  have h := (L.rect_offsets s).2.2.1
  rw [h]
  simp [EnumLayout.bestXBase,EnumLayout.xBase,EnumLayout.eb,FPLayout.sbEnd,FPLayout.muBase,
    FPLayout.muRowBase,FPLayout.rBase,FPLayout.dBase,FPLayout.bStride,FP_L_W,FP_L_B,FP_L_BTMP]
  omega

theorem rect_dBuf (s : State) {l : Nat} (hl : l≤k) :
    BufOk regions (L.rect s).dBase (7*l) true := by
  apply L.rect_buf s
  · have := L.hrect.1
    simp [RectLayout.dBase,RectLayout.btmpBase,RectLayout.bBase,RectLayout.tb,RectLayout.bStride,rect]
    have hk := L.hk
    interval_cases k <;> norm_num [FP_L_W,FP_L_B,FP_L_BTMP] at * <;> omega
  · simp [RectLayout.dBase,RectLayout.btmpBase,RectLayout.bBase,RectLayout.tb,rect]; omega
  · simp [RectLayout.sbEnd,RectLayout.muBase,RectLayout.muRowBase,RectLayout.rBase,FP_L_W]; omega

theorem rect_muBuf (s : State) {l : Nat} (hl : l≤k) :
    BufOk regions (L.rect s).muBase (5*((l-1)*l/2)) true := by
  apply L.rect_buf s
  · have := L.hrect.1
    simp [RectLayout.muBase,RectLayout.muRowBase,RectLayout.rBase,RectLayout.dBase,
      RectLayout.btmpBase,RectLayout.bBase,RectLayout.tb,RectLayout.bStride,rect]; have hk := L.hk; interval_cases k <;> norm_num [FP_L_W,FP_L_B,FP_L_BTMP] at * <;> omega
  · simp [RectLayout.muBase,RectLayout.muRowBase,RectLayout.rBase,RectLayout.dBase,
      RectLayout.btmpBase,RectLayout.bBase,RectLayout.tb,rect]; omega
  · have h : (l-1)*l/2 ≤ (k+1)*k/2 := Nat.div_le_div_right (Nat.mul_le_mul (by omega) hl)
    simp [RectLayout.sbEnd,FP_L_MU]; omega

theorem ordinary_dBuf {l : Nat} (hl : l≤k) :
    BufOk regions L.elay.dBase (7*l) true := by
  have h := L.elay.toFPLayout.hsb_ok.sub
    (off:=32+21*FP_L_W+k*k*FP_L_B+k*FP_L_BTMP) (n:=7*l)
    (by norm_num [FP_L_W]; omega)
  convert h using 1
  simp [FPLayout.dBase,FPLayout.btmpBase,FPLayout.bBase,FPLayout.tb,FPLayout.bStride]
  ring

theorem ordinary_muBuf {l : Nat} (hl : l≤k) :
    BufOk regions L.elay.muBase (5*((l-1)*l/2)) true := by
  have htri : (l-1)*l/2 ≤ k*(k-1)/2 := Nat.div_le_div_right (by
    rw [Nat.mul_comm (l-1) l]
    exact Nat.mul_le_mul hl (by omega))
  have h := L.elay.toFPLayout.hsb_ok.sub
    (off:=32+21*FP_L_W+k*k*FP_L_B+k*FP_L_BTMP+3*k*FP_L_W) (n:=5*((l-1)*l/2))
    (by norm_num [FP_L_MU]; omega)
  convert h using 1
  simp [FPLayout.muBase,FPLayout.muRowBase,FPLayout.rBase,FPLayout.dBase,FPLayout.btmpBase,FPLayout.bBase,
    FPLayout.tb,FPLayout.bStride]
  ring

theorem rect_tempBuf (s : State) : BufOk regions (L.rect s).btmpBase k true := by
  apply L.rect_buf s
  · have := L.hrect.1
    simp [RectLayout.btmpBase,RectLayout.bBase,RectLayout.tb,RectLayout.bStride,rect]; have hk := L.hk; interval_cases k <;> norm_num [FP_L_W,FP_L_B,FP_L_BTMP] at * <;> omega
  · simp [RectLayout.btmpBase,RectLayout.bBase,RectLayout.tb,rect]; omega
  · simp [RectLayout.sbEnd,RectLayout.muBase,RectLayout.muRowBase,RectLayout.rBase,RectLayout.dBase,FP_L_BTMP]; omega

theorem rect_rowsBuf (s : State) {a n : Nat} (h : a+n≤k+1) :
    BufOk regions ((L.rect s).bBase+a*(L.rect s).bStride) (n*k) true := by
  apply L.rect_buf s
  · have := L.hrect.1
    simp [RectLayout.bBase,RectLayout.tb,RectLayout.bStride,rect]
    rw [show a*(8*FP_L_B*k)=8*(a*FP_L_B*k) by ring]
    omega
  · simp [RectLayout.bBase,RectLayout.tb,rect]; omega
  · have hmul := Nat.mul_le_mul_right k h
    rw [Nat.add_mul] at hmul
    simp [RectLayout.sbEnd,RectLayout.muBase,RectLayout.muRowBase,RectLayout.rBase,
      RectLayout.dBase,RectLayout.btmpBase,RectLayout.bStride,FP_L_B]
    rw [show a*(8*k)=8*(a*k) by ring, show (k+1)*(8*k)=8*((k+1)*k) by ring]
    omega

end BKZLayout

/-- All dependent-restoration writes stay below the rectangular end and
leave the two ABI output metadata header words alone. -/
theorem rect_frame_outside {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) {u : Nat}
    (hu : lay.sbEnd≤u ∨ u=lay.sb+104 ∨ u=lay.sb+120) :
    ¬(RectEntryMod lay u ∨ RectLoopMod lay u) := by
  have hb : lay.bBase ≤ lay.btmpBase := by simp [RectLayout.btmpBase]
  have h0 : lay.sb+256≤lay.bBase := by simp [RectLayout.bBase,RectLayout.tb]
  have h1 : lay.btmpBase≤lay.dBase ∧ lay.dBase≤lay.rBase ∧ lay.rBase≤lay.muRowBase ∧
      lay.muRowBase≤lay.muBase ∧ lay.muBase≤lay.sbEnd := by simp [RectLayout.dBase,RectLayout.rBase,RectLayout.muRowBase,RectLayout.muBase,RectLayout.sbEnd] <;> omega
  have ht : lay.tb≤lay.slot 20 ∧ lay.slot 20≤lay.bBase := by simp [RectLayout.tb,RectLayout.slot,RectLayout.bBase]; omega
  have hd : lay.dAddr 0+8*FP_L_W≤lay.rBase := by norm_num [RectLayout.dAddr,RectLayout.rBase,FP_L_W]
  have hslots (j : Nat) (hj : j≤20) : lay.tb ≤ lay.slot j ∧ lay.slot j ≤ lay.slot 20 := by
    norm_num [RectLayout.slot,FP_L_W]; omega
  have h11 := hslots 11 (by decide)
  have h15 := hslots 15 (by decide)
  have h18 := hslots 18 (by decide)
  have htb : lay.tb = lay.sb+256 := rfl
  have hda : lay.dAddr 0 = lay.dBase := by simp [RectLayout.dAddr]
  intro hh
  rcases hh with hh|⟨i,hi,hh⟩
  · simp only [RectEntryMod,RectGramMod,RectGramLoopMod,InRange,MulsHdr,RectLayout.tb] at hh
    omega
  · have hmul := Nat.mul_le_mul_right lay.bStride (show i+1≤k+1 by omega)
    have hrow : lay.bBase+(i+1)*lay.bStride≤lay.btmpBase := by simp [RectLayout.btmpBase]; omega
    simp only [RectIterationMod,RectPreZeroMod,RectLovMod,RectLLPLoopMod,RectCholMod,RectCholLoopMod,
      RectGramMod,RectGramLoopMod,RectSRMod,RectSRBodyMod,MulsHdr,SdivHdr,InRange,RectLayout.tb] at hh
    omega

#print axioms rect_frame_outside
end HermiteSVP.Gen
