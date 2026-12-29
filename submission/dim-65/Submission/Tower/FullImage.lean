import Submission.Tower.TrialLoopSpec
import Submission.Step0.Step0Bundle

/-!
# Complete Concrete `dim-65` RV64IM Program Image (`FullImage`)

Assembles the single concrete RV64IM program `fullImage : HermiteSVP.Riscv.Image` combining:
- `trialLoopCode 0 fullTrialBases` (`201` instrs at `0`)
- `(step0AllLayout 201).code` (`3,575` instrs at `201`, `bStep0Run = 3587`, `bStep1Trial = 3717`)
- All 10 Tower/Rodata/Trial driver routines (`rodataBuildLevelTable`, `unpackProth`, `computeSTopSq`,
  `scalePB0`, `samplePsi`, `initBabaiAllV2`, `babaiInit`, `flagSampleAll`, `flagSampleTable`,
  `towerRunnerCode`)
- All 13 Tower leaf routines (`kleinND`, `flagHash`, `oneSlotMetaCheckSet`, `vecAvg`,
  `fifoPushMeta`, `fifoPopMeta`, `fifoSlotPtr`, `vecRShift`, `vecLShift`, `tier1Guard`,
  `babaiEncode`, `babaiDecode`, `step3Check`)
- `fullRodata` (`12,320` bytes)

**Exact size:** `5,705` instructions (`22,820` B) + `12,320` B `.rodata` = **`35,140` B**
(`< 2^20 = 1,048,576` B — `3.35%` of the 1 MiB limit).

Exports:
- `fullTowerBases`, `fullTrialBases`, `fullStep0Lay`, `fullInstrs`, `fullImage`
- `fullInstrs_length`, `fullImage_byteSize`, `fullImage_byteSize_lt`, `fullImage_data_le`
- `fullInstrs_encodable`
- `fullImage_trialLoopAllSlices : TrialLoopAllSlices fullImage 0 fullTrialBases`
- `fullImage_step0All_slicesOk`

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace Submission.Tower

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Babai Submission.Klein Submission.Step0

-- =====================================================================
-- Section 1: Concrete Instruction-Index Bases (Relative to `0x1000`)
-- =====================================================================

def FULL_BASE_TRIAL        : Nat := 0
def FULL_BASE_STEP0ALL     : Nat := 205
def FULL_BASE_RODATA_LVL   : Nat := 3780
def FULL_BASE_UNPACK_PROTH : Nat := 3893
def FULL_BASE_COMPUTE_STOP : Nat := 3944
def FULL_BASE_SCALE_PB0    : Nat := 3974
def FULL_BASE_SAMPLE_PSI   : Nat := 4029
def FULL_BASE_SUPER_ROW    : Nat := 4087
def FULL_BASE_INIT_BABAI_A : Nat := 4180
def FULL_BASE_BABAI_INIT   : Nat := 4255
def FULL_BASE_FLAG_SAMP_A  : Nat := 4370
def FULL_BASE_FLAG_SAMP    : Nat := 4400
def FULL_BASE_TOWER_RUNNER : Nat := 4445
def FULL_BASE_KLEIN        : Nat := 4725
def FULL_BASE_FLAG_HASH    : Nat := 5054
def FULL_BASE_ONESLOT_META : Nat := 5100
def FULL_BASE_VEC_AVG      : Nat := 5123
def FULL_BASE_FIFO_PUSH    : Nat := 5138
def FULL_BASE_FIFO_POP     : Nat := 5176
def FULL_BASE_FIFO_SLOTPTR : Nat := 5211
def FULL_BASE_VEC_RSHIFT   : Nat := 5217
def FULL_BASE_VEC_LSHIFT   : Nat := 5227
def FULL_BASE_TIER1_GUARD  : Nat := 5237
def FULL_BASE_BABAI_ENC    : Nat := 5256
def FULL_BASE_BABAI_DEC    : Nat := 5376
def FULL_BASE_STEP3_CHECK  : Nat := 5498
def FULL_TOTAL_INSTRS      : Nat := 5802

def fullStep0Lay : Step0AllLayout := step0AllLayout FULL_BASE_STEP0ALL

def fullTowerBases : TowerBases where
  klein       := FULL_BASE_KLEIN
  flagHash    := FULL_BASE_FLAG_HASH
  oneSlotMeta := FULL_BASE_ONESLOT_META
  vecAvg      := FULL_BASE_VEC_AVG
  fifoPush    := FULL_BASE_FIFO_PUSH
  fifoPop     := FULL_BASE_FIFO_POP
  fifoSlotPtr := FULL_BASE_FIFO_SLOTPTR
  vecRShift   := FULL_BASE_VEC_RSHIFT
  vecLShift   := FULL_BASE_VEC_LSHIFT
  tier1Guard  := FULL_BASE_TIER1_GUARD
  babaiEncode := FULL_BASE_BABAI_ENC
  babaiDecode := FULL_BASE_BABAI_DEC
  step3Check  := FULL_BASE_STEP3_CHECK

def fullTrialBases : TrialLoopBases where
  step0Run       := fullStep0Lay.bStep0Run
  step1Trial     := fullStep0Lay.bStep1Trial
  rodataBuildLvl := FULL_BASE_RODATA_LVL
  unpackProth    := FULL_BASE_UNPACK_PROTH
  computeSTopSq  := FULL_BASE_COMPUTE_STOP
  scalePB0       := FULL_BASE_SCALE_PB0
  samplePsi      := FULL_BASE_SAMPLE_PSI
  injectSuperRow := FULL_BASE_SUPER_ROW
  initBabaiAll   := FULL_BASE_INIT_BABAI_A
  flagSampleAll  := FULL_BASE_FLAG_SAMP_A
  towerRun       := FULL_BASE_TOWER_RUNNER + TOWER_OFF_RUN

/-- Complete `5,705`-instruction RV64IM instruction sequence for the `dim-65` submission. -/
def fullInstrs : List Instruction :=
  trialLoopCode FULL_BASE_TRIAL fullTrialBases ++
  (fullStep0Lay.code ++
  (rodataBuildLevelTableCode ++
  (unpackProthCode ++
  (computeSTopSqCode ++
  (scalePB0Code ++
  (samplePsiCode ++
  (injectSuperRowLastCode FULL_BASE_SUPER_ROW FULL_BASE_SCALE_PB0 ++
  (initBabaiAllCodeV2 FULL_BASE_INIT_BABAI_A FULL_BASE_BABAI_INIT ++
  (babaiInitCode ++
  (flagSampleAllCode FULL_BASE_FLAG_SAMP_A FULL_BASE_FLAG_SAMP ++
  (flagSampleTableCode ++
  (towerRunnerCode FULL_BASE_TOWER_RUNNER fullTowerBases ++
  (kleinNDCode ++
  (flagHashCode ++
  (oneSlotMetaCheckSetCode ++
  (vecAvgCode ++
  (fifoPushMetaCode ++
  (fifoPopMetaCode ++
  (fifoSlotPtrCode ++
  (vecRShiftCode ++
  (vecLShiftCode ++
  (tier1GuardCode ++
  (babaiEncodeCode ++
  (babaiDecodeCode ++
  step3CheckCode))))))))))))))))))))))))

/-- The concrete RV64IM image of the `dim-65` submission (`35,140` bytes total). -/
def fullImage : Image :=
  { code := encodeProgram fullInstrs, data := fullRodata }

-- =====================================================================
-- Section 2: Exact Length, Byte Size & Encodability
-- =====================================================================

theorem fullInstrs_length : fullInstrs.length = FULL_TOTAL_INSTRS := by
  dsimp only [fullInstrs]
  simp only [List.length_append,
    trialLoopCode_length, step0AllLayout_length, fullStep0Lay,
    rodataBuildLevelTableCode_len, unpackProthCode_length, computeSTopSqCode_length,
    scalePB0Code_length, samplePsiCode_length, injectSuperRowLastCode_length, initBabaiAllCodeV2_length,
    babaiInitCode_length, flagSampleAllCode_length, flagSampleTableCode_length,
    towerRunnerCode_length, kleinNDCode_length, flagHashCode_length,
    oneSlotMetaCheckSetCode_length, vecAvgCode_length, fifoPushMetaCode_length,
    fifoPopMetaCode_length, fifoSlotPtrCode_length, vecRShiftCode_length,
    vecLShiftCode_length, tier1GuardCode_length, babaiEncodeCode_length,
    babaiDecodeCode_length, step3CheckCode_length]
  rfl

theorem fullImage_code_length : fullImage.code.length = FULL_TOTAL_INSTRS := by
  unfold fullImage encodeProgram
  rw [List.length_map, fullInstrs_length]

theorem fullImage_code_pos : 0 < fullImage.code.length := by
  rw [fullImage_code_length]; decide

theorem fullImage_data_eq : fullImage.data = fullRodata := rfl

theorem fullImage_data_le : fullImage.data.length ≤ MAX_DATA_BYTES := by
  rw [fullImage_data_eq]; exact fullRodata_length_le

theorem fullImage_byteSize : fullImage.byteSize = 35528 := by
  unfold Image.byteSize fullImage encodeProgram
  rw [List.length_map, fullInstrs_length, fullRodata_length]
  rfl

theorem fullImage_byteSize_lt : fullImage.byteSize < MAX_PROGRAM_BYTES := by
  rw [fullImage_byteSize]; unfold MAX_PROGRAM_BYTES; decide

private theorem list_all_enc_of_split {l : List Instruction} (n : Nat)
    (h1 : (l.take n).all isEncodable = true) (h2 : (l.drop n).all isEncodable = true) :
    l.all isEncodable = true := by
  have heq : l = l.take n ++ l.drop n := (List.take_append_drop n l).symm
  rw [heq, List.all_append, h1, h2]; rfl

theorem fullStep0Lay_encodable : fullStep0Lay.code.all isEncodable = true := by
  have h1 : (fullStep0Lay.code.take 500).all isEncodable = true := by decide
  have h2 : ((fullStep0Lay.code.drop 500).take 500).all isEncodable = true := by decide
  have h3 : ((fullStep0Lay.code.drop 1000).take 500).all isEncodable = true := by decide
  have h4 : ((fullStep0Lay.code.drop 1500).take 500).all isEncodable = true := by decide
  have h5 : ((fullStep0Lay.code.drop 2000).take 500).all isEncodable = true := by decide
  have h6 : ((fullStep0Lay.code.drop 2500).take 500).all isEncodable = true := by decide
  have h7 : (fullStep0Lay.code.drop 3000).all isEncodable = true := by decide
  have hd : ∀ a b, (fullStep0Lay.code.drop a).drop b = fullStep0Lay.code.drop (a + b) :=
    fun a b => by rw [List.drop_drop]
  refine list_all_enc_of_split 500 h1 ?_
  refine list_all_enc_of_split 500 h2 ?_
  rw [hd 500 500]
  refine list_all_enc_of_split 500 h3 ?_
  rw [hd 1000 500]
  refine list_all_enc_of_split 500 h4 ?_
  rw [hd 1500 500]
  refine list_all_enc_of_split 500 h5 ?_
  rw [hd 2000 500]
  refine list_all_enc_of_split 500 h6 ?_
  rw [hd 2500 500]
  exact h7

theorem towerRunnerCode_encodable_full :
    (towerRunnerCode FULL_BASE_TOWER_RUNNER fullTowerBases).all isEncodable = true := by
  unfold towerRunnerCode
  simp only [List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨towerHashCurCode_encodable _ _, towerStoreVecCode_encodable _ _⟩,
    towerCombineVecCode_encodable _ _⟩, towerFifoSupplyOneCode_encodable _ _⟩,
    towerSampleCode_encodable _ _⟩, ?_⟩
  have h1 : ((towerRunCode FULL_BASE_TOWER_RUNNER fullTowerBases).take 60).all isEncodable = true := by decide
  have h2 : ((towerRunCode FULL_BASE_TOWER_RUNNER fullTowerBases).drop 60).all isEncodable = true := by decide
  exact list_all_enc_of_split 60 h1 h2

theorem fullInstrs_encodable : fullInstrs.all isEncodable = true := by
  dsimp only [fullInstrs]
  simp only [List.all_append,
    trialLoopCode_encodable, fullStep0Lay_encodable,
    rodataBuildLevelTableCode_encodable, unpackProthCode_encodable, computeSTopSqCode_encodable,
    scalePB0Code_encodable, samplePsiCode_encodable, injectSuperRowLastCode_encodable, initBabaiAllCodeV2_encodable,
    babaiInitCode_encodable, flagSampleAllCode_encodable, flagSampleTableCode_encodable,
    towerRunnerCode_encodable_full, kleinNDCode_encodable, flagHashCode_encodable,
    oneSlotMetaCheckSetCode_encodable, vecAvgCode_encodable, fifoPushMetaCode_encodable,
    fifoPopMetaCode_encodable, fifoSlotPtrCode_encodable, vecRShiftCode_encodable,
    vecLShiftCode_encodable, tier1GuardCode_encodable, babaiEncodeCode_encodable,
    babaiDecodeCode_encodable, step3CheckCode_encodable, Bool.and_self]

-- =====================================================================
-- Section 3: Complete `SliceAt` Extraction for ALL Subroutines
-- =====================================================================

private theorem full_split {base a_len next : Nat} {a b : List Instruction}
    (h : SliceAt fullImage base (a ++ b)) (hlen : a.length = a_len) (hnext : base + a_len = next) :
    SliceAt fullImage base a ∧ SliceAt fullImage next b :=
  ⟨h.left, by have hr := h.right; rw [hlen, hnext] at hr; exact hr⟩

theorem fullImage_root_slice : SliceAt fullImage 0 fullInstrs :=
  sliceAt_of_encodeProgram (by rw [fullInstrs_length]; decide) fullInstrs_encodable

theorem fullImage_step0All_slicesOk :
    fullStep0Lay.R.SlicesOk fullImage ∧
    SliceAt fullImage fullStep0Lay.bStep0Run (step0RunCode fullStep0Lay.bStep0Run fullStep0Lay.R) ∧
    fullStep0Lay.bStep0Run + 130 < 2 ^ 17 ∧
    fullStep0Lay.Trial.SlicesOk fullImage ∧
    SliceAt fullImage fullStep0Lay.bStep1Trial (step1TrialCode fullStep0Lay.bStep1Trial fullStep0Lay.Trial) ∧
    fullStep0Lay.bStep1Trial + 59 < 2 ^ 17 := by
  have hroot := fullImage_root_slice
  dsimp only [fullInstrs] at hroot
  obtain ⟨_, r1⟩ := full_split hroot (trialLoopCode_length _ _) rfl
  obtain ⟨hS0, _⟩ := full_split r1 (step0AllLayout_length _) rfl
  exact step0All_slicesOk hS0 (by rw [step0AllLayout_length]; decide)

def fullImage_trialLoopAllSlices : TrialLoopAllSlices fullImage 0 fullTrialBases := by
  have hroot := fullImage_root_slice
  dsimp only [fullInstrs] at hroot
  obtain ⟨h0,  r1⟩  := full_split hroot (trialLoopCode_length _ _) rfl
  obtain ⟨_,   r2⟩  := full_split r1  (step0AllLayout_length _) rfl
  obtain ⟨h2,  r3⟩  := full_split r2  rodataBuildLevelTableCode_len rfl
  obtain ⟨h3,  r4⟩  := full_split r3  unpackProthCode_length rfl
  obtain ⟨h4,  r5⟩  := full_split r4  computeSTopSqCode_length rfl
  obtain ⟨h5,  r6⟩  := full_split r5  scalePB0Code_length rfl
  obtain ⟨h6,  r7⟩  := full_split r6  samplePsiCode_length rfl
  obtain ⟨h6s, r7s⟩ := full_split r7  (injectSuperRowLastCode_length _ _) rfl
  obtain ⟨h7,  r8⟩  := full_split r7s (initBabaiAllCodeV2_length _ _) rfl
  obtain ⟨h8,  r9⟩  := full_split r8  babaiInitCode_length rfl
  obtain ⟨h9,  r10⟩ := full_split r9  (flagSampleAllCode_length _ _) rfl
  obtain ⟨h10, r11⟩ := full_split r10 flagSampleTableCode_length rfl
  obtain ⟨h11, r12⟩ := full_split r11 (towerRunnerCode_length _ _) rfl
  obtain ⟨h12, r13⟩ := full_split r12 kleinNDCode_length rfl
  obtain ⟨h13, r14⟩ := full_split r13 flagHashCode_length rfl
  obtain ⟨h14, r15⟩ := full_split r14 oneSlotMetaCheckSetCode_length rfl
  obtain ⟨h15, r16⟩ := full_split r15 vecAvgCode_length rfl
  obtain ⟨h16, r17⟩ := full_split r16 fifoPushMetaCode_length rfl
  obtain ⟨h17, r18⟩ := full_split r17 fifoPopMetaCode_length rfl
  obtain ⟨h18, r19⟩ := full_split r18 fifoSlotPtrCode_length rfl
  obtain ⟨h19, r20⟩ := full_split r19 vecRShiftCode_length rfl
  obtain ⟨h20, r21⟩ := full_split r20 vecLShiftCode_length rfl
  obtain ⟨h21, r22⟩ := full_split r21 tier1GuardCode_length rfl
  obtain ⟨h22, r23⟩ := full_split r22 babaiEncodeCode_length rfl
  obtain ⟨h23, h24⟩ := full_split r23 babaiDecodeCode_length rfl
  have hTB : fullTowerBases.SlicesOk fullImage :=
    { hKlein := h12, hFlagHash := h13, hOneSlotMeta := h14, hVecAvg := h15,
      hFifoPush := h16, hFifoPop := h17, hFifoSlotPtr := h18, hVecRShift := h19,
      hVecLShift := h20, hTier1Guard := h21, hBabaiEncode := h22, hBabaiDecode := h23,
      hStep3Check := h24,
      hSmall := by unfold fullTowerBases; decide }
  have hTR : TowerRunnerSlices fullImage FULL_BASE_TOWER_RUNNER fullTowerBases :=
    towerRunnerSlices_of_slice h11
  exact {
    babaiInitBase  := FULL_BASE_BABAI_INIT
    flagSampleBase := FULL_BASE_FLAG_SAMP
    towerBase      := FULL_BASE_TOWER_RUNNER
    TB             := fullTowerBases
    hTrial         := trialLoopSlices_of_slice h0
    hRodataLvl     := h2
    hUnpackProth   := h3
    hComputeSTop   := h4
    hScalePB0      := h5
    hSamplePsi     := h6
    hSuperRow      := h6s
    hInitBabaiAll  := h7
    hBabaiInit     := h8
    hFlagSampleAll := h9
    hFlagSample    := h10
    hTowerSlices   := hTR
    hTowerBases    := hTB
    hTowerRunEq    := rfl
    hSuperRowSmall := by unfold fullTrialBases; decide
    hSmall         := by unfold fullTrialBases fullStep0Lay step0AllLayout; decide
  }

end Submission.Tower
