import Submission.Step0.Step1ExportMuBabai
import Submission.Step0.Step1ExportD
import Submission.Step0.Step1ExportMeta

/-!
# Unified Step 1 Cholesky → Klein + Babai Metadata Exporter (`Step1Export`)

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(myBase : Nat)`,
zero hardcoded PCs, zero `.rodata`, preserving ALL `IsCalleeSaved`:
- **`fpCholExportCode`** (`28` instrs): invokes the 4 verified exporters in sequence:
  1. `fpExportMKleinCode` (`OFF_M_KLEIN`, negated `P = 126` reverse-`j` `int128`),
  2. `fpExportMuBabaiCode` (`OFF_MU_BABAI`, positive `P = 63` row-major `int64`),
  3. `fpExportDBabaiCode` (`OFF_D_BABAI` + `OFF_D_BABAI_SHIFT`, `< 2^41`),
  4. `fpExportKleinMetaCode` (`OFF_KLEIN_PARAMS`, `PI_136` + `LN2_SQ_128_CEIL + 3` `#164/#168`).
- **`fpCholExport_spec`**: establishes `KleinNDMemValid` (`Submission/Klein/KleinNDCode.lean`),
  exact `step1_kleinParam_sound`, exact `MU_BABAI` & `D_BABAI < 2^41`, and exact `csSq_l < 2^41 < 2^42`
  ready for `babaiInitCode` and `kleinNDCode`!

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 800000

namespace Submission.Step0

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Klein

/-- Code-base bundle for the 4 Step-1 metadata exporters + `bLog2` + `Step0LeafBases`. -/
structure Step1ExportBases where
  B          : Step0LeafBases
  bLog2      : Nat
  bMKlein    : Nat
  bMuBabai   : Nat
  bDBabai    : Nat
  bKleinMeta : Nat

structure Step1ExportBases.SlicesOk (E : Step1ExportBases) (image : Image) : Prop where
  hB          : E.B.SlicesOk image
  hLog2       : SliceAt image E.bLog2 biLog2FpCode
  hMKlein     : SliceAt image E.bMKlein fpExportMKleinCode
  hMuBabai    : SliceAt image E.bMuBabai fpExportMuBabaiCode
  hDBabai     : SliceAt image E.bDBabai (fpExportDBabaiCode E.bDBabai E.bLog2)
  hKleinMeta  : SliceAt image E.bKleinMeta (fpExportKleinMetaCode E.bKleinMeta E.bLog2 E.B)
  hbLog2      : E.bLog2 < 2 ^ 17
  hbMKlein    : E.bMKlein < 2 ^ 17
  hbMuBabai   : E.bMuBabai < 2 ^ 17
  hbDBabai    : E.bDBabai + 72 < 2 ^ 17
  hbKleinMeta : E.bKleinMeta + 146 < 2 ^ 17

private theorem exp_cs_ne {r : Reg} (h : IsCalleeSaved r) :
    r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide⟩

private theorem lui_val_0C0_exp :
    ((BitVec.ofNat 20 0xC0).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_S0_STK := by decide

/-- Unified Step-1 metadata exporter wrapper (`28` instrs, relocatable).
Args: `x10 = sb`, `x11 = m` (`1 ≤ m ≤ 65`), `x1 = pcAt ret`.
Saves/restores `ra, x18..x20` at `[sb + OFF_S0_STK, sb + OFF_S0_STK + 32)`. Preserves ALL `IsCalleeSaved`. -/
def fpCholExportCode (myBase : Nat) (E : Step1ExportBases) : List Instruction :=
  [ .base (.LUI  .x5  (BitVec.ofNat 20 0xC0))                   -- 0:  0xC0000
  , .base (.ADD  .x5  .x10 .x5)                                  -- 1:  stk = sb + OFF_S0_STK
  , .base (.SD   .x5  .x1  (0  : BitVec 12))                     -- 2:  save ra
  , .base (.SD   .x5  .x18 (8  : BitVec 12))                     -- 3:  save x18
  , .base (.SD   .x5  .x19 (16 : BitVec 12))                     -- 4:  save x19
  , .base (.SD   .x5  .x20 (24 : BitVec 12))                     -- 5:  save x20
  , .base (.ADDI .x18 .x5  (0  : BitVec 12))                     -- 6:  x18 = stk
  , .base (.ADDI .x19 .x10 (0  : BitVec 12))                     -- 7:  x19 = sb
  , .base (.ADDI .x20 .x11 (0  : BitVec 12))                     -- 8:  x20 = m
  -- 1. fpExportMKlein(sb, m)
  , .base (.JAL  .x1  (relJalOff (myBase + 9) E.bMKlein))        -- 9:  call bMKlein
  -- 2. fpExportMuBabai(sb, m)
  , .base (.ADDI .x10 .x19 (0  : BitVec 12))                     -- 10: sb
  , .base (.ADDI .x11 .x20 (0  : BitVec 12))                     -- 11: m
  , .base (.JAL  .x1  (relJalOff (myBase + 12) E.bMuBabai))      -- 12: call bMuBabai
  -- 3. fpExportDBabai(sb, m)
  , .base (.ADDI .x10 .x19 (0  : BitVec 12))                     -- 13: sb
  , .base (.ADDI .x11 .x20 (0  : BitVec 12))                     -- 14: m
  , .base (.JAL  .x1  (relJalOff (myBase + 15) E.bDBabai))       -- 15: call bDBabai
  -- 4. fpExportKleinMeta(sb, m)
  , .base (.ADDI .x10 .x19 (0  : BitVec 12))                     -- 16: sb
  , .base (.ADDI .x11 .x20 (0  : BitVec 12))                     -- 17: m
  , .base (.JAL  .x1  (relJalOff (myBase + 18) E.bKleinMeta))    -- 18: call bKleinMeta
  -- Epilogue [19..23]
  , .base (.LD   .x1  .x18 (0  : BitVec 12))                     -- 19: restore ra
  , .base (.LD   .x19 .x18 (16 : BitVec 12))                     -- 20: restore x19
  , .base (.LD   .x20 .x18 (24 : BitVec 12))                     -- 21: restore x20
  , .base (.LD   .x18 .x18 (8  : BitVec 12))                     -- 22: restore x18 (last!)
  , .base (.JALR .x0  .x1  (0  : BitVec 12))                     -- 23: ret
  ]

theorem fpCholExportCode_length (myBase : Nat) (E : Step1ExportBases) :
    (fpCholExportCode myBase E).length = 24 := rfl

theorem fpCholExportCode_encodable {myBase : Nat} {E : Step1ExportBases}
    (hmy : myBase + 24 < 2 ^ 17)
    (h1 : E.bMKlein < 2 ^ 17) (h2 : E.bMuBabai < 2 ^ 17)
    (h3 : E.bDBabai < 2 ^ 17) (h4 : E.bKleinMeta < 2 ^ 17) :
    (fpCholExportCode myBase E).all isEncodable = true := by
  clear hmy h1 h2 h3 h4
  unfold fpCholExportCode
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    isEncodable, encodeInstr?, relJalOff_even]
  repeat (first | exact rfl | constructor)

/-- Complete writable region of `fpCholExportCode` (disjoint from `OFF_PB0`, `OFF_B_ORIG`, `OFF_D`,
`OFF_MU`, `OFF_P_LIMBS`, `OFF_PSI_ARR`, `OFF_T_SQ`, `OFF_QCNT256`, `OFF_M_ACTIVE`, `OFF_S_P_SHIFT`, `OFF_S_TOP_SQ`). -/
def Step1ExportMod (sb m a : Nat) : Prop :=
  InRange a (sb + OFF_S0_STK) (sb + OFF_S0_STK + 32) ∨
  InRange a (sb + OFF_DIVTMP) (sb + OFF_DIVTMP + 776) ∨
  InRange a (sb + OFF_M_KLEIN) (sb + OFF_M_KLEIN + 16 * kleinTriWords m) ∨
  InRange a (sb + OFF_MU_BABAI) (sb + OFF_MU_BABAI + 8 * (m * m)) ∨
  InRange a (sb + OFF_D_BABAI) (sb + OFF_D_BABAI + 8 * m) ∨
  InRange a (sb + OFF_D_BABAI_SHIFT) (sb + OFF_D_BABAI_SHIFT + 8) ∨
  InRange a (sb + OFF_KLEIN_PARAMS) (sb + OFF_KLEIN_PARAMS + 32 * m)

/-- **Master Step 1 Cholesky → Klein + Babai Export Specification (`fpCholExport_spec`):**
Populates ALL Region B tables (`M_Klein`, `MU_BABAI`, `D_BABAI`, `OFF_D_BABAI_SHIFT`, `kleinParams`),
proving `KleinNDMemValid` for EVERY disjoint `outZPtr` along with exact `Babai.Init` scale bounds `< 2^41`! -/
theorem fpCholExport_spec {regions : MemoryRegions} {image : Image}
    {myBase sb m ret : Nat} {E : Step1ExportBases} {s0 : State}
    (hslice : SliceAt image myBase (fpCholExportCode myBase E))
    (hE : E.SlicesOk image) (hmy : myBase + 24 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hm1 : 1 ≤ m) (hm65 : m ≤ 65)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hMU_fit : ∀ i j, j < i → i < m →
      -(2 ^ 384 : Int) + (2 ^ 258 : Int) ≤ getS s0 (muTriAddr sb i j) 7 ∧
      getS s0 (muTriAddr sb i j) 7 ≤ (2 ^ 384 : Int) - (2 ^ 321 : Int))
    (hsTop_pos : 0 < getU s0 (sb + OFF_S_TOP_SQ) 2)
    (hsTop_lt : getU s0 (sb + OFF_S_TOP_SQ) 2 < 2 ^ 124)
    (hD_pos : ∀ j < m, 0 < getU s0 (dEntryAddr sb j) 14)
    (hD_lt : ∀ j < m, getU s0 (dEntryAddr sb j) 14 < 2 ^ 895)
    (hN_bounds : ∀ j < m,
      let N := ((getU s0 (dEntryAddr sb j) 14 * PI_136) / 2 ^ 384) / getU s0 (sb + OFF_S_TOP_SQ) 2
      2 ^ 76 ≤ N ∧ N < 2 ^ 104)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 m) :
    let sTop := getU s0 (sb + OFF_S_TOP_SQ) 2
    let Dfn : Nat → Nat := fun j => getU s0 (dEntryAddr sb j) 14
    let dsh := dBabaiShift sTop Dfn m
    let M_Klein : Nat → Nat → Int := fun i j => (-(getS s0 (muTriAddr sb i j) 7) + (2 : Int) ^ 257) / (2 : Int) ^ 258
    let params : Nat → KleinCoordParam := fun j => step1KleinParam (Dfn j) sTop
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (362000 * m + 160000) (362000 * m + 160000) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (Step1ExportMod sb m) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      (∀ outZPtr, BufOk regions image outZPtr m true →
        (outZPtr + 8 * m ≤ sb + KLEIN_OFF_M ∨ sb + KLEIN_OFF_QCNT + 32 ≤ outZPtr) →
        KleinNDMemValid regions image sf sb outZPtr m M_Klein params) ∧
      (∀ j r, j < m → r < m →
        if r < j then
          (rdW sf (muBabaiAddr sb m j r)).toInt = (getS s0 (muTriAddr sb j r) 7 + (2 : Int) ^ 320) / (2 : Int) ^ 321
        else rdW sf (muBabaiAddr sb m j r) = 0#64) ∧
      rdW sf (sb + OFF_D_BABAI_SHIFT) = BitVec.ofNat 64 dsh ∧
      (∀ j < m, rdW sf (dBabaiAddr sb j) = BitVec.ofNat 64 (Dfn j / 2 ^ dsh) ∧
        Dfn j / 2 ^ dsh < 2 ^ 41) ∧
      (2 * sTop * 2 ^ 352) / 2 ^ dsh < 2 ^ 41 := by
  intro sTop Dfn dsh M_Klein params
  have hsb_lt := mem.hsb_lt
  have hstk_buf : BufOk regions image (sb + OFF_S0_STK) 4 true :=
    mem.sub_bufOk (by unfold OFF_S0_STK; omega) (by unfold OFF_S0_STK REGION_AB_BYTES; omega)
  have htri_le : kleinTriWords m ≤ 2080 := by
    unfold kleinTriWords; have : m * (m - 1) ≤ 65 * 64 := Nat.mul_le_mul hm65 (by omega); omega
  have hfl : ∀ t < 24, t < (fpCholExportCode myBase E).length := fun t ht => by rw [fpCholExportCode_length]; exact ht
  have hs_a : ∀ i < 4, BitVec.ofNat 64 (sb + OFF_S0_STK) + signExtend12 (BitVec.ofNat 12 (8 * i)) =
      BitVec.ofNat 64 (sb + OFF_S0_STK + 8 * i) := fun i hi => by
    have hse : signExtend12 (BitVec.ofNat 12 (8 * i)) = BitVec.ofNat 64 (8 * i) := by interval_cases i <;> decide
    rw [hse, bv64_add]
  -- Prologue [0..9]
  obtain ⟨p0, rp0, hpc0, hmp0, hx5_0, hrp0⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 0) (hfl 0 (by decide)) hpc) hpc (by decide)
  obtain ⟨p1, rp1, hpc1, hmp1, hx5_1, hrp1⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 1) (hfl 1 (by decide)) hpc0) hpc0 (by decide)
  have h5_p1 : p1.getReg .x5 = BitVec.ofNat 64 (sb + OFF_S0_STK) := by
    rw [hx5_1, hrp0 .x10 (by decide), hx10, hx5_0, lui_val_0C0_exp, bv64_add]
  obtain ⟨s1, r1, hpcs1, hws1, hfs1, hrs1⟩ := step_sd_buf_ex (regions := regions) (i := 0) (fetch_of_slice hslice (k := 2) (hfl 2 (by decide)) hpc1) hpc1 hstk_buf (by decide) (by rw [h5_p1]; exact hs_a 0 (by decide))
  obtain ⟨s2, r2, hpcs2, hws2, hfs2, hrs2⟩ := step_sd_buf_ex (regions := regions) (i := 1) (fetch_of_slice hslice (k := 3) (hfl 3 (by decide)) hpcs1) hpcs1 hstk_buf (by decide) (by rw [hrs1 .x5, h5_p1]; exact hs_a 1 (by decide))
  obtain ⟨s3, r3, hpcs3, hws3, hfs3, hrs3⟩ := step_sd_buf_ex (regions := regions) (i := 2) (fetch_of_slice hslice (k := 4) (hfl 4 (by decide)) hpcs2) hpcs2 hstk_buf (by decide) (by rw [hrs2 .x5, hrs1 .x5, h5_p1]; exact hs_a 2 (by decide))
  obtain ⟨s4, r4, hpcs4, hws4, hfs4, hrs4⟩ := step_sd_buf_ex (regions := regions) (i := 3) (fetch_of_slice hslice (k := 5) (hfl 5 (by decide)) hpcs3) hpcs3 hstk_buf (by decide) (by rw [hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_p1]; exact hs_a 3 (by decide))
  obtain ⟨q1, rq1, hpcq1, hmq1, hx18_1, hrq1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 6) (hfl 6 (by decide)) hpcs4) hpcs4 (by decide)
  obtain ⟨q2, rq2, hpcq2, hmq2, hx19_2, hrq2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 7) (hfl 7 (by decide)) hpcq1) hpcq1 (by decide)
  obtain ⟨q3, rq3, hpcq3, hmq3, hx20_3, hrq3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 8) (hfl 8 (by decide)) hpcq2) hpcq2 (by decide)
  obtain ⟨q4, rq4, hpcq4, hmq4, hx1_4, hrq4⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 9) (hfl 9 (by decide)) hpcq3) hpcq3
    (pcAt_jl_small (by omega) hE.hbMKlein) (by decide)
  have hr_s4 : ∀ r, s4.getReg r = p1.getReg r := fun r => (hrs4 r).trans ((hrs3 r).trans ((hrs2 r).trans (hrs1 r)))
  have hr_p1 : ∀ r, r ≠ .x5 → p1.getReg r = s0.getReg r := fun r hr => (hrp1 r hr).trans (hrp0 r hr)
  have h18_q4 : q4.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK) :=
    (hrq4 .x18 (by decide)).trans ((hrq3 .x18 (by decide)).trans ((hrq2 .x18 (by decide)).trans (hx18_1.trans ((hr_s4 .x5).trans h5_p1))))
  have h19_q4 : q4.getReg .x19 = BitVec.ofNat 64 sb :=
    (hrq4 .x19 (by decide)).trans ((hrq3 .x19 (by decide)).trans (hx19_2.trans ((hrq1 .x10 (by decide)).trans ((hr_s4 .x10).trans ((hr_p1 .x10 (by decide)).trans hx10)))))
  have h20_q4 : q4.getReg .x20 = BitVec.ofNat 64 m :=
    (hrq4 .x20 (by decide)).trans (hx20_3.trans ((hrq2 .x11 (by decide)).trans ((hrq1 .x11 (by decide)).trans ((hr_s4 .x11).trans ((hr_p1 .x11 (by decide)).trans hx11)))))
  have hmem_q4 : MemExcept s0 q4 (fun a => InRange a (sb + OFF_S0_STK) (sb + OFF_S0_STK + 32)) := by
    intro a ha hn
    have h1 : rdW q4 a = rdW s4 a := by unfold rdW MachineState.getMem; rw [hmq4, hmq3, hmq2, hmq1]
    have h2 : rdW p1 a = rdW s0 a := by unfold rdW MachineState.getMem; rw [hmp1, hmp0]
    rw [h1, hfs4 a ha (by unfold InRange at hn; omega), hfs3 a ha (by unfold InRange at hn; omega),
        hfs2 a ha (by unfold InRange at hn; omega), hfs1 a ha (by unfold InRange at hn; omega), h2]
  let savedW : Nat → BitVec 64 := fun i => match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19 | _ => s0.getReg .x20
  have hsave_q4 : ∀ i < 4, rdW q4 (sb + OFF_S0_STK + 8 * i) = savedW i := fun i hi => by
    have hlt := hstk_buf.lt_pow64
    have : rdW q4 (sb + OFF_S0_STK + 8 * i) = rdW s4 (sb + OFF_S0_STK + 8 * i) := by unfold rdW MachineState.getMem; rw [hmq4, hmq3, hmq2, hmq1]
    rw [this]; interval_cases i
    · rw [hfs4 _ (by omega) (by omega), hfs3 _ (by omega) (by omega), hfs2 _ (by omega) (by omega), hws1, hr_p1 .x1 (by decide), hra]; rfl
    · rw [hfs4 _ (by omega) (by omega), hfs3 _ (by omega) (by omega), hws2, hrs1 .x18, hr_p1 .x18 (by decide)]; rfl
    · rw [hfs4 _ (by omega) (by omega), hws3, hrs2 .x19, hrs1 .x19, hr_p1 .x19 (by decide)]; rfl
    · rw [hws4, hrs3 .x20, hrs2 .x20, hrs1 .x20, hr_p1 .x20 (by decide)]; rfl
  have hmu_q4 : ∀ i j, j < i → i < m → getS q4 (muTriAddr sb i j) 7 = getS s0 (muTriAddr sb i j) 7 := fun i j hji him =>
    getS_congr fun l hl => hmem_q4.rdW_eq
      (by have := (mem.muTri_ok (i := i) (j := j) (by omega) hji).lt_pow64; omega)
      (by unfold InRange muTriAddr OFF_MU OFF_S0_STK; have : i * (i - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega)
  -- Call 1: fpExportMKlein
  obtain ⟨c1, rc1, hp1, hmem1, hcs1, hmk_c1⟩ := fpExportMKlein_spec (ret := myBase + 10) hE.hMKlein mem hm1 hm65
    (ret_lt_pow64_of_small (by omega))
    (fun i j hji him => by
      rw [hmu_q4 i j hji him]
      have hfit := hMU_fit i j hji him
      have h258 : (0 : Int) ≤ (2 ^ 258 : Int) := pow_nonneg (by decide) 258
      have h321 : (0 : Int) ≤ (2 ^ 321 : Int) := pow_nonneg (by decide) 321
      exact ⟨le_trans (le_add_of_nonneg_right h258) hfit.1, le_trans hfit.2 (sub_le_self _ h321)⟩)
    hpcq4 (by rw [hx1_4])
    ((hrq4 .x10 (by decide)).trans ((hrq3 .x10 (by decide)).trans ((hrq2 .x10 (by decide)).trans ((hrq1 .x10 (by decide)).trans ((hr_s4 .x10).trans ((hr_p1 .x10 (by decide)).trans hx10))))))
    ((hrq4 .x11 (by decide)).trans ((hrq3 .x11 (by decide)).trans ((hrq2 .x11 (by decide)).trans ((hrq1 .x11 (by decide)).trans ((hr_s4 .x11).trans ((hr_p1 .x11 (by decide)).trans hx11))))))
  -- Call 2: fpExportMuBabai [10..12]
  obtain ⟨a1, ra1, hpca1, hma1, hx10_a1, hra1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 10) (hfl 10 (by decide)) hp1) hp1 (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx11_a2, hra2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 11) (hfl 11 (by decide)) hpca1) hpca1 (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx1_a3, hra3⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 12) (hfl 12 (by decide)) hpca2) hpca2
    (pcAt_jl_small (by omega) hE.hbMuBabai) (by decide)
  have hma3_c1 : a3.mem = c1.mem := hma3.trans (hma2.trans hma1)
  have hmu_a3 : ∀ i j, j < i → i < m → getS a3 (muTriAddr sb i j) 7 = getS s0 (muTriAddr sb i j) 7 := fun i j hji him => by
    rw [← hmu_q4 i j hji him]; exact getS_congr fun l hl => by
      have : rdW a3 (muTriAddr sb i j + 8 * l) = rdW c1 (muTriAddr sb i j + 8 * l) := by unfold rdW MachineState.getMem; rw [hma3_c1]
      rw [this]; exact hmem1.rdW_eq (by have := (mem.muTri_ok (i := i) (j := j) (by omega) hji).lt_pow64; omega)
        (by unfold InRange muTriAddr OFF_MU OFF_M_KLEIN; have : i * (i - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega)
  obtain ⟨c2, rc2, hp2, hmem2, hcs2, hmb_c2⟩ := fpExportMuBabai_spec (ret := myBase + 13) hE.hMuBabai mem hm1 hm65
    (ret_lt_pow64_of_small (by omega))
    (fun j r hrj hjm => by
      rw [hmu_a3 j r hrj hjm]
      have hfit := hMU_fit j r hrj hjm
      have h258 : (0 : Int) ≤ (2 ^ 258 : Int) := pow_nonneg (by decide) 258
      have hlt320 : (2 ^ 320 : Int) < (2 ^ 321 : Int) := pow_lt_pow_right₀ (by decide) (by decide)
      exact ⟨le_trans (le_add_of_nonneg_right h258) hfit.1, lt_of_le_of_lt hfit.2 (sub_lt_sub_left hlt320 _)⟩)
    hpca3 (by rw [hx1_a3])
    (by rw [hra3 .x10 (by decide), hra2 .x10 (by decide), hx10_a1, hcs1 .x19 (by decide), h19_q4])
    (by rw [hra3 .x11 (by decide), hx11_a2, hra1 .x20 (by decide), hcs1 .x20 (by decide), h20_q4])
  -- Call 3: fpExportDBabai [13..15]
  obtain ⟨b1, rb1, hpcb1, hmb1, hx10_b1, hrb1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 13) (hfl 13 (by decide)) hp2) hp2 (by decide)
  obtain ⟨b2, rb2, hpcb2, hmb2, hx11_b2, hrb2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 14) (hfl 14 (by decide)) hpcb1) hpcb1 (by decide)
  obtain ⟨b3, rb3, hpcb3, hmb3, hx1_b3, hrb3⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 15) (hfl 15 (by decide)) hpcb2) hpcb2
    (pcAt_jl_small (by omega) (by have := hE.hbDBabai; omega)) (by decide)
  have hmb3_c2 : b3.mem = c2.mem := hmb3.trans (hmb2.trans hmb1)
  have hmem_b3_s0 : MemExcept s0 b3 (fun a => InRange a (sb + OFF_S0_STK) (sb + OFF_S0_STK + 32) ∨
      InRange a (sb + OFF_M_KLEIN) (sb + OFF_M_KLEIN + 16 * kleinTriWords m) ∨
      InRange a (sb + OFF_MU_BABAI) (sb + OFF_MU_BABAI + 8 * (m * m))) := fun a ha hn => by
    have h1 : rdW b3 a = rdW c2 a := by unfold rdW MachineState.getMem; rw [hmb3_c2]
    have h2 : rdW a3 a = rdW c1 a := by unfold rdW MachineState.getMem; rw [hma3_c1]
    rw [h1, hmem2.rdW_eq ha (fun h => hn (Or.inr (Or.inr h))),
        h2, hmem1.rdW_eq ha (fun h => hn (Or.inr (Or.inl h))),
        hmem_q4.rdW_eq ha (fun h => hn (Or.inl h))]
  have htop_b3 : getU b3 (sb + OFF_S_TOP_SQ) 2 = sTop := getU_congr fun i hi => hmem_b3_s0.rdW_eq
    (by have := (mem.sub_bufOk (byteOff := OFF_S_TOP_SQ) (words := 2) (by unfold OFF_S_TOP_SQ; omega) (by unfold OFF_S_TOP_SQ REGION_AB_BYTES; omega)).lt_pow64; omega)
    (by unfold InRange OFF_S_TOP_SQ OFF_S0_STK OFF_M_KLEIN OFF_MU_BABAI; have : m * m ≤ 65 * 65 := Nat.mul_le_mul hm65 hm65; omega)
  have hD_b3 : ∀ j < m, getU b3 (dEntryAddr sb j) 14 = Dfn j := fun j hjm => getU_congr fun i hi => hmem_b3_s0.rdW_eq
    (by have := (mem.dEntry_ok (j := j) (by omega)).lt_pow64; omega)
    (by unfold InRange dEntryAddr OFF_D OFF_S0_STK OFF_M_KLEIN OFF_MU_BABAI; omega)
  have hcs_b3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → b3.getReg r = q4.getReg r := fun r hr h1 =>
    (hrb3 r h1).trans ((hrb2 r (exp_cs_ne hr).2.2).trans ((hrb1 r (exp_cs_ne hr).2.1).trans
      ((hcs2 r hr).trans ((hra3 r h1).trans ((hra2 r (exp_cs_ne hr).2.2).trans ((hra1 r (exp_cs_ne hr).2.1).trans (hcs1 r hr)))))))
  obtain ⟨c3, rc3, hp3, hmem3, hcs3, hsh_c3, hdb_c3, hcsSq_c3⟩ :=
    fpExportDBabai_spec (ret := myBase + 16) hE.hDBabai hE.hLog2 hE.hbDBabai hE.hbLog2 mem hm1 hm65
      (ret_lt_pow64_of_small (by omega)) (by rw [htop_b3]; exact hsTop_pos) (by rw [htop_b3]; exact hsTop_lt)
      (fun j hjm => by rw [hD_b3 j hjm]; exact hD_pos j hjm) (fun j hjm => by rw [hD_b3 j hjm]; exact hD_lt j hjm)
      hpcb3 (by rw [hx1_b3])
      (by rw [hrb3 .x10 (by decide), hrb2 .x10 (by decide), hx10_b1, hcs2 .x19 (by decide), hra3 .x19 (by decide), hra2 .x19 (by decide), hra1 .x19 (by decide), hcs1 .x19 (by decide), h19_q4])
      (by rw [hrb3 .x11 (by decide), hx11_b2, hrb1 .x20 (by decide), hcs2 .x20 (by decide), hra3 .x20 (by decide), hra2 .x20 (by decide), hra1 .x20 (by decide), hcs1 .x20 (by decide), h20_q4])
  -- Call 4: fpExportKleinMeta [16..18]
  obtain ⟨d1, rd1, hpcd1, hmd1, hx10_d1, hrd1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 16) (hfl 16 (by decide)) hp3) hp3 (by decide)
  obtain ⟨d2, rd2, hpcd2, hmd2, hx11_d2, hrd2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 17) (hfl 17 (by decide)) hpcd1) hpcd1 (by decide)
  obtain ⟨d3, rd3, hpcd3, hmd3, hx1_d3, hrd3⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 18) (hfl 18 (by decide)) hpcd2) hpcd2
    (pcAt_jl_small (by omega) (by have := hE.hbKleinMeta; omega)) (by decide)
  have hmd3_c3 : d3.mem = c3.mem := hmd3.trans (hmd2.trans hmd1)
  have htop_d3 : getU d3 (sb + OFF_S_TOP_SQ) 2 = sTop := by
    rw [← htop_b3]; exact getU_congr fun i hi => by
      have : rdW d3 (sb + OFF_S_TOP_SQ + 8 * i) = rdW c3 (sb + OFF_S_TOP_SQ + 8 * i) := by unfold rdW MachineState.getMem; rw [hmd3_c3]
      rw [this]; exact hmem3.rdW_eq
        (by have := (mem.sub_bufOk (byteOff := OFF_S_TOP_SQ) (words := 2) (by unfold OFF_S_TOP_SQ; omega) (by unfold OFF_S_TOP_SQ REGION_AB_BYTES; omega)).lt_pow64; omega)
        (by unfold ExportDMod InRange OFF_S_TOP_SQ OFF_DIVTMP OFF_D_BABAI OFF_D_BABAI_SHIFT; omega)
  have hD_d3 : ∀ j < m, getU d3 (dEntryAddr sb j) 14 = Dfn j := fun j hjm => by
    rw [← hD_b3 j hjm]; exact getU_congr fun i hi => by
      have : rdW d3 (dEntryAddr sb j + 8 * i) = rdW c3 (dEntryAddr sb j + 8 * i) := by unfold rdW MachineState.getMem; rw [hmd3_c3]
      rw [this]; exact hmem3.rdW_eq (by have := (mem.dEntry_ok (j := j) (by omega)).lt_pow64; omega)
        (by unfold ExportDMod InRange dEntryAddr OFF_D OFF_DIVTMP OFF_D_BABAI OFF_D_BABAI_SHIFT; omega)
  obtain ⟨c4, rc4, hp4, hmem4, hcs4, hkp_c4⟩ :=
    fpExportKleinMeta_spec (ret := myBase + 19) hE.hKleinMeta hE.hLog2 hE.hB hE.hbKleinMeta hE.hbLog2 mem hm1 hm65
      (ret_lt_pow64_of_small (by omega)) (by rw [htop_d3]; exact hsTop_pos)
      (fun j hjm => by rw [hD_d3 j hjm]; exact hD_lt j hjm)
      (fun j hjm => by rw [hD_d3 j hjm, htop_d3]; exact hN_bounds j hjm)
      hpcd3 (by rw [hx1_d3])
      (by rw [hrd3 .x10 (by decide), hrd2 .x10 (by decide), hx10_d1, hcs3 .x19 (by decide), hcs_b3 .x19 (by decide) (by decide), h19_q4])
      (by rw [hrd3 .x11 (by decide), hx11_d2, hrd1 .x20 (by decide), hcs3 .x20 (by decide), hcs_b3 .x20 (by decide) (by decide), h20_q4])
  -- Epilogue [19..23]
  have hcs_c4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → c4.getReg r = q4.getReg r := fun r hr h1 =>
    (hcs4 r hr).trans ((hrd3 r h1).trans ((hrd2 r (exp_cs_ne hr).2.2).trans ((hrd1 r (exp_cs_ne hr).2.1).trans
      ((hcs3 r hr).trans (hcs_b3 r hr h1)))))
  have h18_c4 : c4.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK) := (hcs_c4 .x18 (by decide) (by decide)).trans h18_q4
  obtain ⟨e1, re1, hpce1, hme1, hx1_e1, hre1⟩ := step_ld_buf_ex (regions := regions) (i := 0) (fetch_of_slice hslice (k := 19) (hfl 19 (by decide)) hp4) hp4 hstk_buf.toRead (by decide) (by rw [h18_c4]; exact hs_a 0 (by decide)) (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx19_e2, hre2⟩ := step_ld_buf_ex (regions := regions) (i := 2) (fetch_of_slice hslice (k := 20) (hfl 20 (by decide)) hpce1) hpce1 hstk_buf.toRead (by decide) (by rw [hre1 .x18 (by decide), h18_c4]; exact hs_a 2 (by decide)) (by decide)
  obtain ⟨e3, re3, hpce3, hme3, hx20_e3, hre3⟩ := step_ld_buf_ex (regions := regions) (i := 3) (fetch_of_slice hslice (k := 21) (hfl 21 (by decide)) hpce2) hpce2 hstk_buf.toRead (by decide) (by rw [hre2 .x18 (by decide), hre1 .x18 (by decide), h18_c4]; exact hs_a 3 (by decide)) (by decide)
  obtain ⟨e4, re4, hpce4, hme4, hx18_e4, hre4⟩ := step_ld_buf_ex (regions := regions) (i := 1) (fetch_of_slice hslice (k := 22) (hfl 22 (by decide)) hpce3) hpce3 hstk_buf.toRead (by decide) (by rw [hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide), h18_c4]; exact hs_a 1 (by decide)) (by decide)
  have hsave_c4 : ∀ i < 4, rdW c4 (sb + OFF_S0_STK + 8 * i) = savedW i := fun i hi => by
    have hlt := hstk_buf.lt_pow64
    rw [hmem4.rdW_eq (by omega) (by unfold ExportMetaMod InRange OFF_S0_STK OFF_DIVTMP OFF_KLEIN_PARAMS; omega)]
    have h1 : rdW d3 (sb + OFF_S0_STK + 8 * i) = rdW c3 (sb + OFF_S0_STK + 8 * i) := by unfold rdW MachineState.getMem; rw [hmd3_c3]
    rw [h1, hmem3.rdW_eq (by omega) (by unfold ExportDMod InRange OFF_S0_STK OFF_DIVTMP OFF_D_BABAI OFF_D_BABAI_SHIFT; omega)]
    have h2 : rdW b3 (sb + OFF_S0_STK + 8 * i) = rdW c2 (sb + OFF_S0_STK + 8 * i) := by unfold rdW MachineState.getMem; rw [hmb3_c2]
    rw [h2, hmem2.rdW_eq (by omega) (by unfold InRange OFF_S0_STK OFF_MU_BABAI; omega)]
    have h3 : rdW a3 (sb + OFF_S0_STK + 8 * i) = rdW c1 (sb + OFF_S0_STK + 8 * i) := by unfold rdW MachineState.getMem; rw [hma3_c1]
    rw [h3, hmem1.rdW_eq (by omega) (by unfold InRange OFF_S0_STK OFF_M_KLEIN; omega)]
    exact hsave_q4 i hi
  have hx1_e4 : e4.getReg .x1 = pcAt ret := by
    rw [hre4 .x1 (by decide), hre3 .x1 (by decide), hre2 .x1 (by decide), hx1_e1, hsave_c4 0 (by decide)]; rfl
  obtain ⟨sf, rret, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 23) (hfl 23 (by decide)) hpce4) hpce4 hx1_e4 hret
  have hmf_c4 : sf.mem = c4.mem := hmf.trans (hme4.trans (hme3.trans (hme2.trans hme1)))
  have hprol := GuardedRunsLe.of_exact (((((((((rp0.thenDo rp1).thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo rq1).thenDo rq2).thenDo rq3).thenDo rq4)
  have rtot := (((((((hprol.thenDo rc1).thenDo (GuardedRunsLe.of_exact ((ra1.thenDo ra2).thenDo ra3))).thenDo rc2).thenDo
    (GuardedRunsLe.of_exact ((rb1.thenDo rb2).thenDo rb3))).thenDo rc3).thenDo
    (GuardedRunsLe.of_exact ((rd1.thenDo rd2).thenDo rd3))).thenDo rc4).thenDo
    (GuardedRunsLe.of_exact ((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo rret))
  have hcyc : 10 + (45 * kleinTriWords m + 6 * m + 10) + 3 + (14 * m * m + 10 * m + 10) + 3 +
      (850 * m + 900) + 3 + (360000 * m + 350) + 5 ≤ 362000 * m + 160000 := by
    unfold kleinTriWords
    have h1 : m * m ≤ 65 * m := Nat.mul_le_mul_right m hm65
    have h2 : m * (m - 1) ≤ m * m := Nat.mul_le_mul_left m (by omega)
    have h14 : 14 * m * m = 14 * (m * m) := Nat.mul_assoc 14 m m
    omega
  have hmem_sf : MemExcept s0 sf (Step1ExportMod sb m) := fun a ha hn => by
    have h1 : rdW sf a = rdW c4 a := by unfold rdW MachineState.getMem; rw [hmf_c4]
    have h2 : rdW d3 a = rdW c3 a := by unfold rdW MachineState.getMem; rw [hmd3_c3]
    have hnd4 : ¬ExportMetaMod sb m a := by
      rintro (h | h)
      · exact hn (Or.inr (Or.inl h))
      · exact hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
    have hnd3 : ¬ExportDMod sb m a := by
      rintro (h | h | h)
      · exact hn (Or.inr (Or.inl (by unfold InRange at h ⊢; omega)))
      · exact hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    have hndB : ¬(InRange a (sb + OFF_S0_STK) (sb + OFF_S0_STK + 32) ∨
        InRange a (sb + OFF_M_KLEIN) (sb + OFF_M_KLEIN + 16 * kleinTriWords m) ∨
        InRange a (sb + OFF_MU_BABAI) (sb + OFF_MU_BABAI + 8 * (m * m))) := by
      rintro (h | h | h)
      · exact hn (Or.inl h)
      · exact hn (Or.inr (Or.inr (Or.inl h)))
      · exact hn (Or.inr (Or.inr (Or.inr (Or.inl h))))
    rw [h1, hmem4.rdW_eq ha hnd4, h2, hmem3.rdW_eq ha hnd3]
    exact hmem_b3_s0.rdW_eq ha hndB
  have hD_eq_dsh : dBabaiShift (getU b3 (sb + OFF_S_TOP_SQ) 2) (fun j => getU b3 (dEntryAddr sb j) 14) m = dsh := by
    have heq : ∀ n ≤ m, dBabaiMaxBit (getU b3 (sb + OFF_S_TOP_SQ) 2) (fun j => getU b3 (dEntryAddr sb j) 14) n =
        dBabaiMaxBit sTop Dfn n := by
      intro n; induction n with
      | zero => intro _; unfold dBabaiMaxBit; rw [htop_b3]
      | succ n ih => intro hn; unfold dBabaiMaxBit; rw [ih (by omega), hD_b3 n (by omega)]
    unfold dBabaiShift; rw [heq m le_rfl]; rfl
  refine ⟨sf, rtot.mono hcyc hcyc, hpcf, hmem_sf, ?_, ?_, ?_, ?_, ?_, by rw [hD_eq_dsh, htop_b3] at hcsSq_c3; exact hcsSq_c3⟩
  · intro r hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hrf .x1, hx1_e4, hra]
    · exact (hrf .x8).trans ((hre4 .x8 (by decide)).trans ((hre3 .x8 (by decide)).trans ((hre2 .x8 (by decide)).trans
        ((hre1 .x8 (by decide)).trans ((hcs_c4 .x8 (by decide) (by decide)).trans ((hrq4 .x8 (by decide)).trans
          ((hrq3 .x8 (by decide)).trans ((hrq2 .x8 (by decide)).trans ((hrq1 .x8 (by decide)).trans ((hr_s4 .x8).trans (hr_p1 .x8 (by decide))))))))))))
    · exact (hrf .x9).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans
        ((hre1 .x9 (by decide)).trans ((hcs_c4 .x9 (by decide) (by decide)).trans ((hrq4 .x9 (by decide)).trans
          ((hrq3 .x9 (by decide)).trans ((hrq2 .x9 (by decide)).trans ((hrq1 .x9 (by decide)).trans ((hr_s4 .x9).trans (hr_p1 .x9 (by decide))))))))))))
    · rw [hrf .x18, hx18_e4]; have : ∀ a, rdW e3 a = rdW c4 a := fun a => by unfold rdW MachineState.getMem; rw [hme3, hme2, hme1]
      rw [this, hsave_c4 1 (by decide)]; rfl
    · rw [hrf .x19, hre4 .x19 (by decide), hre3 .x19 (by decide), hx19_e2]; have : ∀ a, rdW e1 a = rdW c4 a := fun a => by unfold rdW MachineState.getMem; rw [hme1]
      rw [this, hsave_c4 2 (by decide)]; rfl
    · rw [hrf .x20, hre4 .x20 (by decide), hx20_e3]; have : ∀ a, rdW e2 a = rdW c4 a := fun a => by unfold rdW MachineState.getMem; rw [hme2, hme1]
      rw [this, hsave_c4 3 (by decide)]; rfl
    · exact (hrf .x21).trans ((hre4 .x21 (by decide)).trans ((hre3 .x21 (by decide)).trans ((hre2 .x21 (by decide)).trans
        ((hre1 .x21 (by decide)).trans ((hcs_c4 .x21 (by decide) (by decide)).trans ((hrq4 .x21 (by decide)).trans
          ((hrq3 .x21 (by decide)).trans ((hrq2 .x21 (by decide)).trans ((hrq1 .x21 (by decide)).trans ((hr_s4 .x21).trans (hr_p1 .x21 (by decide))))))))))))
    · exact (hrf .x22).trans ((hre4 .x22 (by decide)).trans ((hre3 .x22 (by decide)).trans ((hre2 .x22 (by decide)).trans
        ((hre1 .x22 (by decide)).trans ((hcs_c4 .x22 (by decide) (by decide)).trans ((hrq4 .x22 (by decide)).trans
          ((hrq3 .x22 (by decide)).trans ((hrq2 .x22 (by decide)).trans ((hrq1 .x22 (by decide)).trans ((hr_s4 .x22).trans (hr_p1 .x22 (by decide))))))))))))
    · exact (hrf .x23).trans ((hre4 .x23 (by decide)).trans ((hre3 .x23 (by decide)).trans ((hre2 .x23 (by decide)).trans
        ((hre1 .x23 (by decide)).trans ((hcs_c4 .x23 (by decide) (by decide)).trans ((hrq4 .x23 (by decide)).trans
          ((hrq3 .x23 (by decide)).trans ((hrq2 .x23 (by decide)).trans ((hrq1 .x23 (by decide)).trans ((hr_s4 .x23).trans (hr_p1 .x23 (by decide))))))))))))
    · exact (hrf .x24).trans ((hre4 .x24 (by decide)).trans ((hre3 .x24 (by decide)).trans ((hre2 .x24 (by decide)).trans
        ((hre1 .x24 (by decide)).trans ((hcs_c4 .x24 (by decide) (by decide)).trans ((hrq4 .x24 (by decide)).trans
          ((hrq3 .x24 (by decide)).trans ((hrq2 .x24 (by decide)).trans ((hrq1 .x24 (by decide)).trans ((hr_s4 .x24).trans (hr_p1 .x24 (by decide))))))))))))
    · exact (hrf .x25).trans ((hre4 .x25 (by decide)).trans ((hre3 .x25 (by decide)).trans ((hre2 .x25 (by decide)).trans
        ((hre1 .x25 (by decide)).trans ((hcs_c4 .x25 (by decide) (by decide)).trans ((hrq4 .x25 (by decide)).trans
          ((hrq3 .x25 (by decide)).trans ((hrq2 .x25 (by decide)).trans ((hrq1 .x25 (by decide)).trans ((hr_s4 .x25).trans (hr_p1 .x25 (by decide))))))))))))
    · exact (hrf .x26).trans ((hre4 .x26 (by decide)).trans ((hre3 .x26 (by decide)).trans ((hre2 .x26 (by decide)).trans
        ((hre1 .x26 (by decide)).trans ((hcs_c4 .x26 (by decide) (by decide)).trans ((hrq4 .x26 (by decide)).trans
          ((hrq3 .x26 (by decide)).trans ((hrq2 .x26 (by decide)).trans ((hrq1 .x26 (by decide)).trans ((hr_s4 .x26).trans (hr_p1 .x26 (by decide))))))))))))
    · exact (hrf .x27).trans ((hre4 .x27 (by decide)).trans ((hre3 .x27 (by decide)).trans ((hre2 .x27 (by decide)).trans
        ((hre1 .x27 (by decide)).trans ((hcs_c4 .x27 (by decide) (by decide)).trans ((hrq4 .x27 (by decide)).trans
          ((hrq3 .x27 (by decide)).trans ((hrq2 .x27 (by decide)).trans ((hrq1 .x27 (by decide)).trans ((hr_s4 .x27).trans (hr_p1 .x27 (by decide))))))))))))
  · intro outZPtr houtZ hdisjZ
    refine ⟨hm1, hm65,
      (mem.sub_bufOk (by unfold KLEIN_OFF_M; omega) (by unfold KLEIN_OFF_M REGION_AB_BYTES; omega)).toRead,
      (mem.sub_bufOk (by unfold KLEIN_OFF_PARAMS; omega) (by unfold KLEIN_OFF_PARAMS REGION_AB_BYTES; omega)).toRead,
      mem.sub_bufOk (by unfold KLEIN_OFF_SAVE; omega) (by unfold KLEIN_OFF_SAVE REGION_AB_BYTES; omega),
      mem.sub_bufOk (by unfold KLEIN_OFF_QCNT; omega) (by unfold KLEIN_OFF_QCNT REGION_AB_BYTES; omega),
      houtZ, hdisjZ, ?_, ?_⟩
    · intro j i hji him
      have hidx := kleinMIndex_lt_tri hji him
      have hpr : ∀ a, a = sb + KLEIN_OFF_M + 16 * kleinMIndex m j i ∨ a = sb + KLEIN_OFF_M + 16 * kleinMIndex m j i + 8 →
          rdW sf a = rdW c1 a := fun a ha => by
        have hlt : a < 2 ^ 64 := by rcases ha with rfl | rfl <;> (unfold KLEIN_OFF_M; omega)
        have h1 : rdW sf a = rdW c4 a := by unfold rdW MachineState.getMem; rw [hmf_c4]
        have h2 : rdW d3 a = rdW c3 a := by unfold rdW MachineState.getMem; rw [hmd3_c3]
        have h3 : rdW b3 a = rdW c2 a := by unfold rdW MachineState.getMem; rw [hmb3_c2]
        have h4 : rdW a3 a = rdW c1 a := by unfold rdW MachineState.getMem; rw [hma3_c1]
        rw [h1, hmem4.rdW_eq hlt (by rcases ha with rfl | rfl <;> (unfold ExportMetaMod InRange KLEIN_OFF_M OFF_DIVTMP OFF_KLEIN_PARAMS; omega)),
            h2, hmem3.rdW_eq hlt (by rcases ha with rfl | rfl <;> (unfold ExportDMod InRange KLEIN_OFF_M OFF_DIVTMP OFF_D_BABAI OFF_D_BABAI_SHIFT; omega)),
            h3, hmem2.rdW_eq hlt (by rcases ha with rfl | rfl <;> (unfold InRange KLEIN_OFF_M OFF_MU_BABAI; omega)), h4]
      rw [hpr _ (Or.inl rfl), hpr _ (Or.inr rfl), hmk_c1 j i hji him, hmu_q4 i j hji him]
      have hfit := hMU_fit i j hji him
      refine ⟨rfl, ?_, ?_⟩
      · have h257 : (0 : Int) ≤ (2 : Int) ^ 257 := pow_nonneg (by decide) 257
        have h321 : (0 : Int) ≤ (2 ^ 321 : Int) := pow_nonneg (by decide) 321
        have h0 : -(2 ^ 384 : Int) ≤ -(getS s0 (muTriAddr sb i j) 7) :=
          neg_le_neg (le_trans hfit.2 (sub_le_self _ h321))
        have h1 : -(2 ^ 384 : Int) ≤ -(getS s0 (muTriAddr sb i j) 7) + (2 : Int) ^ 257 :=
          le_trans h0 (le_add_of_nonneg_right h257)
        have h2 : (-(2 ^ 126 : Int)) * (2 : Int) ^ 258 = -(2 ^ 384 : Int) := by
          rw [neg_mul, ← pow_add]
        exact (Int.le_ediv_iff_mul_le (pow_pos (by decide) 258)).mpr (h2.symm ▸ h1)
      · have h257 : (2 : Int) ^ 257 < (2 : Int) ^ 258 := pow_lt_pow_right₀ (by decide) (by decide)
        have h258_nn : (0 : Int) ≤ (2 ^ 258 : Int) := pow_nonneg (by decide) 258
        have h384 : (2 ^ 126 : Int) * (2 : Int) ^ 258 = (2 ^ 384 : Int) := by rw [← pow_add]
        have hnx : -(getS s0 (muTriAddr sb i j) 7) ≤ (2 ^ 384 : Int) - (2 ^ 258 : Int) := by
          have h := neg_le_neg hfit.1
          rwa [neg_add, neg_neg, ← sub_eq_add_neg] at h
        have h1 : -(getS s0 (muTriAddr sb i j) 7) + (2 : Int) ^ 257 < ((2 ^ 126 : Int) + 1) * (2 : Int) ^ 258 := by
          rw [add_mul, one_mul, h384]
          exact add_lt_add_of_le_of_lt (le_trans hnx (sub_le_self _ h258_nn)) h257
        have h2 := (Int.ediv_lt_iff_lt_mul (pow_pos (by decide) 258)).mpr h1
        exact Int.lt_add_one_iff.mp h2
    · intro j hjm
      have h1 : ∀ a, rdW sf a = rdW c4 a := fun a => by unfold rdW MachineState.getMem; rw [hmf_c4]
      have hp := hkp_c4 j hjm
      dsimp only at hp
      rw [hD_d3 j hjm, htop_d3] at hp
      unfold KLEIN_OFF_PARAMS; unfold kleinParamAddr OFF_KLEIN_PARAMS at hp
      rw [h1, h1, h1, h1]; exact hp
  · intro j r hjm hrm
    have hlt := (mem.muBabai_ok hm65 hjm hrm).lt_pow64
    have h1 : rdW sf (muBabaiAddr sb m j r) = rdW c4 (muBabaiAddr sb m j r) := by unfold rdW MachineState.getMem; rw [hmf_c4]
    have h2 : rdW d3 (muBabaiAddr sb m j r) = rdW c3 (muBabaiAddr sb m j r) := by unfold rdW MachineState.getMem; rw [hmd3_c3]
    have h3 : rdW b3 (muBabaiAddr sb m j r) = rdW c2 (muBabaiAddr sb m j r) := by unfold rdW MachineState.getMem; rw [hmb3_c2]
    have hmul : j * m + r < 65 * 65 := by
      have : j * m ≤ 64 * 65 := Nat.mul_le_mul (by omega) hm65
      omega
    rw [h1, hmem4.rdW_eq (by omega) (by unfold ExportMetaMod InRange muBabaiAddr OFF_MU_BABAI OFF_DIVTMP OFF_KLEIN_PARAMS; omega),
        h2, hmem3.rdW_eq (by omega) (by unfold ExportDMod InRange muBabaiAddr OFF_MU_BABAI OFF_DIVTMP OFF_D_BABAI OFF_D_BABAI_SHIFT; omega), h3]
    have hmb := hmb_c2 j r hjm hrm
    by_cases hrj : r < j
    · rw [if_pos hrj] at hmb ⊢; rw [hmb, hmu_a3 j r hrj hjm]
    · rw [if_neg hrj] at hmb ⊢; exact hmb
  · have hlt := (mem.sub_bufOk (byteOff := OFF_D_BABAI_SHIFT) (words := 1) (by unfold OFF_D_BABAI_SHIFT; omega) (by unfold OFF_D_BABAI_SHIFT REGION_AB_BYTES; omega)).lt_pow64
    have h1 : rdW sf (sb + OFF_D_BABAI_SHIFT) = rdW c4 (sb + OFF_D_BABAI_SHIFT) := by unfold rdW MachineState.getMem; rw [hmf_c4]
    have h2 : rdW d3 (sb + OFF_D_BABAI_SHIFT) = rdW c3 (sb + OFF_D_BABAI_SHIFT) := by unfold rdW MachineState.getMem; rw [hmd3_c3]
    rw [h1, hmem4.rdW_eq (by omega) (by unfold ExportMetaMod InRange OFF_D_BABAI_SHIFT OFF_DIVTMP OFF_KLEIN_PARAMS; omega),
        h2, hsh_c3, hD_eq_dsh]
  · intro j hjm
    have hlt := (mem.dBabai_ok (j := j) (by omega)).lt_pow64
    have h1 : rdW sf (dBabaiAddr sb j) = rdW c4 (dBabaiAddr sb j) := by unfold rdW MachineState.getMem; rw [hmf_c4]
    have h2 : rdW d3 (dBabaiAddr sb j) = rdW c3 (dBabaiAddr sb j) := by unfold rdW MachineState.getMem; rw [hmd3_c3]
    rw [h1, hmem4.rdW_eq (by omega) (by unfold ExportMetaMod InRange dBabaiAddr OFF_D_BABAI OFF_DIVTMP OFF_KLEIN_PARAMS; omega), h2]
    have hdb := hdb_c3 j hjm
    dsimp only at hdb
    rw [hD_b3 j hjm, hD_eq_dsh] at hdb; exact hdb

end Submission.Step0
