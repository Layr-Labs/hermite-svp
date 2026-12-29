import Submission.Step0.Step0CertTSq
import Submission.Step0.S8Svp28Mid

/-!
# Step 0 I/O, Prefix-Drop & `det_sq_fp32` Primitives (`Step0RunSub`)

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(myBase : Nat)`,
zero hardcoded PCs, preserving ALL `IsCalleeSaved`:
1. **`fpLoadInputCode`** (`23` instrs, leaf): loads `k × k` `int64` input basis from `inPtr + 8`
   (word `1 + c * k + r` per `Challenge.dimensionInputWord`), transposing into row-major `4`-limb
   signed matrix `B[r, c] = basis c r` at `sb + OFF_PB0` (`rowToCol B = basis`).
2. **`fpWriteOutVecCode`** (`12` instrs, leaf): writes limb `0` of `b_0` (`sb + OFF_PB0 + 32*c`)
   to `outPtr + 8 * c` (`0 ≤ c < k`, matching `Challenge.riscvDimensionOutput`).
3. **`fpCopyBOrigCode`** (`15` instrs, leaf): copies `4 * m * k` words from `sb + OFF_PB0`
   to `sb + OFF_B_ORIG` (`0x030000`).
4. **`fpPrefixDropCheckCode`** (`44` instrs, save frame `[512..576)`): computes `S_pref` & `S_full`
   via `biLog2FpCode` and returns `x10 = 1#64` iff `m * S_pref + 4 * m * (j + 1) ≤ (j + 1) * S_full`
   (matching `FPArith65.prefix_drop_log2Fp_sound`!).
5. **`fpDetSqFp32Code`** (`53` instrs, save frame `[512..568)`): computes `det_sq_fp32` (`uint128` =
   `⌊|det(L')|^{2/m} · 2^{32}⌋`) via `biLog2FpCode` + `biExp2Frac32Code` + 128-bit shift, stores
   `(lo, hi)` at `sb + 0..16` (`OFF_FP_HDR`, locked `#160`), and returns `(x10 = lo, x11 = hi)`.

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 1200000

namespace Submission.Step0

open scoped BigOperators
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common

private theorem s0s_lui_001 : ((BitVec.ofNat 20 0x001).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_PB0 := by decide
private theorem s0s_lui_030 : ((BitVec.ofNat 20 0x030).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_B_ORIG := by decide
private theorem s0s_lui_053 : ((BitVec.ofNat 20 0x053).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_D := by decide
private theorem s0s_lui_0B0 : ((BitVec.ofNat 20 0x0B0).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_DIVTMP := by decide

private theorem s0s_cs_ne_tmp {r : Reg} (h : IsCalleeSaved r) :
    r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧
    r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

-- =====================================================================
-- Section 1: `fpLoadInputCode` (23 instrs, leaf)
-- =====================================================================

/-- Relocatable input basis loader + transposer (`23` instrs, leaf):
reads `k × k` `int64` words at `inPtr + 8 + 8 * (c * k + r)` and stores sign-extended `4`-limb
integers at `bEntryAddr sb k r c = sb + OFF_PB0 + 32 * (r * k + c)`.
Args: `x10 = inPtr`, `x11 = k`, `x12 = sb`, `x1 = pcAt ret`. Preserves ALL `IsCalleeSaved`. -/
def fpLoadInputCode : List Instruction :=
  [ .base (.LUI  .x7  (BitVec.ofNat 20 0x001))                     -- 0:  OFF_PB0
  , .base (.ADD  .x7  .x12 .x7)                                    -- 1:  dst = sb + OFF_PB0
  , .base (.SLLI .x29 .x11 (3 : BitVec 6))                         -- 2:  stride = 8 * k
  , .base (.ADDI .x13 .x10 (8 : BitVec 12))                        -- 3:  colPtr = inPtr + 8
  , .base (.ADDI .x5  .x0  (0 : BitVec 12))                        -- 4:  r = 0
  , .base (.BGEU .x5  .x11 (relBranchOff 5 22))                    -- 5:  if r >= k goto 22
  , .base (.ADDI .x28 .x13 (0 : BitVec 12))                        -- 6:  src = inPtr + 8 + 8 * r
  , .base (.ADDI .x6  .x0  (0 : BitVec 12))                        -- 7:  c = 0
  , .base (.BGEU .x6  .x11 (relBranchOff 8 19))                    -- 8:  if c >= k goto 19
  , .base (.LD   .x30 .x28 (0 : BitVec 12))                        -- 9:  val
  , .base (.SRAI .x31 .x30 (63 : BitVec 6))                        -- 10: sign mask
  , .base (.SD   .x7  .x30 (0 : BitVec 12))                        -- 11: limb 0
  , .base (.SD   .x7  .x31 (8 : BitVec 12))                        -- 12: limb 1
  , .base (.SD   .x7  .x31 (16 : BitVec 12))                       -- 13: limb 2
  , .base (.SD   .x7  .x31 (24 : BitVec 12))                       -- 14: limb 3
  , .base (.ADD  .x28 .x28 .x29)                                   -- 15: src += 8 * k
  , .base (.ADDI .x7  .x7  (32 : BitVec 12))                       -- 16: dst += 32
  , .base (.ADDI .x6  .x6  (1 : BitVec 12))                        -- 17: c += 1
  , .base (.JAL  .x0  (relJalOff 18 8))                            -- 18: goto 8
  , .base (.ADDI .x13 .x13 (8 : BitVec 12))                        -- 19: colPtr += 8
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))                        -- 20: r += 1
  , .base (.JAL  .x0  (relJalOff 21 5))                            -- 21: goto 5
  , .base (.JALR .x0  .x1  (0 : BitVec 12))                        -- 22: ret
  ]

theorem fpLoadInputCode_length : fpLoadInputCode.length = 23 := rfl

private theorem getS4_of_sext64 {s : State} {ptr : Nat} {v : BitVec 64}
    (h0 : rdW s (ptr + 8 * 0) = v)
    (h1 : rdW s (ptr + 8 * 1) = v.sshiftRight 63)
    (h2 : rdW s (ptr + 8 * 2) = v.sshiftRight 63)
    (h3 : rdW s (ptr + 8 * 3) = v.sshiftRight 63) :
    getS s ptr 4 = v.toInt := by
  have hu : getU s ptr 4 = v.toNat + (v.sshiftRight 63).toNat * (2 ^ 64 + 2 ^ 128 + 2 ^ 192) := by
    rw [getU_succ, getU_succ, getU_succ, getU_succ, getU_zero, Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.mul_one,
        h0, h1, h2, h3]
    have h64 : 64 * 1 = 64 := rfl
    have h128 : 64 * 2 = 128 := rfl
    have h192 : 64 * 3 = 192 := rfl
    rw [h64, h128, h192]; ring
  rw [getS_eq_getU_sub_sign s ptr 4 (by decide), show 4 - 1 = 3 by decide, h3, hu, show 64 * 4 = 256 by decide]
  by_cases hlt : v.toNat < 2 ^ 63
  · have hsh : v.sshiftRight 63 = 0#64 := by
      apply BitVec.eq_of_toInt_eq; rw [BitVec.toInt_sshiftRight, BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega), Int.shiftRight_eq_div_pow]
      have : (v.toNat : Int) / ((2 ^ 63 : Nat) : Int) = 0 := Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt)
      rw [this]; rfl
    rw [hsh, show (0#64).toNat = 0 from rfl, ite_eq_left (by decide), Int.sub_zero, Nat.zero_mul, Nat.add_zero]
    rw [BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega)]
  · have hsh : v.sshiftRight 63 = BitVec.ofNat 64 (2 ^ 64 - 1) := by
      apply BitVec.eq_of_toInt_eq; rw [BitVec.toInt_sshiftRight, BitVec.toInt_eq_toNat_cond, ite_eq_right (by omega), Int.shiftRight_eq_div_pow]
      have hvn : v.toNat < 2 ^ 64 := v.isLt
      have hdiv : ((v.toNat : Int) - ((2 ^ 64 : Nat) : Int)) / ((2 ^ 63 : Nat) : Int) = -1 := by
        have h1 : -((2 ^ 63 : Nat) : Int) ≤ (v.toNat : Int) - ((2 ^ 64 : Nat) : Int) := by omega
        have h2 : (v.toNat : Int) - ((2 ^ 64 : Nat) : Int) < 0 := by omega
        have h3 := Int.mul_ediv_add_emod ((v.toNat : Int) - ((2 ^ 64 : Nat) : Int)) ((2 ^ 63 : Nat) : Int)
        have h4 := Int.emod_nonneg ((v.toNat : Int) - ((2 ^ 64 : Nat) : Int)) (by decide : ((2 ^ 63 : Nat) : Int) ≠ 0)
        have h5 := Int.emod_lt_of_pos ((v.toNat : Int) - ((2 ^ 64 : Nat) : Int)) (by decide : (0 : Int) < ((2 ^ 63 : Nat) : Int))
        omega
      rw [hdiv]; decide
    rw [hsh, bv64_toNat_eq (by decide), ite_eq_right (by decide)]
    rw [BitVec.toInt_eq_toNat_cond, ite_eq_right (by omega)]
    push_cast; ring

/-- **Verified Specification of `fpLoadInputCode` (`23` instrs):** -/
theorem fpLoadInput_spec {regions : MemoryRegions} {image : Image}
    {base inPtr k sb ret : Nat} {s0 : State}
    (hslice : SliceAt image base fpLoadInputCode)
    (mem : Step0Mem regions image sb)
    (hin : BufOk regions image (inPtr + 8) (k * k) false)
    (hdisj : inPtr + 8 + 8 * (k * k) ≤ sb + OFF_PB0 ∨ sb + OFF_PB0 + 32 * (k * k) ≤ inPtr + 8)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 inPtr)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 sb) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (15 * k * k + 15 * k + 10) (15 * k * k + 15 * k + 10) ∧
      sf.pc = pcAt ret ∧
      MemOnlyIn s0 sf (sb + OFF_PB0) (sb + OFF_PB0 + 32 * (k * k)) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      (∀ r < k, ∀ c < k, getS sf (bEntryAddr sb k r c) 4 = (rdW s0 (inPtr + 8 + 8 * (c * k + r))).toInt) := by
  have hsb := mem.hsb_lt
  have hin_lt := hin.lt_pow64
  have hkk : k * k ≤ 65 * 65 := Nat.mul_le_mul hk65 hk65
  have hpb0_buf : BufOk regions image (sb + OFF_PB0) (4 * (k * k)) true :=
    mem.sub_bufOk (by unfold OFF_PB0; omega) (by unfold OFF_PB0 REGION_AB_BYTES; omega)
  have hfl : ∀ t < 23, t < fpLoadInputCode.length := fun t ht => ht
  obtain ⟨u1, r1, hp1, hm1, h7_1, hr1⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 0) (hfl 0 (by decide)) hpc) hpc (by decide)
  obtain ⟨u2, r2, hp2, hm2, h7_2, hr2⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 1) (hfl 1 (by decide)) hp1) hp1 (by decide)
  obtain ⟨u3, r3, hp3, hm3, h29_3, hr3⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 2) (hfl 2 (by decide)) hp2) hp2 (by decide)
  obtain ⟨u4, r4, hp4, hm4, h13_4, hr4⟩ := step_addi_nat_ex (regions := regions) (off := 8) (fetch_of_slice hslice (k := 3) (hfl 3 (by decide)) hp3) hp3 (by decide)
    (by rw [hr3 .x10 (by decide), hr2 .x10 (by decide), hr1 .x10 (by decide), hx10]) (by decide)
  obtain ⟨u5, r5, hp5, hm5, h5_5, hr5⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 4) (hfl 4 (by decide)) hp4) hp4 (by decide)
  have hmu5 : u5.mem = s0.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  have hcs5 : ∀ r, IsCalleeSaved r → u5.getReg r = s0.getReg r := fun r hr =>
    (hr5 r (s0s_cs_ne_tmp hr).1).trans ((hr4 r (s0s_cs_ne_tmp hr).2.2.2.2.2.2.1).trans
      ((hr3 r (s0s_cs_ne_tmp hr).2.2.2.2.2.2.2.2.1).trans ((hr2 r (s0s_cs_ne_tmp hr).2.2.1).trans (hr1 r (s0s_cs_ne_tmp hr).2.2.1))))
  have h7_5 : u5.getReg .x7 = BitVec.ofNat 64 (sb + OFF_PB0) := by
    rw [hr5 .x7 (by decide), hr4 .x7 (by decide), hr3 .x7 (by decide), h7_2, hr1 .x12 (by decide), hx12, h7_1, s0s_lui_001, bv64_add]
  have h29_5 : u5.getReg .x29 = BitVec.ofNat 64 (8 * k) := by
    rw [hr5 .x29 (by decide), hr4 .x29 (by decide), h29_3, hr2 .x11 (by decide), hr1 .x11 (by decide), hx11]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), Nat.shiftLeft_eq]
    rw [show (3 : BitVec 6).toNat = 3 by decide, show 2 ^ 3 = 8 by decide, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have h11_5 : u5.getReg .x11 = BitVec.ofNat 64 k := by
    rw [hr5 .x11 (by decide), hr4 .x11 (by decide), hr3 .x11 (by decide), hr2 .x11 (by decide), hr1 .x11 (by decide), hx11]
  -- Outer loop r = 0 .. k
  have houter : ∀ r ≤ k, ∃ st : State, GuardedRunsLe regions image u5 st (r * (15 * k + 15)) (r * (15 * k + 15)) ∧
      st.pc = pcAt (base + 5) ∧
      st.getReg .x5 = BitVec.ofNat 64 r ∧ st.getReg .x11 = BitVec.ofNat 64 k ∧
      st.getReg .x29 = BitVec.ofNat 64 (8 * k) ∧
      st.getReg .x13 = BitVec.ofNat 64 (inPtr + 8 + 8 * r) ∧
      st.getReg .x7 = BitVec.ofNat 64 (sb + OFF_PB0 + 32 * (r * k)) ∧
      (∀ reg, IsCalleeSaved reg → st.getReg reg = s0.getReg reg) ∧
      MemOnlyIn u5 st (sb + OFF_PB0) (sb + OFF_PB0 + 32 * (r * k)) ∧
      (∀ r' < r, ∀ c < k, getS st (bEntryAddr sb k r' c) 4 = (rdW s0 (inPtr + 8 + 8 * (c * k + r'))).toInt) := by
    intro r
    induction r with
    | zero =>
      intro _; refine ⟨u5, by rw [Nat.zero_mul]; exact GuardedRunsLe.zero _ _ _, hp5, by rw [h5_5]; decide, h11_5, h29_5,
        by rw [Nat.mul_zero, Nat.add_zero, hr5 .x13 (by decide), h13_4],
        by rw [Nat.zero_mul, Nat.mul_zero, Nat.add_zero]; exact h7_5, hcs5, MemOnlyIn.refl _ _ _,
        fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
    | succ r ihr =>
      intro hrk
      obtain ⟨st, rt, hpt, h5t, h11t, h29t, h13t, h7t, hcst, hmt, hbt⟩ := ihr (by omega)
      obtain ⟨a0, ra0, hpa0, hma0, hra0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 5) (hfl 5 (by decide)) hpt) hpt
        (by rw [h5t, h11t, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
      obtain ⟨a1, ra1, hpa1, hma1, h28_a1, hra1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 6) (hfl 6 (by decide)) hpa0) hpa0 (by decide)
      obtain ⟨a2, ra2, hpa2, hma2, h6_a2, hra2⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 7) (hfl 7 (by decide)) hpa1) hpa1 (by decide)
      have hma2 : a2.mem = st.mem := hma2.trans (hma1.trans hma0)
      have hcs_a2 : ∀ reg, IsCalleeSaved reg → a2.getReg reg = s0.getReg reg := fun reg hr =>
        (hra2 reg (s0s_cs_ne_tmp hr).2.1).trans ((hra1 reg (s0s_cs_ne_tmp hr).2.2.2.2.2.2.2.1).trans ((hra0 reg).trans (hcst reg hr)))
      -- Inner loop c = 0 .. k
      have hinner : ∀ c ≤ k, ∃ si : State, GuardedRunsLe regions image a2 si (c * 15) (c * 15) ∧
          si.pc = pcAt (base + 8) ∧
          si.getReg .x5 = BitVec.ofNat 64 r ∧ si.getReg .x6 = BitVec.ofNat 64 c ∧
          si.getReg .x11 = BitVec.ofNat 64 k ∧ si.getReg .x13 = BitVec.ofNat 64 (inPtr + 8 + 8 * r) ∧
          si.getReg .x29 = BitVec.ofNat 64 (8 * k) ∧
          si.getReg .x28 = BitVec.ofNat 64 (inPtr + 8 + 8 * (c * k + r)) ∧
          si.getReg .x7 = BitVec.ofNat 64 (sb + OFF_PB0 + 32 * (r * k + c)) ∧
          (∀ reg, IsCalleeSaved reg → si.getReg reg = s0.getReg reg) ∧
          MemOnlyIn a2 si (sb + OFF_PB0 + 32 * (r * k)) (sb + OFF_PB0 + 32 * (r * k + c)) ∧
          (∀ c' < c, getS si (bEntryAddr sb k r c') 4 = (rdW s0 (inPtr + 8 + 8 * (c' * k + r))).toInt) := by
        intro c
        induction c with
        | zero =>
          intro _; refine ⟨a2, GuardedRunsLe.zero _ _ _, hpa2,
            (hra2 .x5 (by decide)).trans ((hra1 .x5 (by decide)).trans ((hra0 .x5).trans h5t)),
            by rw [h6_a2]; decide,
            (hra2 .x11 (by decide)).trans ((hra1 .x11 (by decide)).trans ((hra0 .x11).trans h11t)),
            (hra2 .x13 (by decide)).trans ((hra1 .x13 (by decide)).trans ((hra0 .x13).trans h13t)),
            (hra2 .x29 (by decide)).trans ((hra1 .x29 (by decide)).trans ((hra0 .x29).trans h29t)),
            by rw [Nat.zero_mul, Nat.zero_add, hra2 .x28 (by decide), h28_a1, hra0 .x13, h13t],
            by rw [Nat.add_zero, hra2 .x7 (by decide), hra1 .x7 (by decide), hra0 .x7, h7t],
            hcs_a2, MemOnlyIn.refl _ _ _, fun _ hc => absurd hc (Nat.not_lt_zero _)⟩
        | succ c ihc =>
          intro hck
          obtain ⟨si, ri, hpi, h5i, h6i, h11i, h13i, h29i, h28i, h7i, hcsi, hmi, hbi⟩ := ihc (by omega)
          have hck_lt : c * k + r < k * k := by have : c * k + k ≤ k * k := (by nlinarith); omega
          have hrk_lt : r * k + c < k * k := by have : r * k + k ≤ k * k := (by nlinarith); omega
          obtain ⟨b0, rb0, hpb0, hmb0, hrb0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 8) (hfl 8 (by decide)) hpi) hpi
            (by rw [h6i, h11i, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
          obtain ⟨b1, rb1, hpb1, hmb1, h30_1, hrb1⟩ := step_ld_buf_ex (regions := regions) (i := c * k + r)
            (fetch_of_slice hslice (k := 9) (hfl 9 (by decide)) hpb0) hpb0 hin hck_lt
            (by rw [hrb0 .x28, h28i, sext12_zero, BitVec.add_zero]) (by decide)
          obtain ⟨b2, rb2, hpb2, hmb2, h31_2, hrb2⟩ := step_srai_ex (regions := regions) (fetch_of_slice hslice (k := 10) (hfl 10 (by decide)) hpb1) hpb1 (by decide)
          have h7_b2 : b2.getReg .x7 = BitVec.ofNat 64 (sb + OFF_PB0 + 32 * (r * k + c)) := by
            rw [hrb2 .x7 (by decide), hrb1 .x7 (by decide), hrb0 .x7, h7i]
          have ha_w : ∀ w < 4, BitVec.ofNat 64 (sb + OFF_PB0 + 32 * (r * k + c)) + signExtend12 (BitVec.ofNat 12 (8 * w)) =
              BitVec.ofNat 64 (sb + OFF_PB0 + 8 * (4 * (r * k + c) + w)) := fun w hw => by
            rw [s8m_sext12 (by omega), bv64_add]; congr 1; omega
          obtain ⟨b3, rb3, hpb3, hw3, hf3, hrb3⟩ := step_sd_buf_ex (regions := regions) (i := 4 * (r * k + c) + 0)
            (fetch_of_slice hslice (k := 11) (hfl 11 (by decide)) hpb2) hpb2 hpb0_buf (by omega) (by rw [h7_b2]; exact ha_w 0 (by decide))
          obtain ⟨b4, rb4, hpb4, hw4, hf4, hrb4⟩ := step_sd_buf_ex (regions := regions) (i := 4 * (r * k + c) + 1)
            (fetch_of_slice hslice (k := 12) (hfl 12 (by decide)) hpb3) hpb3 hpb0_buf (by omega) (by rw [hrb3 .x7, h7_b2]; exact ha_w 1 (by decide))
          obtain ⟨b5, rb5, hpb5, hw5, hf5, hrb5⟩ := step_sd_buf_ex (regions := regions) (i := 4 * (r * k + c) + 2)
            (fetch_of_slice hslice (k := 13) (hfl 13 (by decide)) hpb4) hpb4 hpb0_buf (by omega) (by rw [hrb4 .x7, hrb3 .x7, h7_b2]; exact ha_w 2 (by decide))
          obtain ⟨b6, rb6, hpb6, hw6, hf6, hrb6⟩ := step_sd_buf_ex (regions := regions) (i := 4 * (r * k + c) + 3)
            (fetch_of_slice hslice (k := 14) (hfl 14 (by decide)) hpb5) hpb5 hpb0_buf (by omega) (by rw [hrb5 .x7, hrb4 .x7, hrb3 .x7, h7_b2]; exact ha_w 3 (by decide))
          obtain ⟨b7, rb7, hpb7, hmb7, h28_7, hrb7⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 15) (hfl 15 (by decide)) hpb6) hpb6 (by decide)
          obtain ⟨b8, rb8, hpb8, hmb8, h7_8, hrb8⟩ := step_addi_nat_ex (regions := regions) (off := 32)
            (fetch_of_slice hslice (k := 16) (hfl 16 (by decide)) hpb7) hpb7 (by decide)
            (by rw [hrb7 .x7 (by decide), hrb6 .x7, hrb5 .x7, hrb4 .x7, hrb3 .x7, h7_b2]) (by decide)
          obtain ⟨b9, rb9, hpb9, hmb9, h6_9, hrb9⟩ := step_addi_nat_ex (regions := regions) (off := 1)
            (fetch_of_slice hslice (k := 17) (hfl 17 (by decide)) hpb8) hpb8 (by decide)
            (by rw [hrb8 .x6 (by decide), hrb7 .x6 (by decide), hrb6 .x6, hrb5 .x6, hrb4 .x6, hrb3 .x6, hrb2 .x6 (by decide), hrb1 .x6 (by decide), hrb0 .x6, h6i]) (by decide)
          obtain ⟨b10, rb10, hpb10, hmb10, hrb10⟩ := step_j_ex (regions := regions)
            (fetch_of_slice hslice (k := 18) (hfl 18 (by decide)) hpb9) hpb9 (s8m_pcAt_jl base (fromIdx := 18) (toIdx := 8) (by decide) (by decide))
          have hm10_6 : b10.mem = b6.mem := hmb10.trans (hmb9.trans (hmb8.trans hmb7))
          have hm2_i : b2.mem = si.mem := hmb2.trans (hmb1.trans hmb0)
          have hmem_10_i : MemOnlyIn si b10 (bEntryAddr sb k r c) (bEntryAddr sb k r c + 32) := fun ad had hdisj' => by
            have : rdW b10 ad = rdW b6 ad := by unfold rdW MachineState.getMem; rw [hm10_6]
            rw [this, hf6 ad had (by unfold bEntryAddr at hdisj'; omega), hf5 ad had (by unfold bEntryAddr at hdisj'; omega),
                hf4 ad had (by unfold bEntryAddr at hdisj'; omega), hf3 ad had (by unfold bEntryAddr at hdisj'; omega)]
            unfold rdW MachineState.getMem; rw [hm2_i]
          have hval_b1 : b1.getReg .x30 = rdW s0 (inPtr + 8 + 8 * (c * k + r)) := by
            rw [h30_1]
            have : rdW b0 (inPtr + 8 + 8 * (c * k + r)) = rdW si (inPtr + 8 + 8 * (c * k + r)) := by unfold rdW MachineState.getMem; rw [hmb0]
            rw [this, hmi _ (by omega) (by omega)]
            have : rdW a2 (inPtr + 8 + 8 * (c * k + r)) = rdW st (inPtr + 8 + 8 * (c * k + r)) := by unfold rdW MachineState.getMem; rw [hma2]
            rw [this, hmt _ (by omega) (by omega)]
            unfold rdW MachineState.getMem; rw [hmu5]
          have hbc : getS b10 (bEntryAddr sb k r c) 4 = (rdW s0 (inPtr + 8 + 8 * (c * k + r))).toInt := by
            apply getS4_of_sext64
            · have : rdW b10 (bEntryAddr sb k r c + 8 * 0) = rdW b6 (sb + OFF_PB0 + 8 * (4 * (r * k + c) + 0)) := by
                unfold rdW MachineState.getMem bEntryAddr; rw [hm10_6]; congr 2; omega
              rw [this, hf6 _ (by unfold OFF_PB0; omega) (by omega), hf5 _ (by unfold OFF_PB0; omega) (by omega),
                  hf4 _ (by unfold OFF_PB0; omega) (by omega), hw3, hrb2 .x30 (by decide), hval_b1]
            · have : rdW b10 (bEntryAddr sb k r c + 8 * 1) = rdW b6 (sb + OFF_PB0 + 8 * (4 * (r * k + c) + 1)) := by
                unfold rdW MachineState.getMem bEntryAddr; rw [hm10_6]; congr 2; omega
              rw [this, hf6 _ (by unfold OFF_PB0; omega) (by omega), hf5 _ (by unfold OFF_PB0; omega) (by omega),
                  hw4, hrb3 .x31, h31_2, hval_b1]; rfl
            · have : rdW b10 (bEntryAddr sb k r c + 8 * 2) = rdW b6 (sb + OFF_PB0 + 8 * (4 * (r * k + c) + 2)) := by
                unfold rdW MachineState.getMem bEntryAddr; rw [hm10_6]; congr 2; omega
              rw [this, hf6 _ (by unfold OFF_PB0; omega) (by omega), hw5, hrb4 .x31, hrb3 .x31, h31_2, hval_b1]; rfl
            · have : rdW b10 (bEntryAddr sb k r c + 8 * 3) = rdW b6 (sb + OFF_PB0 + 8 * (4 * (r * k + c) + 3)) := by
                unfold rdW MachineState.getMem bEntryAddr; rw [hm10_6]; congr 2; omega
              rw [this, hw6, hrb5 .x31, hrb4 .x31, hrb3 .x31, h31_2, hval_b1]; rfl
          have rstep := (((((((((rb0.thenDo rb1).thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7).thenDo rb8).thenDo rb9).thenDo rb10
          refine ⟨b10, (ri.thenDo (GuardedRunsLe.of_exact rstep)).mono (by omega) (by omega), hpb10,
            (hrb10 .x5).trans ((hrb9 .x5 (by decide)).trans ((hrb8 .x5 (by decide)).trans ((hrb7 .x5 (by decide)).trans ((hrb6 .x5).trans ((hrb5 .x5).trans ((hrb4 .x5).trans ((hrb3 .x5).trans ((hrb2 .x5 (by decide)).trans ((hrb1 .x5 (by decide)).trans ((hrb0 .x5).trans h5i)))))))))),
            (hrb10 .x6).trans h6_9,
            (hrb10 .x11).trans ((hrb9 .x11 (by decide)).trans ((hrb8 .x11 (by decide)).trans ((hrb7 .x11 (by decide)).trans ((hrb6 .x11).trans ((hrb5 .x11).trans ((hrb4 .x11).trans ((hrb3 .x11).trans ((hrb2 .x11 (by decide)).trans ((hrb1 .x11 (by decide)).trans ((hrb0 .x11).trans h11i)))))))))),
            (hrb10 .x13).trans ((hrb9 .x13 (by decide)).trans ((hrb8 .x13 (by decide)).trans ((hrb7 .x13 (by decide)).trans ((hrb6 .x13).trans ((hrb5 .x13).trans ((hrb4 .x13).trans ((hrb3 .x13).trans ((hrb2 .x13 (by decide)).trans ((hrb1 .x13 (by decide)).trans ((hrb0 .x13).trans h13i)))))))))),
            (hrb10 .x29).trans ((hrb9 .x29 (by decide)).trans ((hrb8 .x29 (by decide)).trans ((hrb7 .x29 (by decide)).trans ((hrb6 .x29).trans ((hrb5 .x29).trans ((hrb4 .x29).trans ((hrb3 .x29).trans ((hrb2 .x29 (by decide)).trans ((hrb1 .x29 (by decide)).trans ((hrb0 .x29).trans h29i)))))))))),
            by rw [hrb10 .x28, hrb9 .x28 (by decide), hrb8 .x28 (by decide), h28_7,
                hrb6 .x28, hrb5 .x28, hrb4 .x28, hrb3 .x28, hrb2 .x28 (by decide), hrb1 .x28 (by decide), hrb0 .x28, h28i,
                hrb6 .x29, hrb5 .x29, hrb4 .x29, hrb3 .x29, hrb2 .x29 (by decide), hrb1 .x29 (by decide), hrb0 .x29, h29i, bv64_add]
               congr 1; ring,
            by rw [hrb10 .x7, hrb9 .x7 (by decide), h7_8]; congr 1,
            fun reg hreg => (hrb10 reg).trans ((hrb9 reg (s0s_cs_ne_tmp hreg).2.1).trans ((hrb8 reg (s0s_cs_ne_tmp hreg).2.2.1).trans
              ((hrb7 reg (s0s_cs_ne_tmp hreg).2.2.2.2.2.2.2.1).trans ((hrb6 reg).trans ((hrb5 reg).trans ((hrb4 reg).trans
                ((hrb3 reg).trans ((hrb2 reg (s0s_cs_ne_tmp hreg).2.2.2.2.2.2.2.2.2.2).trans ((hrb1 reg (s0s_cs_ne_tmp hreg).2.2.2.2.2.2.2.2.2.1).trans ((hrb0 reg).trans (hcsi reg hreg))))))))))),
            fun ad had hdisj' => by
              rw [hmem_10_i ad had (by unfold bEntryAddr; omega), hmi ad had (by omega)],
            fun c' hc' => if heq : c' = c then heq ▸ hbc else by
              rw [← hbi c' (by omega)]; exact getS_congr fun w hw => hmem_10_i _ (by unfold bEntryAddr OFF_PB0; omega) (by unfold bEntryAddr; omega)⟩
      obtain ⟨sI, rI, hpI, h5I, h6I, h11I, h13I, h29I, _, h7I, hcsI, hmI, hbI⟩ := hinner k le_rfl
      obtain ⟨c0, rc0, hpc0, hmc0, hrc0⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 8) (hfl 8 (by decide)) hpI) hpI (by rw [h6I, h11I]) (s8m_pcAt_br base (fromIdx := 8) (toIdx := 19) (by decide) (by decide))
      obtain ⟨c1, rc1, hpc1, hmc1, h13_1, hrc1⟩ := step_addi_nat_ex (regions := regions) (off := 8)
        (fetch_of_slice hslice (k := 19) (hfl 19 (by decide)) hpc0) hpc0 (by decide) ((hrc0 .x13).trans h13I) (by decide)
      obtain ⟨c2, rc2, hpc2, hmc2, h5_2, hrc2⟩ := step_addi_nat_ex (regions := regions) (off := 1)
        (fetch_of_slice hslice (k := 20) (hfl 20 (by decide)) hpc1) hpc1 (by decide) ((hrc1 .x5 (by decide)).trans ((hrc0 .x5).trans h5I)) (by decide)
      obtain ⟨c3, rc3, hpc3, hmc3, hrc3⟩ := step_j_ex (regions := regions)
        (fetch_of_slice hslice (k := 21) (hfl 21 (by decide)) hpc2) hpc2 (s8m_pcAt_jl base (fromIdx := 21) (toIdx := 5) (by decide) (by decide))
      have hmc3_I : c3.mem = sI.mem := hmc3.trans (hmc2.trans (hmc1.trans hmc0))
      have rpre := (ra0.thenDo ra1).thenDo ra2
      have rpost := ((rc0.thenDo rc1).thenDo rc2).thenDo rc3
      have hcy_o : r * (15 * k + 15) + 3 + k * 15 + 4 ≤ (r + 1) * (15 * k + 15) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm k 15]; omega
      refine ⟨c3, (((rt.thenDo (GuardedRunsLe.of_exact rpre)).thenDo rI).thenDo (GuardedRunsLe.of_exact rpost)).mono hcy_o hcy_o,
        hpc3, (hrc3 .x5).trans h5_2,
        (hrc3 .x11).trans ((hrc2 .x11 (by decide)).trans ((hrc1 .x11 (by decide)).trans ((hrc0 .x11).trans h11I))),
        (hrc3 .x29).trans ((hrc2 .x29 (by decide)).trans ((hrc1 .x29 (by decide)).trans ((hrc0 .x29).trans h29I))),
        by rw [hrc3 .x13, hrc2 .x13 (by decide), h13_1]; congr 1,
        by rw [hrc3 .x7, hrc2 .x7 (by decide), hrc1 .x7 (by decide), hrc0 .x7, h7I]; congr 1; ring,
        fun reg hreg => (hrc3 reg).trans ((hrc2 reg (s0s_cs_ne_tmp hreg).1).trans ((hrc1 reg (s0s_cs_ne_tmp hreg).2.2.2.2.2.2.1).trans ((hrc0 reg).trans (hcsI reg hreg)))),
        fun ad had hdisj' => by
          have hdisj1 : ad < sb + OFF_PB0 + 32 * (r * k) ∨ sb + OFF_PB0 + 32 * (r * k + k) ≤ ad := by
            rcases hdisj' with h | h
            · exact Or.inl (by omega)
            · rw [Nat.add_mul, Nat.one_mul] at h; exact Or.inr h
          have hdisj2 : ad < sb + OFF_PB0 ∨ sb + OFF_PB0 + 32 * (r * k) ≤ ad := by
            rcases hdisj' with h | h
            · exact Or.inl h
            · rw [Nat.add_mul, Nat.one_mul] at h; exact Or.inr (by omega)
          have : rdW c3 ad = rdW sI ad := by unfold rdW MachineState.getMem; rw [hmc3_I]
          rw [this, hmI ad had hdisj1]; have : rdW a2 ad = rdW st ad := by unfold rdW MachineState.getMem; rw [hma2]
          rw [this, hmt ad had hdisj2],
        fun r' hr' c hc => if heq : r' = r then heq ▸ ((getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc3_I]).trans (hbI c hc))
          else by
            rw [← hbt r' (by omega) c hc]; apply getS_congr; intro w hw
            have hmul_lt : r' * k + c < r * k := by
              have h := Nat.mul_le_mul_right k (show r' + 1 ≤ r by omega)
              rw [Nat.add_mul, Nat.one_mul] at h; omega
            have hmul_65 : r' * k + c < 65 * 65 := lt_of_lt_of_le hmul_lt (Nat.le_trans (Nat.mul_le_mul_right k (by omega)) hkk)
            have : rdW c3 (bEntryAddr sb k r' c + 8 * w) = rdW sI (bEntryAddr sb k r' c + 8 * w) := by unfold rdW MachineState.getMem; rw [hmc3_I]
            rw [this, hmI _ (by unfold bEntryAddr OFF_PB0; omega) (Or.inl (by unfold bEntryAddr; omega))]
            unfold rdW MachineState.getMem; rw [hma2]⟩
  obtain ⟨sE, rE, hpE, h5E, h11E, _, _, _, hcsE, hmE, hbE⟩ := houter k le_rfl
  obtain ⟨f0, rf0, hpf0, hmf0, hrf0⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 5) (hfl 5 (by decide)) hpE) hpE (by rw [h5E, h11E]) (s8m_pcAt_br base (fromIdx := 5) (toIdx := 22) (by decide) (by decide))
  obtain ⟨sf, rret, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 22) (hfl 22 (by decide)) hpf0) hpf0
    ((hrf0 .x1).trans ((hcsE .x1 (by decide)).trans hra)) hret
  have hmf_E : sf.mem = sE.mem := hmf.trans hmf0
  have rinit := (((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5
  have hcy_fin : 5 + k * (15 * k + 15) + 2 ≤ 15 * k * k + 15 * k + 10 := by
    rw [Nat.mul_add, Nat.mul_comm k (15 * k), Nat.mul_assoc, Nat.mul_comm k 15]; omega
  refine ⟨sf, (((GuardedRunsLe.of_exact rinit).thenDo rE).thenDo (GuardedRunsLe.of_exact (rf0.thenDo rret))).mono hcy_fin hcy_fin,
    hpcf,
    fun ad had hdisj' => by
      have : rdW sf ad = rdW sE ad := by unfold rdW MachineState.getMem; rw [hmf_E]
      rw [this, hmE ad had hdisj']; unfold rdW MachineState.getMem; rw [hmu5],
    fun reg hreg => (hrf reg).trans ((hrf0 reg).trans (hcsE reg hreg)),
    fun r hr c hc => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf_E]).trans (hbE r hr c hc)⟩

-- =====================================================================
-- Section 2: `fpWriteOutVecCode` (12 instrs) & `fpCopyBOrigCode` (15 instrs)
-- =====================================================================

/-- Relocatable `b_0` output writer (`12` instrs, leaf): copies limb `0` of `B[0, c]` (`0 ≤ c < k`)
to `outPtr + 8 * c`. Args: `x10 = sb`, `x11 = outPtr`, `x12 = k`, `x1 = pcAt ret`. Preserves ALL `IsCalleeSaved`. -/
def fpWriteOutVecCode : List Instruction :=
  [ .base (.LUI  .x5  (BitVec.ofNat 20 0x001))                     -- 0: OFF_PB0
  , .base (.ADD  .x5  .x10 .x5)                                    -- 1: src = sb + OFF_PB0
  , .base (.ADDI .x6  .x11 (0 : BitVec 12))                        -- 2: dst = outPtr
  , .base (.ADDI .x7  .x0  (0 : BitVec 12))                        -- 3: c = 0
  , .base (.BGEU .x7  .x12 (relBranchOff 4 11))                    -- 4: if c >= k goto 11
  , .base (.LD   .x28 .x5  (0 : BitVec 12))                        -- 5: val
  , .base (.SD   .x6  .x28 (0 : BitVec 12))                        -- 6: out[c] = val
  , .base (.ADDI .x5  .x5  (32 : BitVec 12))                       -- 7: src += 32
  , .base (.ADDI .x6  .x6  (8 : BitVec 12))                        -- 8: dst += 8
  , .base (.ADDI .x7  .x7  (1 : BitVec 12))                        -- 9: c += 1
  , .base (.JAL  .x0  (relJalOff 10 4))                            -- 10: goto 4
  , .base (.JALR .x0  .x1  (0 : BitVec 12))                        -- 11: ret
  ]

theorem fpWriteOutVecCode_length : fpWriteOutVecCode.length = 12 := rfl

/-- **Verified Specification of `fpWriteOutVecCode` (`12` instrs):** -/
theorem fpWriteOutVec_spec {regions : MemoryRegions} {image : Image}
    {base sb outPtr k ret : Nat} {s0 : State}
    (hslice : SliceAt image base fpWriteOutVecCode)
    (mem : Step0Mem regions image sb)
    (hout : BufOk regions image outPtr k true)
    (hdisj : outPtr + 8 * k ≤ sb + OFF_PB0 ∨ sb + OFF_PB0 + 32 * k ≤ outPtr)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 outPtr)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 k) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (8 * k + 10) (8 * k + 10) ∧
      sf.pc = pcAt ret ∧
      MemOnlyIn s0 sf outPtr (outPtr + 8 * k) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      (∀ c < k, rdW sf (outPtr + 8 * c) = rdW s0 (bEntryAddr sb k 0 c)) := by
  have hsb := mem.hsb_lt
  have hout_lt := hout.lt_pow64
  have hpb0_buf : BufOk regions image (sb + OFF_PB0) (4 * k) false :=
    (mem.sub_bufOk (by unfold OFF_PB0; omega) (by unfold OFF_PB0 REGION_AB_BYTES; omega)).toRead
  have hfl : ∀ t < 12, t < fpWriteOutVecCode.length := fun t ht => ht
  obtain ⟨u1, r1, hp1, hm1, h5_1, hr1⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 0) (hfl 0 (by decide)) hpc) hpc (by decide)
  obtain ⟨u2, r2, hp2, hm2, h5_2, hr2⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 1) (hfl 1 (by decide)) hp1) hp1 (by decide)
  obtain ⟨u3, r3, hp3, hm3, h6_3, hr3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 2) (hfl 2 (by decide)) hp2) hp2 (by decide)
  obtain ⟨u4, r4, hp4, hm4, h7_4, hr4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 3) (hfl 3 (by decide)) hp3) hp3 (by decide)
  have hmu4 : u4.mem = s0.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hcs4 : ∀ r, IsCalleeSaved r → u4.getReg r = s0.getReg r := fun r hr =>
    (hr4 r (s0s_cs_ne_tmp hr).2.2.1).trans ((hr3 r (s0s_cs_ne_tmp hr).2.1).trans ((hr2 r (s0s_cs_ne_tmp hr).1).trans (hr1 r (s0s_cs_ne_tmp hr).1)))
  have h5_4 : u4.getReg .x5 = BitVec.ofNat 64 (sb + OFF_PB0) := by
    rw [hr4 .x5 (by decide), hr3 .x5 (by decide), h5_2, hr1 .x10 (by decide), hx10, h5_1, s0s_lui_001, bv64_add]
  have h6_4 : u4.getReg .x6 = BitVec.ofNat 64 outPtr := by
    rw [hr4 .x6 (by decide), h6_3, hr2 .x11 (by decide), hr1 .x11 (by decide), hx11]
  have h12_4 : u4.getReg .x12 = BitVec.ofNat 64 k := by
    rw [hr4 .x12 (by decide), hr3 .x12 (by decide), hr2 .x12 (by decide), hr1 .x12 (by decide), hx12]
  have hloop : ∀ c ≤ k, ∃ st : State, GuardedRunsLe regions image u4 st (8 * c) (8 * c) ∧
      st.pc = pcAt (base + 4) ∧
      st.getReg .x5 = BitVec.ofNat 64 (sb + OFF_PB0 + 32 * c) ∧
      st.getReg .x6 = BitVec.ofNat 64 (outPtr + 8 * c) ∧
      st.getReg .x7 = BitVec.ofNat 64 c ∧ st.getReg .x12 = BitVec.ofNat 64 k ∧
      (∀ r, IsCalleeSaved r → st.getReg r = s0.getReg r) ∧
      MemOnlyIn u4 st outPtr (outPtr + 8 * c) ∧
      (∀ c' < c, rdW st (outPtr + 8 * c') = rdW s0 (bEntryAddr sb k 0 c')) := by
    intro c
    induction c with
    | zero =>
      intro _; refine ⟨u4, GuardedRunsLe.zero _ _ _, hp4, by rw [Nat.mul_zero, Nat.add_zero]; exact h5_4,
        by rw [Nat.mul_zero, Nat.add_zero]; exact h6_4, by rw [h7_4]; decide, h12_4, hcs4, MemOnlyIn.refl _ _ _,
        fun _ hc => absurd hc (Nat.not_lt_zero _)⟩
    | succ c ih =>
      intro hck
      obtain ⟨st, rt, hpt, h5t, h6t, h7t, h12t, hcst, hmt, hot⟩ := ih (by omega)
      obtain ⟨b0, rb0, hpb0, hmb0, hrb0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 4) (hfl 4 (by decide)) hpt) hpt
        (by rw [h7t, h12t, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
      obtain ⟨b1, rb1, hpb1, hmb1, h28_1, hrb1⟩ := step_ld_buf_ex (regions := regions) (i := 4 * c)
        (fetch_of_slice hslice (k := 5) (hfl 5 (by decide)) hpb0) hpb0 hpb0_buf (by omega)
        (by rw [hrb0 .x5, h5t, sext12_zero, BitVec.add_zero]; congr 1; omega) (by decide)
      obtain ⟨b2, rb2, hpb2, hw2, hf2, hrb2⟩ := step_sd_buf_ex (regions := regions) (i := c)
        (fetch_of_slice hslice (k := 6) (hfl 6 (by decide)) hpb1) hpb1 hout (by omega)
        (by rw [hrb1 .x6 (by decide), hrb0 .x6, h6t, sext12_zero, BitVec.add_zero])
      obtain ⟨b3, rb3, hpb3, hmb3, h5_3, hrb3⟩ := step_addi_nat_ex (regions := regions) (off := 32)
        (fetch_of_slice hslice (k := 7) (hfl 7 (by decide)) hpb2) hpb2 (by decide)
        (by rw [hrb2 .x5, hrb1 .x5 (by decide), hrb0 .x5, h5t]) (by decide)
      obtain ⟨b4, rb4, hpb4, hmb4, h6_4', hrb4⟩ := step_addi_nat_ex (regions := regions) (off := 8)
        (fetch_of_slice hslice (k := 8) (hfl 8 (by decide)) hpb3) hpb3 (by decide)
        (by rw [hrb3 .x6 (by decide), hrb2 .x6, hrb1 .x6 (by decide), hrb0 .x6, h6t]) (by decide)
      obtain ⟨b5, rb5, hpb5, hmb5, h7_5, hrb5⟩ := step_addi_nat_ex (regions := regions) (off := 1)
        (fetch_of_slice hslice (k := 9) (hfl 9 (by decide)) hpb4) hpb4 (by decide)
        (by rw [hrb4 .x7 (by decide), hrb3 .x7 (by decide), hrb2 .x7, hrb1 .x7 (by decide), hrb0 .x7, h7t]) (by decide)
      obtain ⟨b6, rb6, hpb6, hmb6, hrb6⟩ := step_j_ex (regions := regions)
        (fetch_of_slice hslice (k := 10) (hfl 10 (by decide)) hpb5) hpb5 (s8m_pcAt_jl base (fromIdx := 10) (toIdx := 4) (by decide) (by decide))
      have hmb6_2 : b6.mem = b2.mem := hmb6.trans (hmb5.trans (hmb4.trans hmb3))
      have rstep := (((((rb0.thenDo rb1).thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6
      refine ⟨b6, (rt.thenDo (GuardedRunsLe.of_exact rstep)).mono (by omega) (by omega), hpb6,
        by rw [hrb6 .x5, hrb5 .x5 (by decide), hrb4 .x5 (by decide), h5_3]; congr 1,
        by rw [hrb6 .x6, hrb5 .x6 (by decide), h6_4']; congr 1,
        (hrb6 .x7).trans h7_5,
        (hrb6 .x12).trans ((hrb5 .x12 (by decide)).trans ((hrb4 .x12 (by decide)).trans ((hrb3 .x12 (by decide)).trans ((hrb2 .x12).trans ((hrb1 .x12 (by decide)).trans ((hrb0 .x12).trans h12t)))))),
        fun r hr => (hrb6 r).trans ((hrb5 r (s0s_cs_ne_tmp hr).2.2.1).trans ((hrb4 r (s0s_cs_ne_tmp hr).2.1).trans ((hrb3 r (s0s_cs_ne_tmp hr).1).trans ((hrb2 r).trans ((hrb1 r (s0s_cs_ne_tmp hr).2.2.2.2.2.2.2.1).trans ((hrb0 r).trans (hcst r hr))))))),
        fun ad had hdisj' => by
          have : rdW b6 ad = rdW b2 ad := by unfold rdW MachineState.getMem; rw [hmb6_2]
          rw [this, hf2 ad had (by omega)]
          have : rdW b1 ad = rdW st ad := by unfold rdW MachineState.getMem; rw [hmb1, hmb0]
          rw [this, hmt ad had (by omega)],
        fun c' hc' => if heq : c' = c then by
          subst heq
          have : rdW b6 (outPtr + 8 * c') = rdW b2 (outPtr + 8 * c') := by unfold rdW MachineState.getMem; rw [hmb6_2]
          rw [this, hw2, h28_1]
          have : rdW b0 (sb + OFF_PB0 + 8 * (4 * c')) = rdW st (sb + OFF_PB0 + 32 * c') := by
            unfold rdW MachineState.getMem; rw [hmb0]; congr 2; omega
          rw [this, hmt _ (by unfold OFF_PB0; omega) (by omega)]
          unfold rdW MachineState.getMem bEntryAddr; rw [hmu4]; congr 2; rw [Nat.zero_mul, Nat.zero_add]
        else by
          have : rdW b6 (outPtr + 8 * c') = rdW b2 (outPtr + 8 * c') := by unfold rdW MachineState.getMem; rw [hmb6_2]
          rw [this, hf2 _ (by omega) (by omega)]
          have : rdW b1 (outPtr + 8 * c') = rdW st (outPtr + 8 * c') := by unfold rdW MachineState.getMem; rw [hmb1, hmb0]
          rw [this]; exact hot c' (by omega)⟩
  obtain ⟨sE, rE, hpE, _, _, h7E, h12E, hcsE, hmE, hoE⟩ := hloop k le_rfl
  obtain ⟨f0, rf0, hpf0, hmf0, hrf0⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 4) (hfl 4 (by decide)) hpE) hpE (by rw [h7E, h12E]) (s8m_pcAt_br base (fromIdx := 4) (toIdx := 11) (by decide) (by decide))
  obtain ⟨sf, rret, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 11) (hfl 11 (by decide)) hpf0) hpf0
    ((hrf0 .x1).trans ((hcsE .x1 (by decide)).trans hra)) hret
  have hmf_E : sf.mem = sE.mem := hmf.trans hmf0
  have rinit := ((r1.thenDo r2).thenDo r3).thenDo r4
  refine ⟨sf, (((GuardedRunsLe.of_exact rinit).thenDo rE).thenDo (GuardedRunsLe.of_exact (rf0.thenDo rret))).mono (by omega) (by omega),
    hpcf,
    fun ad had hdisj' => by
      have : rdW sf ad = rdW sE ad := by unfold rdW MachineState.getMem; rw [hmf_E]
      rw [this, hmE ad had hdisj']; unfold rdW MachineState.getMem; rw [hmu4],
    fun r hr => (hrf r).trans ((hrf0 r).trans (hcsE r hr)),
    fun c hc => by unfold rdW MachineState.getMem at *; rw [hmf_E]; exact hoE c hc⟩

/-- Relocatable `B' → OFF_B_ORIG` copier (`15` instrs, leaf): copies `4 * m * k` words from
`sb + OFF_PB0` to `sb + OFF_B_ORIG`. Args: `x10 = sb`, `x11 = m`, `x12 = k`, `x1 = pcAt ret`. Preserves ALL `IsCalleeSaved`. -/
def fpCopyBOrigCode : List Instruction :=
  [ .base (.LUI  .x5  (BitVec.ofNat 20 0x001))                     -- 0: OFF_PB0
  , .base (.ADD  .x5  .x10 .x5)                                    -- 1: src = sb + OFF_PB0
  , .base (.LUI  .x6  (BitVec.ofNat 20 0x030))                     -- 2: OFF_B_ORIG
  , .base (.ADD  .x6  .x10 .x6)                                    -- 3: dst = sb + OFF_B_ORIG
  , .base (.MUL  .x7  .x11 .x12)                                   -- 4: m * k
  , .base (.SLLI .x7  .x7  (2 : BitVec 6))                         -- 5: total = 4 * m * k words
  , .base (.ADDI .x28 .x0  (0 : BitVec 12))                        -- 6: w = 0
  , .base (.BGEU .x28 .x7  (relBranchOff 7 14))                    -- 7: if w >= total goto 14
  , .base (.LD   .x29 .x5  (0 : BitVec 12))                        -- 8: val
  , .base (.SD   .x6  .x29 (0 : BitVec 12))                        -- 9: dst[w] = val
  , .base (.ADDI .x5  .x5  (8 : BitVec 12))                        -- 10: src += 8
  , .base (.ADDI .x6  .x6  (8 : BitVec 12))                        -- 11: dst += 8
  , .base (.ADDI .x28 .x28 (1 : BitVec 12))                        -- 12: w += 1
  , .base (.JAL  .x0  (relJalOff 13 7))                            -- 13: goto 7
  , .base (.JALR .x0  .x1  (0 : BitVec 12))                        -- 14: ret
  ]

theorem fpCopyBOrigCode_length : fpCopyBOrigCode.length = 15 := rfl

/-- **Verified Specification of `fpCopyBOrigCode` (`15` instrs):** -/
theorem fpCopyBOrig_spec {regions : MemoryRegions} {image : Image}
    {base sb m k ret : Nat} {s0 : State}
    (hslice : SliceAt image base fpCopyBOrigCode)
    (mem : Step0Mem regions image sb) (hm65 : m ≤ 65) (hk65 : k ≤ 65)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 m)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 k) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (32 * m * k + 15) (32 * m * k + 15) ∧
      sf.pc = pcAt ret ∧
      MemOnlyIn s0 sf (sb + OFF_B_ORIG) (sb + OFF_B_ORIG + 32 * (m * k)) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      (∀ r < m, ∀ c < k, getS sf (bOrigAddr sb k r c) 4 = getS s0 (bEntryAddr sb k r c) 4) := by
  have hsb := mem.hsb_lt
  have hmk : m * k ≤ 65 * 65 := Nat.mul_le_mul hm65 hk65
  have hsrc : BufOk regions image (sb + OFF_PB0) (4 * (m * k)) false :=
    (mem.sub_bufOk (by unfold OFF_PB0; omega) (by unfold OFF_PB0 REGION_AB_BYTES; omega)).toRead
  have hdst : BufOk regions image (sb + OFF_B_ORIG) (4 * (m * k)) true :=
    mem.sub_bufOk (by unfold OFF_B_ORIG; omega) (by unfold OFF_B_ORIG REGION_AB_BYTES; omega)
  have hfl : ∀ t < 15, t < fpCopyBOrigCode.length := fun t ht => ht
  obtain ⟨u1, r1, hp1, hm1, h5_1, hr1⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 0) (hfl 0 (by decide)) hpc) hpc (by decide)
  obtain ⟨u2, r2, hp2, hm2, h5_2, hr2⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 1) (hfl 1 (by decide)) hp1) hp1 (by decide)
  obtain ⟨u3, r3, hp3, hm3, h6_3, hr3⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 2) (hfl 2 (by decide)) hp2) hp2 (by decide)
  obtain ⟨u4, r4, hp4, hm4, h6_4, hr4⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 3) (hfl 3 (by decide)) hp3) hp3 (by decide)
  obtain ⟨u5, r5, hp5, hm5, h7_5, hr5⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 4) (hfl 4 (by decide)) hp4) hp4 (by decide)
  obtain ⟨u6, r6, hp6, hm6, h7_6, hr6⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 5) (hfl 5 (by decide)) hp5) hp5 (by decide)
  obtain ⟨u7, r7, hp7, hm7, h28_7, hr7⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 6) (hfl 6 (by decide)) hp6) hp6 (by decide)
  have hmu7 : u7.mem = s0.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
  have hcs7 : ∀ r, IsCalleeSaved r → u7.getReg r = s0.getReg r := fun r hr =>
    (hr7 r (s0s_cs_ne_tmp hr).2.2.2.2.2.2.2.1).trans ((hr6 r (s0s_cs_ne_tmp hr).2.2.1).trans ((hr5 r (s0s_cs_ne_tmp hr).2.2.1).trans
      ((hr4 r (s0s_cs_ne_tmp hr).2.1).trans ((hr3 r (s0s_cs_ne_tmp hr).2.1).trans ((hr2 r (s0s_cs_ne_tmp hr).1).trans (hr1 r (s0s_cs_ne_tmp hr).1))))))
  have h5_7 : u7.getReg .x5 = BitVec.ofNat 64 (sb + OFF_PB0) := by
    rw [hr7 .x5 (by decide), hr6 .x5 (by decide), hr5 .x5 (by decide), hr4 .x5 (by decide), hr3 .x5 (by decide),
        h5_2, hr1 .x10 (by decide), hx10, h5_1, s0s_lui_001, bv64_add]
  have h6_7 : u7.getReg .x6 = BitVec.ofNat 64 (sb + OFF_B_ORIG) := by
    rw [hr7 .x6 (by decide), hr6 .x6 (by decide), hr5 .x6 (by decide), h6_4, hr3 .x10 (by decide), hr2 .x10 (by decide), hr1 .x10 (by decide), hx10, h6_3, s0s_lui_030, bv64_add]
  have h7_7 : u7.getReg .x7 = BitVec.ofNat 64 (4 * (m * k)) := by
    rw [hr7 .x7 (by decide), h7_6, h7_5, hr4 .x11 (by decide), hr3 .x11 (by decide), hr2 .x11 (by decide), hr1 .x11 (by decide), hx11,
        hr4 .x12 (by decide), hr3 .x12 (by decide), hr2 .x12 (by decide), hr1 .x12 (by decide), hx12, bv64_mul]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), Nat.shiftLeft_eq]
    rw [show (2 : BitVec 6).toNat = 2 by decide, show 2 ^ 2 = 4 by decide, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have hloop : ∀ w ≤ 4 * (m * k), ∃ st : State, GuardedRunsLe regions image u7 st (8 * w) (8 * w) ∧
      st.pc = pcAt (base + 7) ∧
      st.getReg .x5 = BitVec.ofNat 64 (sb + OFF_PB0 + 8 * w) ∧
      st.getReg .x6 = BitVec.ofNat 64 (sb + OFF_B_ORIG + 8 * w) ∧
      st.getReg .x7 = BitVec.ofNat 64 (4 * (m * k)) ∧ st.getReg .x28 = BitVec.ofNat 64 w ∧
      (∀ r, IsCalleeSaved r → st.getReg r = s0.getReg r) ∧
      MemOnlyIn u7 st (sb + OFF_B_ORIG) (sb + OFF_B_ORIG + 8 * w) ∧
      (∀ w' < w, rdW st (sb + OFF_B_ORIG + 8 * w') = rdW s0 (sb + OFF_PB0 + 8 * w')) := by
    intro w
    induction w with
    | zero =>
      intro _; refine ⟨u7, GuardedRunsLe.zero _ _ _, hp7, by rw [Nat.mul_zero, Nat.add_zero]; exact h5_7,
        by rw [Nat.mul_zero, Nat.add_zero]; exact h6_7, h7_7, by rw [h28_7]; decide, hcs7, MemOnlyIn.refl _ _ _,
        fun _ hw => absurd hw (Nat.not_lt_zero _)⟩
    | succ w ih =>
      intro hwk
      obtain ⟨st, rt, hpt, h5t, h6t, h7t, h28t, hcst, hmt, hwt⟩ := ih (by omega)
      obtain ⟨b0, rb0, hpb0, hmb0, hrb0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 7) (hfl 7 (by decide)) hpt) hpt
        (by rw [h28t, h7t, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
      obtain ⟨b1, rb1, hpb1, hmb1, h29_1, hrb1⟩ := step_ld_buf_ex (regions := regions) (i := w)
        (fetch_of_slice hslice (k := 8) (hfl 8 (by decide)) hpb0) hpb0 hsrc (by omega)
        (by rw [hrb0 .x5, h5t, sext12_zero, BitVec.add_zero]) (by decide)
      obtain ⟨b2, rb2, hpb2, hw2, hf2, hrb2⟩ := step_sd_buf_ex (regions := regions) (i := w)
        (fetch_of_slice hslice (k := 9) (hfl 9 (by decide)) hpb1) hpb1 hdst (by omega)
        (by rw [hrb1 .x6 (by decide), hrb0 .x6, h6t, sext12_zero, BitVec.add_zero])
      obtain ⟨b3, rb3, hpb3, hmb3, h5_3, hrb3⟩ := step_addi_nat_ex (regions := regions) (off := 8)
        (fetch_of_slice hslice (k := 10) (hfl 10 (by decide)) hpb2) hpb2 (by decide)
        (by rw [hrb2 .x5, hrb1 .x5 (by decide), hrb0 .x5, h5t]) (by decide)
      obtain ⟨b4, rb4, hpb4, hmb4, h6_4', hrb4⟩ := step_addi_nat_ex (regions := regions) (off := 8)
        (fetch_of_slice hslice (k := 11) (hfl 11 (by decide)) hpb3) hpb3 (by decide)
        (by rw [hrb3 .x6 (by decide), hrb2 .x6, hrb1 .x6 (by decide), hrb0 .x6, h6t]) (by decide)
      obtain ⟨b5, rb5, hpb5, hmb5, h28_5, hrb5⟩ := step_addi_nat_ex (regions := regions) (off := 1)
        (fetch_of_slice hslice (k := 12) (hfl 12 (by decide)) hpb4) hpb4 (by decide)
        (by rw [hrb4 .x28 (by decide), hrb3 .x28 (by decide), hrb2 .x28, hrb1 .x28 (by decide), hrb0 .x28, h28t]) (by decide)
      obtain ⟨b6, rb6, hpb6, hmb6, hrb6⟩ := step_j_ex (regions := regions)
        (fetch_of_slice hslice (k := 13) (hfl 13 (by decide)) hpb5) hpb5 (s8m_pcAt_jl base (fromIdx := 13) (toIdx := 7) (by decide) (by decide))
      have hmb6_2 : b6.mem = b2.mem := hmb6.trans (hmb5.trans (hmb4.trans hmb3))
      have rstep := (((((rb0.thenDo rb1).thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6
      refine ⟨b6, (rt.thenDo (GuardedRunsLe.of_exact rstep)).mono (by omega) (by omega), hpb6,
        by rw [hrb6 .x5, hrb5 .x5 (by decide), hrb4 .x5 (by decide), h5_3]; congr 1,
        by rw [hrb6 .x6, hrb5 .x6 (by decide), h6_4']; congr 1,
        (hrb6 .x7).trans ((hrb5 .x7 (by decide)).trans ((hrb4 .x7 (by decide)).trans ((hrb3 .x7 (by decide)).trans ((hrb2 .x7).trans ((hrb1 .x7 (by decide)).trans ((hrb0 .x7).trans h7t)))))),
        (hrb6 .x28).trans h28_5,
        fun r hr => (hrb6 r).trans ((hrb5 r (s0s_cs_ne_tmp hr).2.2.2.2.2.2.2.1).trans ((hrb4 r (s0s_cs_ne_tmp hr).2.1).trans ((hrb3 r (s0s_cs_ne_tmp hr).1).trans ((hrb2 r).trans ((hrb1 r (s0s_cs_ne_tmp hr).2.2.2.2.2.2.2.2.1).trans ((hrb0 r).trans (hcst r hr))))))),
        fun ad had hdisj' => by
          have : rdW b6 ad = rdW b2 ad := by unfold rdW MachineState.getMem; rw [hmb6_2]
          rw [this, hf2 ad had (by omega)]
          have : rdW b1 ad = rdW st ad := by unfold rdW MachineState.getMem; rw [hmb1, hmb0]
          rw [this, hmt ad had (by omega)],
        fun w' hw' => if heq : w' = w then by
          subst heq
          have : rdW b6 (sb + OFF_B_ORIG + 8 * w') = rdW b2 (sb + OFF_B_ORIG + 8 * w') := by unfold rdW MachineState.getMem; rw [hmb6_2]
          rw [this, hw2, h29_1]
          have : rdW b0 (sb + OFF_PB0 + 8 * w') = rdW st (sb + OFF_PB0 + 8 * w') := by unfold rdW MachineState.getMem; rw [hmb0]
          rw [this, hmt _ (by unfold OFF_PB0; omega) (by unfold OFF_PB0 OFF_B_ORIG; omega)]
          unfold rdW MachineState.getMem; rw [hmu7]
        else by
          have : rdW b6 (sb + OFF_B_ORIG + 8 * w') = rdW b2 (sb + OFF_B_ORIG + 8 * w') := by unfold rdW MachineState.getMem; rw [hmb6_2]
          rw [this, hf2 _ (by unfold OFF_B_ORIG; omega) (by omega)]
          have : rdW b1 (sb + OFF_B_ORIG + 8 * w') = rdW st (sb + OFF_B_ORIG + 8 * w') := by unfold rdW MachineState.getMem; rw [hmb1, hmb0]
          rw [this]; exact hwt w' (by omega)⟩
  obtain ⟨sE, rE, hpE, _, _, h7E, h28E, hcsE, hmE, hwE⟩ := hloop (4 * (m * k)) le_rfl
  obtain ⟨f0, rf0, hpf0, hmf0, hrf0⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 7) (hfl 7 (by decide)) hpE) hpE (by rw [h28E, h7E]) (s8m_pcAt_br base (fromIdx := 7) (toIdx := 14) (by decide) (by decide))
  obtain ⟨sf, rret, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 14) (hfl 14 (by decide)) hpf0) hpf0
    ((hrf0 .x1).trans ((hcsE .x1 (by decide)).trans hra)) hret
  have hmf_E : sf.mem = sE.mem := hmf.trans hmf0
  have rinit := (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7
  have hcy_s : 7 + 8 * (4 * (m * k)) + 2 ≤ 32 * m * k + 15 := by
    rw [← Nat.mul_assoc, show 8 * 4 = 32 by decide, ← Nat.mul_assoc]; omega
  have hcy_c : 8 + 8 * (4 * (m * k)) + 2 ≤ 32 * m * k + 15 := by
    rw [← Nat.mul_assoc, show 8 * 4 = 32 by decide, ← Nat.mul_assoc]; omega
  refine ⟨sf, (((GuardedRunsLe.of_exact rinit).thenDo rE).thenDo (GuardedRunsLe.of_exact (rf0.thenDo rret))).mono hcy_s hcy_c,
    hpcf,
    fun ad had hdisj' => by
      have : rdW sf ad = rdW sE ad := by unfold rdW MachineState.getMem; rw [hmf_E]
      rw [this, hmE ad had (by omega)]; unfold rdW MachineState.getMem; rw [hmu7],
    fun r hr => (hrf r).trans ((hrf0 r).trans (hcsE r hr)),
    fun r hr c hc => getS_congr_ptr fun w hw => by
      have hidx : 4 * (r * k + c) + w < 4 * (m * k) := by have : r * k + c < m * k := (by nlinarith); omega
      have h1 : rdW sf (bOrigAddr sb k r c + 8 * w) = rdW sE (sb + OFF_B_ORIG + 8 * (4 * (r * k + c) + w)) := by
        unfold rdW MachineState.getMem bOrigAddr; rw [hmf_E]; congr 2; omega
      rw [h1, hwE _ hidx]; unfold bEntryAddr; congr 1; rw [Nat.mul_add, ← Nat.mul_assoc]; omega⟩

-- =====================================================================
-- Section 3: `fpPrefixDropCode` (46 instrs)
-- =====================================================================

/-- Relocatable `B9` fixed-point `log2_fp` prefix-drop checker (`46` instrs, save frame `[512..576)`):
computes `S_pref = ∑_{i=0}^{j} log2Fp32(D[i])` and `S_full = ∑_{i=0}^{m-1} log2Fp32(D[i])`,
returning `x10 = 1#64` iff `m * S_pref + 4 * m * (j + 1) ≤ (j + 1) * S_full` (DROP), else `0#64`.
Args: `x10 = sb`, `x11 = m`, `x12 = j` (`0 ≤ j < m`), `x1 = pcAt ret`. Preserves ALL `IsCalleeSaved`. -/
def fpPrefixDropCode (myBase bLog2 : Nat) : List Instruction :=
  s8Pro6 512 ++
  [ .base (.ADDI .x21 .x21 (1 : BitVec 12))                        -- 14: x21 = j + 1
  , .base (.ADDI .x22 .x0  (0 : BitVec 12))                        -- 15: x22 = S_full = 0
  , .base (.ADDI .x23 .x0  (0 : BitVec 12))                        -- 16: x23 = i = 0
  , .base (.BGEU .x23 .x20 (relBranchOff 17 30))                   -- 17: if i >= m goto 30
  , .base (.ADDI .x5  .x0  (112 : BitVec 12))                      -- 18: 112
  , .base (.MUL  .x5  .x23 .x5)                                    -- 19: 112 * i
  , .base (.LUI  .x10 (BitVec.ofNat 20 0x053))                     -- 20: OFF_D
  , .base (.ADD  .x10 .x19 .x10)                                   -- 21: sb + OFF_D
  , .base (.ADD  .x10 .x10 .x5)                                    -- 22: dEntryAddr sb i
  , .base (.ADDI .x11 .x0  (14 : BitVec 12))                       -- 23: L = 14
  , .base (.JAL  .x1  (relJalOff (myBase + 24) bLog2))             -- 24: biLog2Fp
  , .base (.ADD  .x22 .x22 .x10)                                   -- 25: S_full += log2
  , .base (.ADDI .x23 .x23 (1 : BitVec 12))                        -- 26: i += 1
  , .base (.BNE  .x23 .x21 (relBranchOff 27 17))                   -- 27: if i != j+1 goto 17
  , .base (.SD   .x18 .x22 (568 : BitVec 12))                      -- 28: save S_pref at stk+568
  , .base (.JAL  .x0  (relJalOff 29 17))                           -- 29: goto 17
  -- Post-loop (30..37)
  , .base (.LD   .x5  .x18 (568 : BitVec 12))                      -- 30: S_pref
  , .base (.MUL  .x6  .x20 .x5)                                    -- 31: m * S_pref
  , .base (.MUL  .x7  .x20 .x21)                                   -- 32: m * (j + 1)
  , .base (.SLLI .x7  .x7  (2 : BitVec 6))                         -- 33: 4 * m * (j + 1)
  , .base (.ADD  .x6  .x6  .x7)                                    -- 34: lhs = m * S_pref + 4 * m * (j + 1)
  , .base (.MUL  .x7  .x21 .x22)                                   -- 35: rhs = (j + 1) * S_full
  , .base (.SLTU .x10 .x7  .x6)                                    -- 36: 1 iff rhs < lhs (no drop)
  , .base (.XORI .x10 .x10 (1 : BitVec 12))                        -- 37: 1 iff lhs <= rhs (DROP!)
  ] ++ s8Epi6 512

theorem fpPrefixDropCode_length (myBase bLog2 : Nat) :
    (fpPrefixDropCode myBase bLog2).length = 46 := rfl

/-- Helper: `log2Fp32 (getU s ptr 14) < 896 * 2^32`. -/
private theorem log2Fp32_14_lt {s : State} {ptr : Nat} :
    log2Fp32 (getU s ptr 14) < 896 * 2 ^ 32 := by
  have hx : getU s ptr 14 < 2 ^ 896 := by
    have := getU_lt s ptr 14; rwa [show 64 * 14 = 896 by decide] at this
  unfold log2Fp32
  have he : Nat.log2 (getU s ptr 14) < 896 := by
    by_cases h0 : getU s ptr 14 = 0
    · rw [h0]; decide
    · exact (Nat.log2_lt h0).mpr hx
  have hf : ∀ k m acc, acc < 2 ^ (32 - k) → k ≤ 32 → log2FracIter k m acc < 2 ^ 32 := by
    intro k; induction k with
    | zero => intro m acc h _; simpa only [log2FracIter, Nat.sub_zero] using h
    | succ k ih =>
      intro m acc h hk; unfold log2FracIter; dsimp only
      have hp : 2 ^ (32 - k) = 2 * 2 ^ (32 - (k + 1)) := by
        rw [show 32 - k = (32 - (k + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      split_ifs <;> exact ih _ _ (by omega) (by omega)
  have hf32 := hf 32 (if 63 ≤ Nat.log2 (getU s ptr 14) then getU s ptr 14 / 2 ^ (Nat.log2 (getU s ptr 14) - 63) else getU s ptr 14 * 2 ^ (63 - Nat.log2 (getU s ptr 14))) 0 (by decide) le_rfl
  dsimp only; omega

/-- **Verified Specification of `fpPrefixDropCode` (`46` instrs):** -/
theorem fpPrefixDrop_spec {regions : MemoryRegions} {image : Image}
    {myBase bLog2 sb m j ret : Nat} {s0 : State}
    (hslice : SliceAt image myBase (fpPrefixDropCode myBase bLog2))
    (hLog2 : SliceAt image bLog2 biLog2FpCode)
    (hmy : myBase + 46 < 2 ^ 17) (hbLog2 : bLog2 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hm65 : m ≤ 65) (hj : j < m)
    (hD_pos : ∀ i < m, 0 < getU s0 (dEntryAddr sb i) 14)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 m)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 j) :
    let S_pref := ∑ i ∈ Finset.range (j + 1), log2Fp32 (getU s0 (dEntryAddr sb i) 14)
    let S_full := ∑ i ∈ Finset.range m, log2Fp32 (getU s0 (dEntryAddr sb i) 14)
    ∃ sf : State, GuardedRunsLe regions image s0 sf (m * 850 + 50) (m * 850 + 50) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (fun a => InRange a (sb + OFF_S0_STK + 512) (sb + OFF_S0_STK + 576)) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      sf.getReg .x10 = if m * S_pref + 4 * m * (j + 1) ≤ (j + 1) * S_full then 1#64 else 0#64 := by
  intro S_pref S_full
  have hsb := mem.hsb_lt
  have hfl : ∀ t < 46, t < (fpPrefixDropCode myBase bLog2).length := fun t ht => by rw [fpPrefixDropCode_length]; exact ht
  have hsl_pro : SliceAt image myBase (s8Pro6 512) := hslice.of_subslice_eq (off := 0) (by rw [fpPrefixDropCode_length]; decide) rfl
  have hsl_epi : SliceAt image (myBase + 38) (s8Epi6 512) := hslice.of_subslice_eq (off := 38) (by rw [fpPrefixDropCode_length]; decide) rfl
  have hsp_buf : BufOk regions image (sb + OFF_S0_STK + 568) 1 true := by
    have h := mem.sub_bufOk (byteOff := OFF_S0_STK + 568) (words := 1) (by unfold OFF_S0_STK; omega) (by unfold OFF_S0_STK REGION_AB_BYTES; omega)
    rwa [← Nat.add_assoc] at h
  obtain ⟨s1, r1, hp1, hm1, h18_1, h19_1, h20_1, h21_1, _, hcs1, hsave1⟩ :=
    s8Pro6_spec hsl_pro mem (by decide) (by decide) hpc hra hx10 hx11 hx12
      (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (s0.getReg .x13).isLt]))
  obtain ⟨u1, ru1, hpu1, hmu1, h21_u1, hru1⟩ := step_addi_nat_ex (regions := regions) (off := 1)
    (fetch_of_slice hslice (k := 14) (hfl 14 (by decide)) hp1) hp1 (by decide) h21_1 (by decide)
  obtain ⟨u2, ru2, hpu2, hmu2, h22_u2, hru2⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 15) (hfl 15 (by decide)) hpu1) hpu1 (by decide)
  obtain ⟨u3, ru3, hpu3, hmu3, h23_u3, hru3⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 16) (hfl 16 (by decide)) hpu2) hpu2 (by decide)
  have hmu3_1 : u3.mem = s1.mem := hmu3.trans (hmu2.trans hmu1)
  have hsum_bd : ∀ n ≤ m, ∑ i ∈ Finset.range n, log2Fp32 (getU s0 (dEntryAddr sb i) 14) < 65 * (896 * 2 ^ 32) := fun n hn => by
    have hle : ∑ i ∈ Finset.range n, log2Fp32 (getU s0 (dEntryAddr sb i) 14) ≤
        ∑ _i ∈ Finset.range n, (896 * 2 ^ 32 - 1) :=
      Finset.sum_le_sum fun i _ => by have := log2Fp32_14_lt (s := s0) (ptr := dEntryAddr sb i); omega
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
    have : n * (896 * 2 ^ 32 - 1) ≤ 65 * (896 * 2 ^ 32 - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hloop : ∀ n ≤ m, ∃ st : State, GuardedRunsLe regions image u3 st (n * 850) (n * 850) ∧
      st.pc = pcAt (myBase + 17) ∧
      st.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK) ∧ st.getReg .x19 = BitVec.ofNat 64 sb ∧
      st.getReg .x20 = BitVec.ofNat 64 m ∧ st.getReg .x21 = BitVec.ofNat 64 (j + 1) ∧
      st.getReg .x22 = BitVec.ofNat 64 (∑ i ∈ Finset.range n, log2Fp32 (getU s0 (dEntryAddr sb i) 14)) ∧
      st.getReg .x23 = BitVec.ofNat 64 n ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → st.getReg r = s0.getReg r) ∧
      MemExcept u3 st (fun a => a = sb + OFF_S0_STK + 568) ∧
      (j + 1 ≤ n → rdW st (sb + OFF_S0_STK + 568) = BitVec.ofNat 64 S_pref) := by
    intro n
    induction n with
    | zero =>
      intro _; refine ⟨u3, GuardedRunsLe.zero _ _ _, hpu3,
        (hru3 .x18 (by decide)).trans ((hru2 .x18 (by decide)).trans ((hru1 .x18 (by decide)).trans h18_1)),
        (hru3 .x19 (by decide)).trans ((hru2 .x19 (by decide)).trans ((hru1 .x19 (by decide)).trans h19_1)),
        (hru3 .x20 (by decide)).trans ((hru2 .x20 (by decide)).trans ((hru1 .x20 (by decide)).trans h20_1)),
        (hru3 .x21 (by decide)).trans ((hru2 .x21 (by decide)).trans h21_u1),
        by rw [Finset.range_zero, Finset.sum_empty, hru3 .x22 (by decide), h22_u2]; decide,
        by rw [h23_u3]; decide,
        fun r hr h1 h18 h19 h20 h21 h22 h23 => (hru3 r h23).trans ((hru2 r h22).trans ((hru1 r h21).trans (hcs1 r hr h1 h18 h19 h20 h21 h22 h23))),
        MemExcept.refl _ _, fun h => by omega⟩
    | succ n ih =>
      intro hnm
      obtain ⟨st, rt, hpt, h18t, h19t, h20t, h21t, h22t, h23t, hcst, hmt, hspt⟩ := ih (by omega)
      obtain ⟨a0, ra0, hpa0, hma0, hra0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 17) (hfl 17 (by decide)) hpt) hpt
        (by rw [h23t, h20t, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
      obtain ⟨a1, ra1, hpa1, hma1, h5_1, hra1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 18) (hfl 18 (by decide)) hpa0) hpa0 (by decide)
      obtain ⟨a2, ra2, hpa2, hma2, h5_2, hra2⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 19) (hfl 19 (by decide)) hpa1) hpa1 (by decide)
      obtain ⟨a3, ra3, hpa3, hma3, h10_3, hra3⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 20) (hfl 20 (by decide)) hpa2) hpa2 (by decide)
      obtain ⟨a4, ra4, hpa4, hma4, h10_4, hra4⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 21) (hfl 21 (by decide)) hpa3) hpa3 (by decide)
      obtain ⟨a5, ra5, hpa5, hma5, h10_5, hra5⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 22) (hfl 22 (by decide)) hpa4) hpa4 (by decide)
      obtain ⟨a6, ra6, hpa6, hma6, h11_6, hra6⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 23) (hfl 23 (by decide)) hpa5) hpa5 (by decide)
      obtain ⟨a7, ra7, hpa7, hma7, h1_7, hra7⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 24) (hfl 24 (by decide)) hpa6) hpa6
        (pcAt_jl_small (by omega) (by omega)) (by decide)
      have hma7_t : a7.mem = st.mem := hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans hma0))))))
      have hcs_a7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a7.getReg r = st.getReg r := fun r hr h1 =>
        (hra7 r h1).trans ((hra6 r (s8m_cs_ne hr).2.2.1).trans ((hra5 r (s8m_cs_ne hr).2.1).trans ((hra4 r (s8m_cs_ne hr).2.1).trans
          ((hra3 r (s8m_cs_ne hr).2.1).trans ((hra2 r (s8m_cs_ne hr).1).trans ((hra1 r (s8m_cs_ne hr).1).trans (hra0 r)))))))
      have hD_a7 : getU a7 (dEntryAddr sb n) 14 = getU s0 (dEntryAddr sb n) 14 := getU_congr fun w hw => by
        have : rdW a7 (dEntryAddr sb n + 8 * w) = rdW st (dEntryAddr sb n + 8 * w) := by unfold rdW MachineState.getMem; rw [hma7_t]
        rw [this, hmt.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by unfold dEntryAddr OFF_D OFF_S0_STK; omega)]
        have : rdW u3 (dEntryAddr sb n + 8 * w) = rdW s1 (dEntryAddr sb n + 8 * w) := by unfold rdW MachineState.getMem; rw [hmu3_1]
        rw [this, hm1.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by unfold InRange dEntryAddr OFF_D OFF_S0_STK; omega)]
      have hx10_a7 : a7.getReg .x10 = BitVec.ofNat 64 (dEntryAddr sb n) := by
        have h5_eq : a2.getReg .x5 = BitVec.ofNat 64 (112 * n) := by
          rw [h5_2, hra1 .x23 (by decide), hra0 .x23, h23t, h5_1, show signExtend12 (112 : BitVec 12) = BitVec.ofNat 64 112 by decide, bv64_mul, Nat.mul_comm]
        rw [hra7 .x10 (by decide), hra6 .x10 (by decide), h10_5, h10_4, hra3 .x19 (by decide), hra2 .x19 (by decide),
            hra1 .x19 (by decide), hra0 .x19, h19t, h10_3, s0s_lui_053, bv64_add, hra4 .x5 (by decide), hra3 .x5 (by decide),
            h5_eq, bv64_add]
      obtain ⟨sL, rL, hpL, hmL, h10L, hcsL⟩ := biLog2Fp_spec (ret := myBase + 25) hLog2 (mem.dEntry_ok (j := n) (by omega)).toRead
        (by decide) (by decide) (hD_a7.symm ▸ hD_pos n (by omega)) (ret_lt_pow64_of_small (by omega)) hpa7
        h1_7 hx10_a7 (by rw [hra7 .x11 (by decide), h11_6]; decide)
      rw [hD_a7] at h10L
      have hcsL' : ∀ r, IsCalleeSaved r → r ≠ .x1 → sL.getReg r = st.getReg r := fun r hr h1 => (hcsL r hr).trans (hcs_a7 r hr h1)
      obtain ⟨b1, rb1, hpb1, hmb1, h22_b1, hrb1⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 25) (hfl 25 (by decide)) hpL) hpL (by decide)
      obtain ⟨b2, rb2, hpb2, hmb2, h23_b2, hrb2⟩ := step_addi_nat_ex (regions := regions) (off := 1)
        (fetch_of_slice hslice (k := 26) (hfl 26 (by decide)) hpb1) hpb1 (by decide)
        ((hrb1 .x23 (by decide)).trans ((hcsL' .x23 (by decide) (by decide)).trans h23t)) (by decide)
      have h22_b2 : b2.getReg .x22 = BitVec.ofNat 64 (∑ i ∈ Finset.range (n + 1), log2Fp32 (getU s0 (dEntryAddr sb i) 14)) := by
        rw [hrb2 .x22 (by decide), h22_b1, hcsL' .x22 (by decide) (by decide), h22t, h10L, bv64_add, Finset.sum_range_succ]
      have h21_b2 : b2.getReg .x21 = BitVec.ofNat 64 (j + 1) := (hrb2 .x21 (by decide)).trans ((hrb1 .x21 (by decide)).trans ((hcsL' .x21 (by decide) (by decide)).trans h21t))
      have hmb2_t : b2.mem = st.mem := hmb2.trans (hmb1.trans (hmL.trans hma7_t))
      have rpre := ((((((ra0.thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7
      by_cases heq : n + 1 = j + 1
      · obtain ⟨c0, rc0, hpc0, hmc0, hrc0⟩ := step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 27) (hfl 27 (by decide)) hpb2) hpb2
          (by rw [h23_b2, h21_b2, heq])
        obtain ⟨c1, rc1, hpc1, hwc1, hfc1, hrc1⟩ := step_sd_buf_ex (regions := regions) (i := 0)
          (fetch_of_slice hslice (k := 28) (hfl 28 (by decide)) hpc0) hpc0 hsp_buf (by decide)
          (by rw [hrc0 .x18, hrb2 .x18 (by decide), hrb1 .x18 (by decide), hcsL' .x18 (by decide) (by decide), h18t,
              show signExtend12 (568 : BitVec 12) = BitVec.ofNat 64 568 by decide, bv64_add, Nat.mul_zero, Nat.add_zero])
        obtain ⟨c2, rc2, hpc2, hmc2, hrc2⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 29) (hfl 29 (by decide)) hpc1) hpc1
          (s8m_pcAt_jl myBase (fromIdx := 29) (toIdx := 17) (by decide) (by decide))
        have rstep := (((GuardedRunsLe.of_exact rpre).thenDo rL).thenDo (GuardedRunsLe.of_exact ((((rb1.thenDo rb2).thenDo rc0).thenDo rc1).thenDo rc2)))
        refine ⟨c2, (rt.thenDo rstep).mono (by omega) (by omega), hpc2,
          (hrc2 .x18).trans ((hrc1 .x18).trans ((hrc0 .x18).trans ((hrb2 .x18 (by decide)).trans ((hrb1 .x18 (by decide)).trans ((hcsL' .x18 (by decide) (by decide)).trans h18t))))),
          (hrc2 .x19).trans ((hrc1 .x19).trans ((hrc0 .x19).trans ((hrb2 .x19 (by decide)).trans ((hrb1 .x19 (by decide)).trans ((hcsL' .x19 (by decide) (by decide)).trans h19t))))),
          (hrc2 .x20).trans ((hrc1 .x20).trans ((hrc0 .x20).trans ((hrb2 .x20 (by decide)).trans ((hrb1 .x20 (by decide)).trans ((hcsL' .x20 (by decide) (by decide)).trans h20t))))),
          (hrc2 .x21).trans ((hrc1 .x21).trans ((hrc0 .x21).trans h21_b2)),
          (hrc2 .x22).trans ((hrc1 .x22).trans ((hrc0 .x22).trans h22_b2)),
          (hrc2 .x23).trans ((hrc1 .x23).trans ((hrc0 .x23).trans h23_b2)),
          fun r hr h1 h18 h19 h20 h21 h22 h23 => (hrc2 r).trans ((hrc1 r).trans ((hrc0 r).trans ((hrb2 r h23).trans ((hrb1 r h22).trans ((hcsL' r hr h1).trans (hcst r hr h1 h18 h19 h20 h21 h22 h23)))))),
          fun ad had hn => by
            have : rdW c2 ad = rdW c1 ad := by unfold rdW MachineState.getMem; rw [hmc2]
            rw [this, hfc1 ad had (by omega)]
            have : rdW c0 ad = rdW st ad := by unfold rdW MachineState.getMem; rw [hmc0, hmb2_t]
            rw [this, hmt.rdW_eq had hn],
          fun _ => by
            have : rdW c2 (sb + OFF_S0_STK + 568) = rdW c1 (sb + OFF_S0_STK + 568 + 8 * 0) := by unfold rdW MachineState.getMem; rw [hmc2, Nat.mul_zero, Nat.add_zero]
            rw [this, hwc1, hrc0 .x22, h22_b2, heq]⟩
      · have hne : b2.getReg .x23 ≠ b2.getReg .x21 := by
          rw [h23_b2, h21_b2]; intro h
          have h1 := congrArg BitVec.toNat h; rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at h1; exact heq h1
        obtain ⟨c0, rc0, hpc0, hmc0, hrc0⟩ := step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 27) (hfl 27 (by decide)) hpb2) hpb2 hne (s8m_pcAt_br myBase (fromIdx := 27) (toIdx := 17) (by decide) (by decide))
        have rstep := (((GuardedRunsLe.of_exact rpre).thenDo rL).thenDo (GuardedRunsLe.of_exact ((rb1.thenDo rb2).thenDo rc0)))
        refine ⟨c0, (rt.thenDo rstep).mono (by omega) (by omega), hpc0,
          (hrc0 .x18).trans ((hrb2 .x18 (by decide)).trans ((hrb1 .x18 (by decide)).trans ((hcsL' .x18 (by decide) (by decide)).trans h18t))),
          (hrc0 .x19).trans ((hrb2 .x19 (by decide)).trans ((hrb1 .x19 (by decide)).trans ((hcsL' .x19 (by decide) (by decide)).trans h19t))),
          (hrc0 .x20).trans ((hrb2 .x20 (by decide)).trans ((hrb1 .x20 (by decide)).trans ((hcsL' .x20 (by decide) (by decide)).trans h20t))),
          (hrc0 .x21).trans h21_b2, (hrc0 .x22).trans h22_b2, (hrc0 .x23).trans h23_b2,
          fun r hr h1 h18 h19 h20 h21 h22 h23 => (hrc0 r).trans ((hrb2 r h23).trans ((hrb1 r h22).trans ((hcsL' r hr h1).trans (hcst r hr h1 h18 h19 h20 h21 h22 h23)))),
          fun ad had hn => by
            have : rdW c0 ad = rdW st ad := by unfold rdW MachineState.getMem; rw [hmc0, hmb2_t]
            rw [this, hmt.rdW_eq had hn],
          fun hge => by
            have : rdW c0 (sb + OFF_S0_STK + 568) = rdW st (sb + OFF_S0_STK + 568) := by unfold rdW MachineState.getMem; rw [hmc0, hmb2_t]
            rw [this]; exact hspt (by omega)⟩
  obtain ⟨sE, rloop, hpE, h18E, _, h20E, h21E, h22E, h23E, hcsE, hmE, hspE⟩ := hloop m le_rfl
  obtain ⟨d0, rd0, hpd0, hmd0, hrd0⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 17) (hfl 17 (by decide)) hpE) hpE (by rw [h23E, h20E]) (s8m_pcAt_br myBase (fromIdx := 17) (toIdx := 30) (by decide) (by decide))
  obtain ⟨d1, rd1, hpd1, hmd1, h5_1, hrd1⟩ := step_ld_buf_ex (regions := regions) (i := 0)
    (fetch_of_slice hslice (k := 30) (hfl 30 (by decide)) hpd0) hpd0 hsp_buf.toRead (by decide)
    (by rw [hrd0 .x18, h18E, show signExtend12 (568 : BitVec 12) = BitVec.ofNat 64 568 by decide, bv64_add, Nat.mul_zero, Nat.add_zero]) (by decide)
  obtain ⟨d2, rd2, hpd2, hmd2, h6_2, hrd2⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 31) (hfl 31 (by decide)) hpd1) hpd1 (by decide)
  obtain ⟨d3, rd3, hpd3, hmd3, h7_3, hrd3⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 32) (hfl 32 (by decide)) hpd2) hpd2 (by decide)
  obtain ⟨d4, rd4, hpd4, hmd4, h7_4, hrd4⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 33) (hfl 33 (by decide)) hpd3) hpd3 (by decide)
  obtain ⟨d5, rd5, hpd5, hmd5, h6_5, hrd5⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 34) (hfl 34 (by decide)) hpd4) hpd4 (by decide)
  obtain ⟨d6, rd6, hpd6, hmd6, h7_6, hrd6⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 35) (hfl 35 (by decide)) hpd5) hpd5 (by decide)
  obtain ⟨d7, rd7, hpd7, hmd7, h10_7, hrd7⟩ := step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 36) (hfl 36 (by decide)) hpd6) hpd6 (by decide)
  obtain ⟨d8, rd8, hpd8, hmd8, h10_8, hrd8⟩ := step_xori_ex (regions := regions) (fetch_of_slice hslice (k := 37) (hfl 37 (by decide)) hpd7) hpd7 (by decide)
  have hmd8_E : d8.mem = sE.mem := hmd8.trans (hmd7.trans (hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans (hmd1.trans hmd0)))))))
  have hSp_lt : S_pref < 65 * (896 * 2 ^ 32) := hsum_bd (j + 1) (by omega)
  have hSf_lt : S_full < 65 * (896 * 2 ^ 32) := hsum_bd m le_rfl
  have h5_Sp : d1.getReg .x5 = BitVec.ofNat 64 S_pref := by
    rw [h5_1]; have : rdW d0 (sb + OFF_S0_STK + 568 + 8 * 0) = rdW sE (sb + OFF_S0_STK + 568) := by unfold rdW MachineState.getMem; rw [hmd0, Nat.mul_zero, Nat.add_zero]
    rw [this]; exact hspE (by omega)
  have hmj : m * (j + 1) ≤ 65 * 65 := Nat.mul_le_mul hm65 (by omega)
  have h6_lhs : d6.getReg .x6 = BitVec.ofNat 64 (m * S_pref + 4 * m * (j + 1)) := by
    have h6_d2 : d2.getReg .x6 = BitVec.ofNat 64 (m * S_pref) := by
      rw [h6_2, hrd1 .x20 (by decide), hrd0 .x20, h20E, h5_Sp, bv64_mul]
    have h7_d4 : d4.getReg .x7 = BitVec.ofNat 64 (4 * m * (j + 1)) := by
      rw [h7_4, h7_3, hrd2 .x20 (by decide), hrd1 .x20 (by decide), hrd0 .x20, h20E,
          hrd2 .x21 (by decide), hrd1 .x21 (by decide), hrd0 .x21, h21E, bv64_mul]
      have h4mj : 4 * m * (j + 1) = 4 * (m * (j + 1)) := Nat.mul_assoc 4 m (j + 1)
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), Nat.shiftLeft_eq]
      rw [show (2 : BitVec 6).toNat = 2 by decide, show 2 ^ 2 = 4 by decide, Nat.mod_eq_of_lt (by omega)]; ring
    rw [hrd6 .x6 (by decide), h6_5, hrd4 .x6 (by decide), hrd3 .x6 (by decide), h6_d2, h7_d4, bv64_add]
  have h7_rhs : d6.getReg .x7 = BitVec.ofNat 64 ((j + 1) * S_full) := by
    rw [h7_6, hrd5 .x21 (by decide), hrd4 .x21 (by decide), hrd3 .x21 (by decide), hrd2 .x21 (by decide), hrd1 .x21 (by decide), hrd0 .x21, h21E,
        hrd5 .x22 (by decide), hrd4 .x22 (by decide), hrd3 .x22 (by decide), hrd2 .x22 (by decide), hrd1 .x22 (by decide), hrd0 .x22, h22E, bv64_mul]
  have h10_val : d8.getReg .x10 = if m * S_pref + 4 * m * (j + 1) ≤ (j + 1) * S_full then 1#64 else 0#64 := by
    have hlhs_lt : m * S_pref + 4 * m * (j + 1) < 2 ^ 64 := by
      have : m * S_pref ≤ 65 * (65 * (896 * 2 ^ 32)) := Nat.mul_le_mul hm65 (le_of_lt hSp_lt)
      have h4mj : 4 * m * (j + 1) = 4 * (m * (j + 1)) := Nat.mul_assoc 4 m (j + 1); omega
    have hrhs_lt : (j + 1) * S_full < 2 ^ 64 := by
      have : (j + 1) * S_full ≤ 65 * (65 * (896 * 2 ^ 32)) := Nat.mul_le_mul (by omega) (le_of_lt hSf_lt); omega
    rw [h10_8, h10_7, h6_lhs, h7_rhs, BitVec.ult, bv64_toNat_eq hlhs_lt, bv64_toNat_eq hrhs_lt]
    by_cases hle : m * S_pref + 4 * m * (j + 1) ≤ (j + 1) * S_full
    · rw [ite_eq_left hle, show decide ((j + 1) * S_full < m * S_pref + 4 * m * (j + 1)) = false by apply decide_eq_false; omega]; decide
    · rw [ite_eq_right hle, show decide ((j + 1) * S_full < m * S_pref + 4 * m * (j + 1)) = true by apply decide_eq_true; omega]; decide
  have hsave_d8 : ∀ i < 7, rdW d8 (sb + OFF_S0_STK + 512 + 8 * i) =
      match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                   | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22 | _ => s0.getReg .x23 := fun i hi => by
    have : rdW d8 (sb + OFF_S0_STK + 512 + 8 * i) = rdW sE (sb + OFF_S0_STK + 512 + 8 * i) := by unfold rdW MachineState.getMem; rw [hmd8_E]
    rw [this, hmE.rdW_eq (by unfold OFF_S0_STK; omega) (by omega)]
    have : rdW u3 (sb + OFF_S0_STK + 512 + 8 * i) = rdW s1 (sb + OFF_S0_STK + 512 + 8 * i) := by unfold rdW MachineState.getMem; rw [hmu3_1]
    rw [this]; exact hsave1 i hi
  have hcs_d8 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → d8.getReg r = s0.getReg r := fun r hr h1 h18 h19 h20 h21 h22 h23 =>
    (hrd8 r (s0s_cs_ne_tmp hr).2.2.2.1).trans ((hrd7 r (s0s_cs_ne_tmp hr).2.2.2.1).trans ((hrd6 r (s0s_cs_ne_tmp hr).2.2.1).trans
      ((hrd5 r (s0s_cs_ne_tmp hr).2.1).trans ((hrd4 r (s0s_cs_ne_tmp hr).2.2.1).trans ((hrd3 r (s0s_cs_ne_tmp hr).2.2.1).trans
        ((hrd2 r (s0s_cs_ne_tmp hr).2.1).trans ((hrd1 r (s0s_cs_ne_tmp hr).1).trans ((hrd0 r).trans (hcsE r hr h1 h18 h19 h20 h21 h22 h23)))))))))
  obtain ⟨sf, repi, hpcf, hmf, hcsf, h10_sf, _⟩ := s8Epi6_spec_ret2 hsl_epi mem (by decide) (by decide) hret hpd8
    ((hrd8 .x18 (by decide)).trans ((hrd7 .x18 (by decide)).trans ((hrd6 .x18 (by decide)).trans ((hrd5 .x18 (by decide)).trans ((hrd4 .x18 (by decide)).trans ((hrd3 .x18 (by decide)).trans ((hrd2 .x18 (by decide)).trans ((hrd1 .x18 (by decide)).trans ((hrd0 .x18).trans h18E)))))))))
    hsave_d8 hcs_d8 hra
  have rinit := ((r1.thenDo ru1).thenDo ru2).thenDo ru3
  have rpost := (((((((((rd0.thenDo rd1).thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6).thenDo rd7).thenDo rd8).thenDo repi)
  refine ⟨sf, (((GuardedRunsLe.of_exact rinit).thenDo rloop).thenDo (GuardedRunsLe.of_exact rpost)).mono (by omega) (by omega),
    hpcf,
    fun ad had hn => by
      have : rdW sf ad = rdW sE ad := by unfold rdW MachineState.getMem; rw [hmf, hmd8_E]
      rw [this, hmE.rdW_eq had (by unfold InRange at hn; omega)]
      have : rdW u3 ad = rdW s1 ad := by unfold rdW MachineState.getMem; rw [hmu3_1]
      rw [this, hm1.rdW_eq had (by unfold InRange at hn ⊢; omega)],
    hcsf, h10_sf.trans h10_val⟩

-- =====================================================================
-- Section 4: `detSqFp32` Math & `fpDetSqFp32Code` (59 instrs)
-- =====================================================================

/-- Fixed-point `uint128` determinant proxy `detSqFp32 m D ≈ |det(L')|^{2/m} · 2^{32}` computed from
14-limb `FPCholesky` diagonals `D[0..m-1]` (scale `2^{384}`), adding `+ 9` in `2^{-32}` log2 units
so `det2m * 2^32 < detSqFp32 + 1` ALWAYS holds (sound for `step1_rmin_gate_sound`!) while staying
within `(1 + 10^{-4})` of `det2m * 2^32`. -/
def detSqFp32 (m : Nat) (D : Nat → Nat) : Nat :=
  let S := ∑ i ∈ Finset.range m, log2Fp32 (D i)
  let adj := S / m + 9 - 384 * 2 ^ 32
  let E := adj / 2 ^ 32
  let F := adj % 2 ^ 32
  (exp2Frac32 F * 2 ^ E) / 2 ^ 31

private theorem exp2Frac32_ge_B63_s0s (F : Nat) : 2 ^ 63 ≤ exp2Frac32 F := by
  have hrt : ∀ j, 2 ^ 63 ≤ root2Pow j := by
    intro j; induction j with
    | zero => unfold root2Pow; decide
    | succ j ih => unfold root2Pow; exact Nat.le_sqrt.mpr (Nat.mul_le_mul_right (2 ^ 63) ih)
  have hl : ∀ k, 2 ^ 63 ≤ exp2Frac32Loop F k (2 ^ 63) := by
    intro k; induction k with
    | zero => exact le_rfl
    | succ k ih =>
      unfold exp2Frac32Loop; dsimp only; split_ifs
      · exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (Nat.mul_le_mul ih (hrt (k + 1)))
      · exact ih
  exact hl 30

private theorem exp2Frac32_lt_pow64_s0s {F : Nat} (hF : F < 2 ^ 32) : exp2Frac32 F < 2 ^ 64 := by
  have h1 := exp2Frac32_le_rpow F
  have hlt1 : (F : ℝ) / (2 : ℝ) ^ 32 < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast hF
  have h2 : (2 : ℝ) ^ ((F : ℝ) / (2 : ℝ) ^ 32) < 2 := by
    calc _ < (2 : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt1
      _ = 2 := Real.rpow_one 2
  have h3 : (exp2Frac32 F : ℝ) < 2 * (B63 : ℝ) := (div_lt_iff₀ B63_pos_R).mp (h1.trans_lt h2)
  have h64 : ((2 ^ 64 : Nat) : ℝ) = 2 * (B63 : ℝ) := by
    have := congrArg (Nat.cast (R := ℝ)) (show 2 ^ 64 = 2 * B63 by unfold B63; decide)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using this
  exact Nat.cast_lt.mp (h64.symm ▸ h3)

/-- Relocatable `det_sq_fp32` computer (`59` instrs, save frame `[512..568)`):
reads `D[0..m-1]` (`14`-limb `FPCholesky` diagonals at `OFF_D`), computes `detSqFp32 m D` into
`(lo, hi)`, stores `(lo, hi)` at `sb + 0..16` (`OFF_FP_HDR`), and returns `(x10 = lo, x11 = hi)`.
Args: `x10 = sb`, `x11 = m` (`1 ≤ m ≤ 65`), `x1 = pcAt ret`. Preserves ALL `IsCalleeSaved`. -/
def fpDetSqFp32Code (myBase bLog2 bExp2 : Nat) : List Instruction :=
  s8Pro6 512 ++
  [ .base (.ADDI .x22 .x0  (0 : BitVec 12))                        -- 14: S = 0
  , .base (.ADDI .x23 .x0  (0 : BitVec 12))                        -- 15: i = 0
  -- Loop (16..26): while i < m
  , .base (.BGEU .x23 .x20 (relBranchOff 16 27))                   -- 16: if i >= m goto 27
  , .base (.ADDI .x5  .x0  (112 : BitVec 12))                      -- 17: 112
  , .base (.MUL  .x5  .x23 .x5)                                    -- 18: 112 * i
  , .base (.LUI  .x10 (BitVec.ofNat 20 0x053))                     -- 19: OFF_D
  , .base (.ADD  .x10 .x19 .x10)                                   -- 20: sb + OFF_D
  , .base (.ADD  .x10 .x10 .x5)                                    -- 21: dEntryAddr sb i
  , .base (.ADDI .x11 .x0  (14 : BitVec 12))                       -- 22: L = 14
  , .base (.JAL  .x1  (relJalOff (myBase + 23) bLog2))             -- 23: biLog2Fp
  , .base (.ADD  .x22 .x22 .x10)                                   -- 24: S += log2
  , .base (.ADDI .x23 .x23 (1 : BitVec 12))                        -- 25: i += 1
  , .base (.JAL  .x0  (relJalOff 26 16))                           -- 26: goto 16
  -- Post-loop (27..37): avg, adj_hi, E, F, biExp2Frac32
  , .base (.DIVU .x5  .x22 .x20)                                   -- 27: avg = S / m
  , .base (.ADDI .x5  .x5  (9 : BitVec 12))                        -- 28: avg + 9
  , .base (.ADDI .x6  .x0  (384 : BitVec 12))                      -- 29: 384
  , .base (.SLLI .x6  .x6  (32 : BitVec 6))                        -- 30: 384 * 2^32
  , .base (.SUB  .x5  .x5  .x6)                                    -- 31: adj_hi = avg + 9 - 384*2^32
  , .base (.SRLI .x21 .x5  (32 : BitVec 6))                        -- 32: E = adj_hi >>> 32
  , .base (.SLLI .x10 .x5  (32 : BitVec 6))                        -- 33: F << 32
  , .base (.SRLI .x10 .x10 (32 : BitVec 6))                        -- 34: F = adj_hi % 2^32
  , .base (.LUI  .x11 (BitVec.ofNat 20 0x0B0))                     -- 35: OFF_DIVTMP
  , .base (.ADD  .x11 .x19 .x11)                                   -- 36: sb + OFF_DIVTMP
  , .base (.JAL  .x1  (relJalOff (myBase + 37) bExp2))             -- 37: biExp2Frac32 -> x10 = e64
  -- 128-bit shift of e64 by E - 31 (38..50)
  , .base (.ADDI .x5  .x0  (31 : BitVec 12))                       -- 38: 31
  , .base (.BLTU .x5  .x21 (relBranchOff 39 44))                   -- 39: if 31 < E goto 44
  , .base (.SUB  .x6  .x5  .x21)                                   -- 40: sh = 31 - E
  , .base (.SRL  .x10 .x10 .x6)                                    -- 41: lo = e64 >>> sh
  , .base (.ADDI .x11 .x0  (0 : BitVec 12))                        -- 42: hi = 0
  , .base (.JAL  .x0  (relJalOff 43 49))                           -- 43: goto 49
  , .base (.SUB  .x6  .x21 .x5)                                    -- 44: sh = E - 31 in [1, 63]
  , .base (.ADDI .x7  .x0  (64 : BitVec 12))                       -- 45: 64
  , .base (.SUB  .x7  .x7  .x6)                                    -- 46: 64 - sh in [1, 63]
  , .base (.SRL  .x11 .x10 .x7)                                    -- 47: hi = e64 >>> (64 - sh)
  , .base (.SLL  .x10 .x10 .x6)                                    -- 48: lo = e64 <<< sh
  , .base (.SD   .x19 .x10 (0 : BitVec 12))                        -- 49: sb[0] = lo
  , .base (.SD   .x19 .x11 (8 : BitVec 12))                        -- 50: sb[8] = hi
  ] ++ s8Epi6 512

theorem fpDetSqFp32Code_length (myBase bLog2 bExp2 : Nat) :
    (fpDetSqFp32Code myBase bLog2 bExp2).length = 59 := rfl

private theorem divu_ofNat_eq {a b : Nat} (ha : a < 2 ^ 64) (hb1 : 0 < b) (hb64 : b < 2 ^ 64) :
    rv64_divu (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a / b) := by
  unfold rv64_divu
  have hne : BitVec.ofNat 64 b ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h; rw [bv64_toNat_eq hb64, show (0#64).toNat = 0 from rfl] at this; exact absurd this (by omega)
  have hbeq : (BitVec.ofNat 64 b == 0#64) = false := beq_false_of_ne hne
  rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, bv64_toNat_eq ha, bv64_toNat_eq hb64, bv64_toNat_eq (Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha)]

private theorem sub_ofNat_eq {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv64_toNat_eq ha, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
  have : 2 ^ 64 - b + a = (a - b) + 2 ^ 64 := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem shift_e64_lo_hi {e64 E : Nat} (he : e64 < 2 ^ 64) (hE : E < 95) :
    let val := (e64 * 2 ^ E) / 2 ^ 31
    (E ≤ 31 → ((BitVec.ofNat 64 e64) >>> (31 - E)).toNat = val % 2 ^ 64 ∧ 0 = val / 2 ^ 64) ∧
    (31 < E → ((BitVec.ofNat 64 e64) <<< (E - 31)).toNat = val % 2 ^ 64 ∧
              ((BitVec.ofNat 64 e64) >>> (64 - (E - 31))).toNat = val / 2 ^ 64) := by
  dsimp only
  constructor
  · intro hle
    have hval : (e64 * 2 ^ E) / 2 ^ 31 = e64 / 2 ^ (31 - E) := by
      have hp : 2 ^ 31 = 2 ^ E * 2 ^ (31 - E) := by rw [← Nat.pow_add, show E + (31 - E) = 31 by omega]
      rw [hp, Nat.mul_comm e64 (2 ^ E), Nat.mul_div_mul_left _ _ (Nat.pow_pos (by decide : 0 < 2))]
    have hlt64 : e64 / 2 ^ (31 - E) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) he
    rw [hval, BitVec.toNat_ushiftRight, bv64_toNat_eq he, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt hlt64, Nat.div_eq_of_lt hlt64]; exact ⟨rfl, rfl⟩
  · intro hgt
    have hval : (e64 * 2 ^ E) / 2 ^ 31 = e64 * 2 ^ (E - 31) := by
      have hp : 2 ^ E = 2 ^ 31 * 2 ^ (E - 31) := by rw [← Nat.pow_add, show 31 + (E - 31) = E by omega]
      rw [hp, ← Nat.mul_assoc, Nat.mul_comm e64 (2 ^ 31), Nat.mul_assoc, Nat.mul_div_right _ (Nat.pow_pos (by decide))]
    rw [hval, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, bv64_toNat_eq he,
        Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    constructor
    · rfl
    · have hp : 2 ^ 64 = 2 ^ (64 - (E - 31)) * 2 ^ (E - 31) := by rw [← Nat.pow_add, show 64 - (E - 31) + (E - 31) = 64 by omega]
      rw [hp, Nat.mul_div_mul_right _ _ (Nat.pow_pos (by decide))]

/-- **Verified Specification of `fpDetSqFp32Code` (`59` instrs):** -/
theorem fpDetSqFp32_spec {regions : MemoryRegions} {image : Image}
    {myBase bLog2 bExp2 sb m ret : Nat} {B : Step0LeafBases} {s0 : State}
    (hslice : SliceAt image myBase (fpDetSqFp32Code myBase bLog2 bExp2))
    (hLog2 : SliceAt image bLog2 biLog2FpCode)
    (hExp2 : SliceAt image bExp2 (biExp2Frac32Code bExp2 B))
    (hB : B.SlicesOk image)
    (hmy : myBase + 59 < 2 ^ 17) (hbLog2 : bLog2 < 2 ^ 17) (hbExp2 : bExp2 + 44 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hm1 : 1 ≤ m) (hm65 : m ≤ 65)
    (hD_pos : ∀ i < m, 0 < getU s0 (dEntryAddr sb i) 14)
    (havg_lo : 384 * 2 ^ 32 ≤ (∑ i ∈ Finset.range m, log2Fp32 (getU s0 (dEntryAddr sb i) 14)) / m + 9)
    (havg_hi : ((∑ i ∈ Finset.range m, log2Fp32 (getU s0 (dEntryAddr sb i) 14)) / m + 9 - 384 * 2 ^ 32) / 2 ^ 32 < 95)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 m) :
    let val := detSqFp32 m (fun i => getU s0 (dEntryAddr sb i) 14)
    ∃ sf : State, GuardedRunsLe regions image s0 sf (m * 850 + 210000) (m * 850 + 210000) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (fun a => InRange a sb (sb + 16) ∨
        InRange a (sb + OFF_DIVTMP) (sb + OFF_DIVTMP + 80) ∨
        InRange a (sb + OFF_S0_STK + 512) (sb + OFF_S0_STK + 568)) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      getU sf sb 2 = val ∧
      sf.getReg .x10 = BitVec.ofNat 64 (val % 2 ^ 64) ∧
      sf.getReg .x11 = BitVec.ofNat 64 (val / 2 ^ 64) := by
  intro val
  have hsb := mem.hsb_lt
  have hfl : ∀ t < 59, t < (fpDetSqFp32Code myBase bLog2 bExp2).length := fun t ht => by rw [fpDetSqFp32Code_length]; exact ht
  have hsl_pro : SliceAt image myBase (s8Pro6 512) := hslice.of_subslice_eq (off := 0) (by rw [fpDetSqFp32Code_length]; decide) rfl
  have hsl_epi : SliceAt image (myBase + 51) (s8Epi6 512) := hslice.of_subslice_eq (off := 51) (by rw [fpDetSqFp32Code_length]; decide) rfl
  have hhdr_buf : BufOk regions image sb 2 true := by
    have h := mem.sub_bufOk (byteOff := 0) (words := 2) (by decide) (by unfold REGION_AB_BYTES; omega)
    rwa [Nat.add_zero] at h
  have hdiv_buf : BufOk regions image (sb + OFF_DIVTMP) 10 true :=
    mem.sub_bufOk (byteOff := OFF_DIVTMP) (words := 10) (by unfold OFF_DIVTMP; omega) (by unfold OFF_DIVTMP REGION_AB_BYTES; omega)
  obtain ⟨s1, r1, hp1, hm1s, h18_1, h19_1, h20_1, _, _, hcs1, hsave1⟩ :=
    s8Pro6_spec hsl_pro mem (by decide) (by decide) hpc hra hx10 hx11
      (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (s0.getReg .x12).isLt]))
      (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (s0.getReg .x13).isLt]))
  obtain ⟨u1, ru1, hpu1, hmu1, h22_u1, hru1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 14) (hfl 14 (by decide)) hp1) hp1 (by decide)
  obtain ⟨u2, ru2, hpu2, hmu2, h23_u2, hru2⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 15) (hfl 15 (by decide)) hpu1) hpu1 (by decide)
  have hmu2_1 : u2.mem = s1.mem := hmu2.trans hmu1
  have hsum_bd : ∀ n ≤ m, ∑ i ∈ Finset.range n, log2Fp32 (getU s0 (dEntryAddr sb i) 14) < 65 * (896 * 2 ^ 32) := fun n hn => by
    have hle : ∑ i ∈ Finset.range n, log2Fp32 (getU s0 (dEntryAddr sb i) 14) ≤
        ∑ _i ∈ Finset.range n, (896 * 2 ^ 32 - 1) :=
      Finset.sum_le_sum fun i _ => by have := log2Fp32_14_lt (s := s0) (ptr := dEntryAddr sb i); omega
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
    have : n * (896 * 2 ^ 32 - 1) ≤ 65 * (896 * 2 ^ 32 - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hloop : ∀ n ≤ m, ∃ st : State, GuardedRunsLe regions image u2 st (n * 850) (n * 850) ∧
      st.pc = pcAt (myBase + 16) ∧ st.mem = u2.mem ∧
      st.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK) ∧ st.getReg .x19 = BitVec.ofNat 64 sb ∧
      st.getReg .x20 = BitVec.ofNat 64 m ∧
      st.getReg .x22 = BitVec.ofNat 64 (∑ i ∈ Finset.range n, log2Fp32 (getU s0 (dEntryAddr sb i) 14)) ∧
      st.getReg .x23 = BitVec.ofNat 64 n ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → st.getReg r = s0.getReg r) := by
    intro n; induction n with
    | zero =>
      intro _; refine ⟨u2, GuardedRunsLe.zero _ _ _, hpu2, rfl,
        (hru2 .x18 (by decide)).trans ((hru1 .x18 (by decide)).trans h18_1),
        (hru2 .x19 (by decide)).trans ((hru1 .x19 (by decide)).trans h19_1),
        (hru2 .x20 (by decide)).trans ((hru1 .x20 (by decide)).trans h20_1),
        by rw [Finset.range_zero, Finset.sum_empty, hru2 .x22 (by decide), h22_u1]; decide,
        by rw [h23_u2]; decide,
        fun r hr h1 h18 h19 h20 h21 h22 h23 => (hru2 r h23).trans ((hru1 r h22).trans (hcs1 r hr h1 h18 h19 h20 h21 h22 h23))⟩
    | succ n ih =>
      intro hnm
      obtain ⟨st, rt, hpt, hmt, h18t, h19t, h20t, h22t, h23t, hcst⟩ := ih (by omega)
      obtain ⟨a0, ra0, hpa0, hma0, hra0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 16) (hfl 16 (by decide)) hpt) hpt
        (by rw [h23t, h20t, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
      obtain ⟨a1, ra1, hpa1, hma1, h5_1, hra1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 17) (hfl 17 (by decide)) hpa0) hpa0 (by decide)
      obtain ⟨a2, ra2, hpa2, hma2, h5_2, hra2⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 18) (hfl 18 (by decide)) hpa1) hpa1 (by decide)
      obtain ⟨a3, ra3, hpa3, hma3, h10_3, hra3⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 19) (hfl 19 (by decide)) hpa2) hpa2 (by decide)
      obtain ⟨a4, ra4, hpa4, hma4, h10_4, hra4⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 20) (hfl 20 (by decide)) hpa3) hpa3 (by decide)
      obtain ⟨a5, ra5, hpa5, hma5, h10_5, hra5⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 21) (hfl 21 (by decide)) hpa4) hpa4 (by decide)
      obtain ⟨a6, ra6, hpa6, hma6, h11_6, hra6⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 22) (hfl 22 (by decide)) hpa5) hpa5 (by decide)
      obtain ⟨a7, ra7, hpa7, hma7, h1_7, hra7⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 23) (hfl 23 (by decide)) hpa6) hpa6
        (pcAt_jl_small (by omega) (by omega)) (by decide)
      have hma7_t : a7.mem = st.mem := hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans hma0))))))
      have hcs_a7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a7.getReg r = st.getReg r := fun r hr h1 =>
        (hra7 r h1).trans ((hra6 r (s8m_cs_ne hr).2.2.1).trans ((hra5 r (s8m_cs_ne hr).2.1).trans ((hra4 r (s8m_cs_ne hr).2.1).trans
          ((hra3 r (s8m_cs_ne hr).2.1).trans ((hra2 r (s8m_cs_ne hr).1).trans ((hra1 r (s8m_cs_ne hr).1).trans (hra0 r)))))))
      have hD_a7 : getU a7 (dEntryAddr sb n) 14 = getU s0 (dEntryAddr sb n) 14 := getU_congr fun w hw => by
        have : rdW a7 (dEntryAddr sb n + 8 * w) = rdW s1 (dEntryAddr sb n + 8 * w) := by unfold rdW MachineState.getMem; rw [hma7_t, hmt, hmu2_1]
        rw [this, hm1s.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by unfold InRange dEntryAddr OFF_D OFF_S0_STK; omega)]
      have hx10_a7 : a7.getReg .x10 = BitVec.ofNat 64 (dEntryAddr sb n) := by
        have h5_eq : a2.getReg .x5 = BitVec.ofNat 64 (112 * n) := by
          rw [h5_2, hra1 .x23 (by decide), hra0 .x23, h23t, h5_1, show signExtend12 (112 : BitVec 12) = BitVec.ofNat 64 112 by decide, bv64_mul, Nat.mul_comm]
        rw [hra7 .x10 (by decide), hra6 .x10 (by decide), h10_5, h10_4, hra3 .x19 (by decide), hra2 .x19 (by decide),
            hra1 .x19 (by decide), hra0 .x19, h19t, h10_3, s0s_lui_053, bv64_add, hra4 .x5 (by decide), hra3 .x5 (by decide),
            h5_eq, bv64_add]
      obtain ⟨sL, rL, hpL, hmL, h10L, hcsL⟩ := biLog2Fp_spec (ret := myBase + 24) hLog2 (mem.dEntry_ok (j := n) (by omega)).toRead
        (by decide) (by decide) (hD_a7.symm ▸ hD_pos n (by omega)) (ret_lt_pow64_of_small (by omega)) hpa7
        h1_7 hx10_a7 (by rw [hra7 .x11 (by decide), h11_6]; decide)
      rw [hD_a7] at h10L
      have hcsL' : ∀ r, IsCalleeSaved r → r ≠ .x1 → sL.getReg r = st.getReg r := fun r hr h1 => (hcsL r hr).trans (hcs_a7 r hr h1)
      obtain ⟨b1, rb1, hpb1, hmb1, h22_b1, hrb1⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 24) (hfl 24 (by decide)) hpL) hpL (by decide)
      obtain ⟨b2, rb2, hpb2, hmb2, h23_b2, hrb2⟩ := step_addi_nat_ex (regions := regions) (off := 1)
        (fetch_of_slice hslice (k := 25) (hfl 25 (by decide)) hpb1) hpb1 (by decide)
        ((hrb1 .x23 (by decide)).trans ((hcsL' .x23 (by decide) (by decide)).trans h23t)) (by decide)
      obtain ⟨b3, rb3, hpb3, hmb3, hrb3⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 26) (hfl 26 (by decide)) hpb2) hpb2
        (s8m_pcAt_jl myBase (fromIdx := 26) (toIdx := 16) (by decide) (by decide))
      have rpre := ((((((ra0.thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7
      have rstep := (((GuardedRunsLe.of_exact rpre).thenDo rL).thenDo (GuardedRunsLe.of_exact ((rb1.thenDo rb2).thenDo rb3)))
      refine ⟨b3, (rt.thenDo rstep).mono (by omega) (by omega), hpb3,
        hmb3.trans (hmb2.trans (hmb1.trans (hmL.trans (hma7_t.trans hmt)))),
        (hrb3 .x18).trans ((hrb2 .x18 (by decide)).trans ((hrb1 .x18 (by decide)).trans ((hcsL' .x18 (by decide) (by decide)).trans h18t))),
        (hrb3 .x19).trans ((hrb2 .x19 (by decide)).trans ((hrb1 .x19 (by decide)).trans ((hcsL' .x19 (by decide) (by decide)).trans h19t))),
        (hrb3 .x20).trans ((hrb2 .x20 (by decide)).trans ((hrb1 .x20 (by decide)).trans ((hcsL' .x20 (by decide) (by decide)).trans h20t))),
        by rw [hrb3 .x22, hrb2 .x22 (by decide), h22_b1, hcsL' .x22 (by decide) (by decide), h22t, h10L, bv64_add, Finset.sum_range_succ],
        (hrb3 .x23).trans h23_b2,
        fun r hr h1 h18 h19 h20 h21 h22 h23 => (hrb3 r).trans ((hrb2 r h23).trans ((hrb1 r h22).trans ((hcsL' r hr h1).trans (hcst r hr h1 h18 h19 h20 h21 h22 h23))))⟩
  obtain ⟨sE, rloop, hpE, hmE, h18E, h19E, h20E, h22E, h23E, hcsE⟩ := hloop m le_rfl
  set S_tot := ∑ i ∈ Finset.range m, log2Fp32 (getU s0 (dEntryAddr sb i) 14)
  set avg := S_tot / m
  set adj := avg + 9 - 384 * 2 ^ 32
  set E := adj / 2 ^ 32
  set F := adj % 2 ^ 32
  have hS_lt : S_tot < 65 * (896 * 2 ^ 32) := hsum_bd m le_rfl
  have havg_lt : avg + 9 < 2 ^ 64 := by have := Nat.div_le_self S_tot m; omega
  have hadj_lt : adj < 2 ^ 64 := by omega
  -- Post-loop (16 -> 27..37): avg, adj, E, F, biExp2Frac32
  obtain ⟨d0, rd0, hpd0, hmd0, hrd0⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 16) (hfl 16 (by decide)) hpE) hpE (by rw [h23E, h20E]) (s8m_pcAt_br myBase (fromIdx := 16) (toIdx := 27) (by decide) (by decide))
  obtain ⟨d1, rd1, hpd1, hmd1, h5_1, hrd1⟩ := step_divu_ex (regions := regions) (fetch_of_slice hslice (k := 27) (hfl 27 (by decide)) hpd0) hpd0 (by decide)
  obtain ⟨d2, rd2, hpd2, hmd2, h5_2, hrd2⟩ := step_addi_nat_ex (regions := regions) (off := 9) (fetch_of_slice hslice (k := 28) (hfl 28 (by decide)) hpd1) hpd1 (by decide)
    (by rw [h5_1, hrd0 .x22, hrd0 .x20, h22E, h20E]; exact divu_ofNat_eq (by omega) (by omega) (by omega)) (by decide)
  obtain ⟨d3, rd3, hpd3, hmd3, h6_3, hrd3⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 29) (hfl 29 (by decide)) hpd2) hpd2 (by decide)
  obtain ⟨d4, rd4, hpd4, hmd4, h6_4, hrd4⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 30) (hfl 30 (by decide)) hpd3) hpd3 (by decide)
  obtain ⟨d5, rd5, hpd5, hmd5, h5_5, hrd5⟩ := step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 31) (hfl 31 (by decide)) hpd4) hpd4 (by decide)
  obtain ⟨d6, rd6, hpd6, hmd6, h21_6, hrd6⟩ := step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 32) (hfl 32 (by decide)) hpd5) hpd5 (by decide)
  obtain ⟨d7, rd7, hpd7, hmd7, h10_7, hrd7⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 33) (hfl 33 (by decide)) hpd6) hpd6 (by decide)
  obtain ⟨d8, rd8, hpd8, hmd8, h10_8, hrd8⟩ := step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 34) (hfl 34 (by decide)) hpd7) hpd7 (by decide)
  obtain ⟨d9, rd9, hpd9, hmd9, h11_9, hrd9⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 35) (hfl 35 (by decide)) hpd8) hpd8 (by decide)
  obtain ⟨d10, rd10, hpd10, hmd10, h11_10, hrd10⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 36) (hfl 36 (by decide)) hpd9) hpd9 (by decide)
  obtain ⟨d11, rd11, hpd11, hmd11, h1_11, hrd11⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 37) (hfl 37 (by decide)) hpd10) hpd10
    (pcAt_jl_small (by omega) (by omega)) (by decide)
  have hmd11_E : d11.mem = sE.mem := hmd11.trans (hmd10.trans (hmd9.trans (hmd8.trans (hmd7.trans (hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans (hmd1.trans hmd0))))))))))
  have h5_adj : d5.getReg .x5 = BitVec.ofNat 64 adj := by
    have h6_384 : d4.getReg .x6 = BitVec.ofNat 64 (384 * 2 ^ 32) := by
      rw [h6_4, h6_3]; decide
    rw [h5_5, hrd4 .x5 (by decide), hrd3 .x5 (by decide), h5_2, h6_384]
    exact sub_ofNat_eq havg_lo havg_lt
  have h21_E : d11.getReg .x21 = BitVec.ofNat 64 E := by
    rw [hrd11 .x21 (by decide), hrd10 .x21 (by decide), hrd9 .x21 (by decide), hrd8 .x21 (by decide), hrd7 .x21 (by decide), h21_6, h5_adj]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bv64_toNat_eq hadj_lt, show (32 : BitVec 6).toNat = 32 by decide,
        Nat.shiftRight_eq_div_pow, bv64_toNat_eq (by omega)]
  have h10_F : d11.getReg .x10 = BitVec.ofNat 64 F := by
    rw [hrd11 .x10 (by decide), hrd10 .x10 (by decide), hrd9 .x10 (by decide), h10_8, h10_7, hrd6 .x5 (by decide), h5_adj]
    apply BitVec.eq_of_toNat_eq
    have hF64 : F < 2 ^ 64 := by have := Nat.mod_lt adj (by decide : 0 < 2 ^ 32); omega
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, bv64_toNat_eq hadj_lt,
        show (32 : BitVec 6).toNat = 32 by decide, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
        bv64_toNat_eq hF64]
    have h64 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
    rw [h64, Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (by decide)]
  have h11_div : d11.getReg .x11 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := by
    have h19_d9 : d9.getReg .x19 = BitVec.ofNat 64 sb :=
      (hrd9 .x19 (by decide)).trans ((hrd8 .x19 (by decide)).trans ((hrd7 .x19 (by decide)).trans ((hrd6 .x19 (by decide)).trans
        ((hrd5 .x19 (by decide)).trans ((hrd4 .x19 (by decide)).trans ((hrd3 .x19 (by decide)).trans ((hrd2 .x19 (by decide)).trans
          ((hrd1 .x19 (by decide)).trans ((hrd0 .x19).trans h19E)))))))))
    rw [hrd11 .x11 (by decide), h11_10, h19_d9, h11_9, s0s_lui_0B0, bv64_add]
  have hcs_d11 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x21 → d11.getReg r = sE.getReg r := fun r hr h1 h21 =>
    (hrd11 r h1).trans ((hrd10 r (s0s_cs_ne_tmp hr).2.2.2.2.1).trans ((hrd9 r (s0s_cs_ne_tmp hr).2.2.2.2.1).trans
      ((hrd8 r (s0s_cs_ne_tmp hr).2.2.2.1).trans ((hrd7 r (s0s_cs_ne_tmp hr).2.2.2.1).trans ((hrd6 r h21).trans
        ((hrd5 r (s0s_cs_ne_tmp hr).1).trans ((hrd4 r (s0s_cs_ne_tmp hr).2.1).trans ((hrd3 r (s0s_cs_ne_tmp hr).2.1).trans
          ((hrd2 r (s0s_cs_ne_tmp hr).1).trans ((hrd1 r (s0s_cs_ne_tmp hr).1).trans (hrd0 r)))))))))))
  obtain ⟨sX, rX, hpX, hmX, h10X, hcsX⟩ := biExp2Frac32_spec (ret := myBase + 38) hExp2 hB hbExp2 hdiv_buf
    (Nat.mod_lt adj (by decide)) (ret_lt_pow64_of_small (by omega)) hpd11 h1_11 h10_F h11_div
  have h18X : sX.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK) := (hcsX .x18 (by decide)).trans ((hcs_d11 .x18 (by decide) (by decide) (by decide)).trans h18E)
  have h19X : sX.getReg .x19 = BitVec.ofNat 64 sb := (hcsX .x19 (by decide)).trans ((hcs_d11 .x19 (by decide) (by decide) (by decide)).trans h19E)
  have h21X : sX.getReg .x21 = BitVec.ofNat 64 E := (hcsX .x21 (by decide)).trans h21_E
  have he64_lt : exp2Frac32 F < 2 ^ 64 := exp2Frac32_lt_pow64_s0s (Nat.mod_lt adj (by decide))
  have hval_eq : val = (exp2Frac32 F * 2 ^ E) / 2 ^ 31 := rfl
  have hsh := shift_e64_lo_hi he64_lt havg_hi
  dsimp only at hsh; rw [← hval_eq] at hsh
  -- 128-bit shift (38..48 -> 49)
  obtain ⟨e0, re0, hpe0, hme0, h5_e0, hre0⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 38) (hfl 38 (by decide)) hpX) hpX (by decide)
  have hshift_join : ∃ sJ : State, GuardedRunsLe regions image e0 sJ 7 7 ∧
      sJ.pc = pcAt (myBase + 49) ∧ sJ.mem = e0.mem ∧
      sJ.getReg .x10 = BitVec.ofNat 64 (val % 2 ^ 64) ∧
      sJ.getReg .x11 = BitVec.ofNat 64 (val / 2 ^ 64) ∧
      (∀ r, IsCalleeSaved r → sJ.getReg r = e0.getReg r) := by
    by_cases hle : E ≤ 31
    · obtain ⟨j0, rj0, hpj0, hmj0, hrj0⟩ := step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 39) (hfl 39 (by decide)) hpe0) hpe0
        (by rw [h5_e0, hre0 .x21 (by decide), h21X, show (signExtend12 (31 : BitVec 12)).toNat = 31 by decide, bv64_toNat_eq (by omega)]; exact hle)
      obtain ⟨j1, rj1, hpj1, hmj1, h6_1, hrj1⟩ := step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 40) (hfl 40 (by decide)) hpj0) hpj0 (by decide)
      obtain ⟨j2, rj2, hpj2, hmj2, h10_2, hrj2⟩ := step_srl_ex (regions := regions) (fetch_of_slice hslice (k := 41) (hfl 41 (by decide)) hpj1) hpj1 (by decide)
      obtain ⟨j3, rj3, hpj3, hmj3, h11_3, hrj3⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 42) (hfl 42 (by decide)) hpj2) hpj2 (by decide)
      obtain ⟨j4, rj4, hpj4, hmj4, hrj4⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 43) (hfl 43 (by decide)) hpj3) hpj3
        (s8m_pcAt_jl myBase (fromIdx := 43) (toIdx := 49) (by decide) (by decide))
      have h6_eq : j1.getReg .x6 = BitVec.ofNat 64 (31 - E) := by
        rw [h6_1, hrj0 .x5, h5_e0, hrj0 .x21, hre0 .x21 (by decide), h21X, show signExtend12 (31 : BitVec 12) = BitVec.ofNat 64 31 by decide]
        exact sub_ofNat_eq hle (by decide)
      refine ⟨j4, (GuardedRunsLe.of_exact ((((rj0.thenDo rj1).thenDo rj2).thenDo rj3).thenDo rj4)).mono (by omega) (by omega),
        hpj4, hmj4.trans (hmj3.trans (hmj2.trans (hmj1.trans hmj0))),
        by rw [hrj4 .x10, hrj3 .x10 (by decide), h10_2, hrj1 .x10 (by decide), hrj0 .x10, hre0 .x10 (by decide), h10X, h6_eq]
           apply BitVec.eq_of_toNat_eq
           rw [show (BitVec.ofNat 64 (31 - E)).toNat % 64 = 31 - E by rw [bv64_toNat_eq (by omega), Nat.mod_eq_of_lt (by omega)],
               (hsh.1 hle).1, bv64_toNat_eq (Nat.mod_lt _ (by decide))],
        by rw [hrj4 .x11, h11_3, ← (hsh.1 hle).2]; decide,
        fun r hr => (hrj4 r).trans ((hrj3 r (s0s_cs_ne_tmp hr).2.2.2.2.1).trans ((hrj2 r (s0s_cs_ne_tmp hr).2.2.2.1).trans ((hrj1 r (s0s_cs_ne_tmp hr).2.1).trans (hrj0 r))))⟩
    · have hgt : 31 < E := by omega
      obtain ⟨j0, rj0, hpj0, hmj0, hrj0⟩ := step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 39) (hfl 39 (by decide)) hpe0) hpe0
        (by rw [h5_e0, hre0 .x21 (by decide), h21X, show (signExtend12 (31 : BitVec 12)).toNat = 31 by decide, bv64_toNat_eq (by omega)]; exact hgt)
        (s8m_pcAt_br myBase (fromIdx := 39) (toIdx := 44) (by decide) (by decide))
      obtain ⟨j1, rj1, hpj1, hmj1, h6_1, hrj1⟩ := step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 44) (hfl 44 (by decide)) hpj0) hpj0 (by decide)
      obtain ⟨j2, rj2, hpj2, hmj2, h7_2, hrj2⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 45) (hfl 45 (by decide)) hpj1) hpj1 (by decide)
      obtain ⟨j3, rj3, hpj3, hmj3, h7_3, hrj3⟩ := step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 46) (hfl 46 (by decide)) hpj2) hpj2 (by decide)
      obtain ⟨j4, rj4, hpj4, hmj4, h11_4, hrj4⟩ := step_srl_ex (regions := regions) (fetch_of_slice hslice (k := 47) (hfl 47 (by decide)) hpj3) hpj3 (by decide)
      obtain ⟨j5, rj5, hpj5, hmj5, h10_5, hrj5⟩ := step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 48) (hfl 48 (by decide)) hpj4) hpj4 (by decide)
      have h6_eq : j1.getReg .x6 = BitVec.ofNat 64 (E - 31) := by
        rw [h6_1, hrj0 .x21, hre0 .x21 (by decide), h21X, hrj0 .x5, h5_e0, show signExtend12 (31 : BitVec 12) = BitVec.ofNat 64 31 by decide]
        exact sub_ofNat_eq (by omega) (by omega)
      have h7_eq : j3.getReg .x7 = BitVec.ofNat 64 (64 - (E - 31)) := by
        rw [h7_3, h7_2, hrj2 .x6 (by decide), h6_eq, show signExtend12 (64 : BitVec 12) = BitVec.ofNat 64 64 by decide]
        exact sub_ofNat_eq (by omega) (by decide)
      have hval_div_lt : val / 2 ^ 64 < 2 ^ 64 := by
        rw [← (hsh.2 hgt).2]; exact ((BitVec.ofNat 64 (exp2Frac32 F)) >>> (64 - (E - 31))).isLt
      refine ⟨j5, (GuardedRunsLe.of_exact (((((rj0.thenDo rj1).thenDo rj2).thenDo rj3).thenDo rj4).thenDo rj5)).mono (by omega) (by omega),
        hpj5, hmj5.trans (hmj4.trans (hmj3.trans (hmj2.trans (hmj1.trans hmj0)))),
        by rw [h10_5, hrj4 .x10 (by decide), hrj3 .x10 (by decide), hrj2 .x10 (by decide), hrj1 .x10 (by decide), hrj0 .x10, hre0 .x10 (by decide), h10X,
               hrj4 .x6 (by decide), hrj3 .x6 (by decide), hrj2 .x6 (by decide), h6_eq]
           apply BitVec.eq_of_toNat_eq
           rw [show (BitVec.ofNat 64 (E - 31)).toNat % 64 = E - 31 by rw [bv64_toNat_eq (by omega), Nat.mod_eq_of_lt (by omega)],
               (hsh.2 hgt).1, bv64_toNat_eq (Nat.mod_lt _ (by decide))],
        by rw [hrj5 .x11 (by decide), h11_4, hrj3 .x10 (by decide), hrj2 .x10 (by decide), hrj1 .x10 (by decide), hrj0 .x10, hre0 .x10 (by decide), h10X, h7_eq]
           apply BitVec.eq_of_toNat_eq
           rw [show (BitVec.ofNat 64 (64 - (E - 31))).toNat % 64 = 64 - (E - 31) by rw [bv64_toNat_eq (by omega), Nat.mod_eq_of_lt (by omega)],
               (hsh.2 hgt).2, bv64_toNat_eq hval_div_lt],
        fun r hr => (hrj5 r (s0s_cs_ne_tmp hr).2.2.2.1).trans ((hrj4 r (s0s_cs_ne_tmp hr).2.2.2.2.1).trans ((hrj3 r (s0s_cs_ne_tmp hr).2.2.1).trans
          ((hrj2 r (s0s_cs_ne_tmp hr).2.2.1).trans ((hrj1 r (s0s_cs_ne_tmp hr).2.1).trans (hrj0 r)))))⟩
  obtain ⟨sJ, rJ, hpJ, hmJ, h10J, h11J, hcsJ⟩ := hshift_join
  have h19J : sJ.getReg .x19 = BitVec.ofNat 64 sb := (hcsJ .x19 (by decide)).trans ((hre0 .x19 (by decide)).trans h19X)
  obtain ⟨w0, rw0, hpw0, hww0, hfw0, hrw0⟩ := step_sd_buf_ex (regions := regions) (i := 0) (fetch_of_slice hslice (k := 49) (hfl 49 (by decide)) hpJ) hpJ hhdr_buf (by decide)
    (by rw [h19J, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero])
  obtain ⟨w1, rw1, hpw1, hww1, hfw1, hrw1⟩ := step_sd_buf_ex (regions := regions) (i := 1) (fetch_of_slice hslice (k := 50) (hfl 50 (by decide)) hpw0) hpw0 hhdr_buf (by decide)
    (by rw [hrw0 .x19, h19J, show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add])
  have hsave_w1 : ∀ i < 7, rdW w1 (sb + OFF_S0_STK + 512 + 8 * i) =
      match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                   | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22 | _ => s0.getReg .x23 := fun i hi => by
    rw [hfw1 _ (by unfold OFF_S0_STK; omega) (by unfold OFF_S0_STK; omega), hfw0 _ (by unfold OFF_S0_STK; omega) (by unfold OFF_S0_STK; omega)]
    have : rdW sJ (sb + OFF_S0_STK + 512 + 8 * i) = rdW sX (sb + OFF_S0_STK + 512 + 8 * i) := by unfold rdW MachineState.getMem; rw [hmJ, hme0]
    rw [this, hmX _ (by unfold OFF_S0_STK; omega) (by unfold OFF_S0_STK OFF_DIVTMP; omega)]
    have : rdW d11 (sb + OFF_S0_STK + 512 + 8 * i) = rdW s1 (sb + OFF_S0_STK + 512 + 8 * i) := by unfold rdW MachineState.getMem; rw [hmd11_E, hmE, hmu2_1]
    rw [this]; exact hsave1 i hi
  have hcs_w1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → w1.getReg r = s0.getReg r :=
    fun r hr h1 h18 h19 h20 h21 h22 h23 =>
      (hrw1 r).trans ((hrw0 r).trans ((hcsJ r hr).trans ((hre0 r (s0s_cs_ne_tmp hr).1).trans ((hcsX r hr).trans
        ((hcs_d11 r hr h1 h21).trans (hcsE r hr h1 h18 h19 h20 h21 h22 h23))))))
  obtain ⟨sf, repi, hpcf, hmf, hcsf, h10_sf, h11_sf⟩ := s8Epi6_spec_ret2 hsl_epi mem (by decide) (by decide) hret hpw1
    ((hrw1 .x18).trans ((hrw0 .x18).trans ((hcsJ .x18 (by decide)).trans ((hre0 .x18 (by decide)).trans h18X))))
    hsave_w1 hcs_w1 hra
  have hval_div_lt : val / 2 ^ 64 < 2 ^ 64 := by
    by_cases hle : E ≤ 31
    · rw [← (hsh.1 hle).2]; decide
    · rw [← (hsh.2 (by omega)).2]; exact ((BitVec.ofNat 64 (exp2Frac32 F)) >>> (64 - (E - 31))).isLt
  have hgetU_sf : getU sf sb 2 = val := by
    rw [getU_succ, getU_succ, getU_zero, Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.mul_one, show 64 * 1 = 64 by decide]
    have h0 : rdW sf sb = BitVec.ofNat 64 (val % 2 ^ 64) := by
      have : rdW sf sb = rdW w1 (sb + 8 * 0) := by unfold rdW MachineState.getMem; rw [hmf, Nat.mul_zero, Nat.add_zero]
      rw [this, hfw1 _ (by omega) (by omega), hww0, h10J]
    have h1 : rdW sf (sb + 8 * 1) = BitVec.ofNat 64 (val / 2 ^ 64) := by
      have : rdW sf (sb + 8 * 1) = rdW w1 (sb + 8 * 1) := by unfold rdW MachineState.getMem; rw [hmf]
      rw [this, hww1, hrw0 .x11, h11J]
    rw [h0, h1, bv64_toNat_eq (Nat.mod_lt _ (by decide)), bv64_toNat_eq hval_div_lt]
    have := Nat.div_add_mod val (2 ^ 64); rw [Nat.mul_comm] at this; omega
  have rinit := (r1.thenDo ru1).thenDo ru2
  have rmid := ((((((((((rd0.thenDo rd1).thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6).thenDo rd7).thenDo rd8).thenDo rd9).thenDo rd10).thenDo rd11
  have rtail := (rw0.thenDo rw1).thenDo repi
  refine ⟨sf, ((((((GuardedRunsLe.of_exact rinit).thenDo rloop).thenDo (GuardedRunsLe.of_exact rmid)).thenDo rX).thenDo (GuardedRunsLe.of_exact re0)).thenDo rJ).thenDo (GuardedRunsLe.of_exact rtail) |>.mono (by omega) (by omega),
    hpcf,
    fun ad had hn => by
      have hn1 : ¬InRange ad sb (sb + 16) := fun h => hn (Or.inl h)
      have hn2 : ¬InRange ad (sb + OFF_DIVTMP) (sb + OFF_DIVTMP + 80) := fun h => hn (Or.inr (Or.inl h))
      have hn3 : ¬InRange ad (sb + OFF_S0_STK + 512) (sb + OFF_S0_STK + 568) := fun h => hn (Or.inr (Or.inr h))
      have : rdW sf ad = rdW w1 ad := by unfold rdW MachineState.getMem; rw [hmf]
      rw [this, hfw1 ad had (by unfold InRange at hn1; omega), hfw0 ad had (by unfold InRange at hn1; omega)]
      have : rdW sJ ad = rdW sX ad := by unfold rdW MachineState.getMem; rw [hmJ, hme0]
      rw [this, hmX ad had (by unfold InRange at hn2; omega)]
      have : rdW d11 ad = rdW s1 ad := by unfold rdW MachineState.getMem; rw [hmd11_E, hmE, hmu2_1]
      rw [this, hm1s.rdW_eq had hn3],
    hcsf, hgetU_sf,
    h10_sf.trans ((hrw1 .x10).trans ((hrw0 .x10).trans h10J)),
    h11_sf.trans ((hrw1 .x11).trans ((hrw0 .x11).trans h11J))⟩

end Submission.Step0
