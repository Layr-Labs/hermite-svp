import Submission.Step0.Step0DivSub

set_option autoImplicit false

namespace Submission.Step0

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common

private theorem pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

-- Section 5: Complete Leaf `biDivUCode` (86 instrs)
-- =====================================================================

/-- Init block (16 instrs): zero `quot[0..L-1]` and `rem[0..L]`, set `x17 = L + 1`, `x15 = 64 * L`. -/
def divInitCode : List Instruction :=
  [ .base (.ADDI .x17 .x14 (1 : BitVec 12))          -- 0:  x17 = L + 1
  , .base (.ADDI .x5  .x0  (0 : BitVec 12))          -- 1:  k = 0
  , .base (.BGEU .x5  .x14 (relBranchOff 2 8))       -- 2:  if k >= L goto 8
  , .base (.SLLI .x6  .x5  (3 : BitVec 6))           -- 3:  8*k
  , .base (.ADD  .x6  .x10 .x6)                      -- 4:  quot + 8*k
  , .base (.SD   .x6  .x0  (0 : BitVec 12))          -- 5:  quot[k] = 0
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 6:  k++
  , .base (.JAL  .x0  (relJalOff 7 2))               -- 7:  goto 2
  , .base (.ADDI .x5  .x0  (0 : BitVec 12))          -- 8:  k = 0
  , .base (.BGEU .x5  .x17 (relBranchOff 9 15))      -- 9:  if k >= L + 1 goto 15
  , .base (.SLLI .x6  .x5  (3 : BitVec 6))           -- 10: 8*k
  , .base (.ADD  .x6  .x11 .x6)                      -- 11: rem + 8*k
  , .base (.SD   .x6  .x0  (0 : BitVec 12))          -- 12: rem[k] = 0
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 13: k++
  , .base (.JAL  .x0  (relJalOff 14 9))              -- 14: goto 9
  , .base (.SLLI .x15 .x14 (6 : BitVec 6))           -- 15: bit_rem = 64 * L
  ]

/-- Loop header + bit extract (9 instrs, offsets 16..24 of `biDivUCode`). -/
def divHeadCode : List Instruction :=
  [ .base (.BEQ  .x15 .x0  (relBranchOff 16 85))     -- 16: if bit_rem == 0 goto 85 (ret)
  , .base (.ADDI .x15 .x15 (BitVec.ofInt 12 (-1)))   -- 17: bit = bit_rem - 1
  , .base (.SRLI .x5  .x15 (6 : BitVec 6))           -- 18: w = bit / 64
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))           -- 19: 8*w
  , .base (.ADD  .x5  .x12 .x5)                      -- 20: num + 8*w
  , .base (.LD   .x6  .x5  (0 : BitVec 12))          -- 21: num[w]
  , .base (.ANDI .x7  .x15 (63 : BitVec 12))         -- 22: bi = bit % 64
  , .base (.SRL  .x6  .x6  .x7)                      -- 23: num[w] >>> bi
  , .base (.ANDI .x6  .x6  (1 : BitVec 12))          -- 24: carry = b ∈ {0, 1}
  ]

/-- Loop back + ret (2 instrs, offsets 84..85 of `biDivUCode`). -/
def divTailCode : List Instruction :=
  [ .base (.JAL  .x0  (relJalOff 84 16))             -- 84: goto 16
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 85: ret
  ]

/-- Complete relocatable leaf restoring unsigned `L`-limb division (86 instrs).
Args: `x10 = quot[L]`, `x11 = rem[L+1]`, `x12 = num[L]`, `x13 = den[L]` (`getU den L > 0`),
`x14 = L` (`1 ≤ L < 2^56`), `ra = pcAt ret`. -/
def biDivUCode : List Instruction :=
  divInitCode ++ divHeadCode ++ divShl1Code ++ divCmpGeCode ++ divSubSetBitCode ++ divTailCode

theorem biDivUCode_len : biDivUCode.length = 86 := by decide
theorem biDivUCode_encodable : biDivUCode.all isEncodable = true := by decide

private theorem divInit_spec {regions : MemoryRegions} {image : Image}
    {base quot rem L : Nat} {s0 : State}
    (hslice : SliceAt image base divInitCode)
    (hquot : BufOk regions image quot L true)
    (hrem : BufOk regions image rem (L + 1) true)
    (hdisj_qr : quot + 8 * L ≤ rem ∨ rem + 8 * (L + 1) ≤ quot)
    (hL : L < 2 ^ 56)
    (hpc : s0.pc = pcAt base)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 quot)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 rem)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 L) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (12 * L + 12) (12 * L + 12) ∧
      sf.pc = pcAt (base + 16) ∧
      sf.getReg .x15 = BitVec.ofNat 64 (64 * L) ∧
      sf.getReg .x17 = BitVec.ofNat 64 (L + 1) ∧
      (∀ a, a < 2 ^ 64 → (a + 8 ≤ quot ∨ quot + 8 * L ≤ a) →
        (a + 8 ≤ rem ∨ rem + 8 * (L + 1) ≤ a) → rdW sf a = rdW s0 a) ∧
      (∀ r, IsDivPreserved r → sf.getReg r = s0.getReg r) ∧
      getU sf quot L = 0 ∧ getU sf rem (L + 1) = 0 := by
  have hquot_lt := hquot.lt_pow64
  have hrem_lt := hrem.lt_pow64
  obtain ⟨s1, r1, hpc1, hm1, hx17_1, hr1⟩ :=
    step_addi_nat_ex (off := 1) (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc) hpc
      (by decide) hx14 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  rw [sext12_zero] at hx5_2
  have hzq : ∀ k ≤ L, ∃ sk : State, GuardedRunsLe regions image s2 sk (6 * k) (6 * k) ∧
      sk.pc = pcAt (base + 2) ∧ sk.getReg .x5 = BitVec.ofNat 64 k ∧
      (∀ r, IsNotTemp r → sk.getReg r = s1.getReg r) ∧
      MemOnlyIn s0 sk quot (quot + 8 * k) ∧ (∀ j < k, rdW sk (quot + 8 * j) = 0#64) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨s2, GuardedRunsLe.zero _ _ _, hpc2, hx5_2, fun r hr => hr2 r hr.1,
        MemOnlyIn.of_mem_eq (hm2.trans hm1) _ _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨sk, rk, hpck, hx5k, hregk, hmemk, hlok⟩ := ih (by omega)
      have hlt : (sk.getReg .x5).toNat < (sk.getReg .x14).toNat := by
        rw [hx5k, hregk .x14 (by decide), hr1 .x14 (by decide), hx14,
            bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
      obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
        step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpck) hpck hlt
      obtain ⟨t2, rt2, hpct2, hmt2, hx6_2, hrt2⟩ :=
        step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpct1) hpct1 (by decide)
      obtain ⟨t3, rt3, hpct3, hmt3, hx6_3, hrt3⟩ :=
        step_add_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct2) hpct2 (by decide)
      have h6_2 : t2.getReg .x6 = BitVec.ofNat 64 (8 * k) := by
        rw [hx6_2, hrt1 .x5, hx5k]; exact slli3_eq_mul8 (by omega)
      have h6_3 : t3.getReg .x6 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (quot + 8 * k) := by
        rw [sext12_zero, BitVec.add_zero, hx6_3, hrt2 .x10 (by decide), hrt1 .x10,
            hregk .x10 (by decide), hr1 .x10 (by decide), hx10, h6_2, bv64_add]
      obtain ⟨t4, rt4, hpct4, hwr4, hfr4, hrt4⟩ :=
        step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct3) hpct3
          hquot (by omega) h6_3
      obtain ⟨t5, rt5, hpct5, hmt5, hx5_5, hrt5⟩ :=
        step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct4) hpct4
          (by decide)
          ((hrt4 .x5).trans ((hrt3 .x5 (by decide)).trans ((hrt2 .x5 (by decide)).trans ((hrt1 .x5).trans hx5k))))
          (by decide)
      obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ :=
        step_j_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct5) hpct5
          (pcAt_jl base (by omega) (by decide) (by decide))
      have rstep := ((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6
      refine ⟨t6, (rk.thenDo (GuardedRunsLe.of_exact rstep)).mono (by omega) (by omega),
        hpct6, (hrt6 .x5).trans hx5_5,
        fun r hr => (hrt6 r).trans ((hrt5 r hr.1).trans ((hrt4 r).trans ((hrt3 r hr.2.1).trans
          ((hrt2 r hr.2.1).trans ((hrt1 r).trans (hregk r hr)))))),
        fun a ha hd => by
          have : rdW t6 a = rdW t4 a := by unfold rdW MachineState.getMem; rw [hmt6, hmt5]
          rw [this, hfr4 a ha (by omega)]
          have : rdW t3 a = rdW sk a := by unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1]
          rw [this]; exact hmemk a ha (by omega),
        fun j hj => by
          have : rdW t6 (quot + 8 * j) = rdW t4 (quot + 8 * j) := by unfold rdW MachineState.getMem; rw [hmt6, hmt5]
          rw [this]
          by_cases hjk : j = k
          · subst hjk; rw [hwr4, getReg_x0]
          · rw [hfr4 (quot + 8 * j) (by omega) (by omega)]
            have : rdW t3 (quot + 8 * j) = rdW sk (quot + 8 * j) := by unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1]
            rw [this]; exact hlok j (by omega)⟩
  obtain ⟨sq, rzq, hpcq, hx5q, hregq, hmemq, hloq⟩ := hzq L le_rfl
  obtain ⟨s8, r8, hpc8, hm8, hr8⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpcq) hpcq
      (by rw [hx5q, hregq .x14 (by decide), hr1 .x14 (by decide), hx14])
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨s9, r9, hpc9, hm9, hx5_9, hr9⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpc8) hpc8 (by decide)
  rw [sext12_zero] at hx5_9
  have hzr : ∀ k ≤ L + 1, ∃ sk : State, GuardedRunsLe regions image s9 sk (6 * k) (6 * k) ∧
      sk.pc = pcAt (base + 9) ∧ sk.getReg .x5 = BitVec.ofNat 64 k ∧
      (∀ r, IsNotTemp r → sk.getReg r = s1.getReg r) ∧
      MemOnlyIn s9 sk rem (rem + 8 * k) ∧ (∀ j < k, rdW sk (rem + 8 * j) = 0#64) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨s9, GuardedRunsLe.zero _ _ _, hpc9, hx5_9,
        fun r hr => (hr9 r hr.1).trans ((hr8 r).trans (hregq r hr)),
        MemOnlyIn.refl _ _ _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨sk, rk, hpck, hx5k, hregk, hmemk, hlok⟩ := ih (by omega)
      have hlt : (sk.getReg .x5).toNat < (sk.getReg .x17).toNat := by
        rw [hx5k, hregk .x17 (by decide), hx17_1,
            bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
      obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
        step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpck) hpck hlt
      obtain ⟨t2, rt2, hpct2, hmt2, hx6_2, hrt2⟩ :=
        step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpct1) hpct1 (by decide)
      obtain ⟨t3, rt3, hpct3, hmt3, hx6_3, hrt3⟩ :=
        step_add_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpct2) hpct2 (by decide)
      have h6_2 : t2.getReg .x6 = BitVec.ofNat 64 (8 * k) := by
        rw [hx6_2, hrt1 .x5, hx5k]; exact slli3_eq_mul8 (by omega)
      have h6_3 : t3.getReg .x6 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (rem + 8 * k) := by
        rw [sext12_zero, BitVec.add_zero, hx6_3, hrt2 .x11 (by decide), hrt1 .x11,
            hregk .x11 (by decide), hr1 .x11 (by decide), hx11, h6_2, bv64_add]
      obtain ⟨t4, rt4, hpct4, hwr4, hfr4, hrt4⟩ :=
        step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpct3) hpct3
          hrem (by omega) h6_3
      obtain ⟨t5, rt5, hpct5, hmt5, hx5_5, hrt5⟩ :=
        step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpct4) hpct4
          (by decide)
          ((hrt4 .x5).trans ((hrt3 .x5 (by decide)).trans ((hrt2 .x5 (by decide)).trans ((hrt1 .x5).trans hx5k))))
          (by decide)
      obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ :=
        step_j_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpct5) hpct5
          (pcAt_jl base (by omega) (by decide) (by decide))
      have rstep := ((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6
      refine ⟨t6, (rk.thenDo (GuardedRunsLe.of_exact rstep)).mono (by omega) (by omega),
        hpct6, (hrt6 .x5).trans hx5_5,
        fun r hr => (hrt6 r).trans ((hrt5 r hr.1).trans ((hrt4 r).trans ((hrt3 r hr.2.1).trans
          ((hrt2 r hr.2.1).trans ((hrt1 r).trans (hregk r hr)))))),
        fun a ha hd => by
          have : rdW t6 a = rdW t4 a := by unfold rdW MachineState.getMem; rw [hmt6, hmt5]
          rw [this, hfr4 a ha (by omega)]
          have : rdW t3 a = rdW sk a := by unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1]
          rw [this]; exact hmemk a ha (by omega),
        fun j hj => by
          have : rdW t6 (rem + 8 * j) = rdW t4 (rem + 8 * j) := by unfold rdW MachineState.getMem; rw [hmt6, hmt5]
          rw [this]
          by_cases hjk : j = k
          · subst hjk; rw [hwr4, getReg_x0]
          · rw [hfr4 (rem + 8 * j) (by omega) (by omega)]
            have : rdW t3 (rem + 8 * j) = rdW sk (rem + 8 * j) := by unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1]
            rw [this]; exact hlok j (by omega)⟩
  obtain ⟨sr, rzr, hpcr, hx5r, hregr, hmemr, hlor⟩ := hzr (L + 1) le_rfl
  obtain ⟨s15, r15, hpc15, hm15, hr15⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpcr) hpcr
      (by rw [hx5r, hregr .x17 (by decide), hx17_1])
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨sf, rf, hpcf, hmf, hx15f, hrf⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpc15) hpc15 (by decide)
  have hx15_val : sf.getReg .x15 = BitVec.ofNat 64 (64 * L) := by
    rw [hx15f, hr15 .x14, hregr .x14 (by decide), hr1 .x14 (by decide), hx14]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
        show (6 : BitVec 6).toNat = 6 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  have hm_post : sf.mem = sr.mem := hmf.trans hm15
  have rtot := ((((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo rzq).thenDo
    (GuardedRunsLe.of_exact (r8.thenDo r9))).thenDo rzr).thenDo (GuardedRunsLe.of_exact (r15.thenDo rf))
  refine ⟨sf, rtot.mono (by omega) (by omega), hpcf, hx15_val,
    by rw [hrf .x17 (by decide), hr15 .x17, hregr .x17 (by decide), hx17_1],
    fun a ha hnq hnr => by
      have : rdW sf a = rdW sr a := by unfold rdW MachineState.getMem; rw [hm_post]
      rw [this, hmemr a ha (by omega)]
      have : rdW s9 a = rdW sq a := by unfold rdW MachineState.getMem; rw [hm9, hm8]
      rw [this, hmemq a ha (by omega)],
    fun r hr => (hrf r hr.2.1).trans ((hr15 r).trans ((hregr r hr.1).trans (hr1 r hr.2.2.2))),
    (getU_eq_zero_iff sf quot L).mpr fun j hj => by
      have : rdW sf (quot + 8 * j) = rdW sr (quot + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_post]
      rw [this, hmemr (quot + 8 * j) (by omega) (by rcases hdisj_qr with h | h <;> omega)]
      have : rdW s9 (quot + 8 * j) = rdW sq (quot + 8 * j) := by unfold rdW MachineState.getMem; rw [hm9, hm8]
      rw [this, hloq j hj],
    (getU_eq_zero_iff sf rem (L + 1)).mpr fun j hj => by
      have : rdW sf (rem + 8 * j) = rdW sr (rem + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_post]
      rw [this, hlor j hj]⟩

private theorem divU_iter_step {regions : MemoryRegions} {image : Image}
    {base quot rem num den L m : Nat} {s0 st : State}
    (hslice : SliceAt image base biDivUCode)
    (hquot : BufOk regions image quot L true)
    (hrem : BufOk regions image rem (L + 1) true)
    (hnum : BufOk regions image num L false)
    (hden : BufOk regions image den L false)
    (hdisj_qr : quot + 8 * L ≤ rem ∨ rem + 8 * (L + 1) ≤ quot)
    (hdisj_qn : quot + 8 * L ≤ num ∨ num + 8 * L ≤ quot)
    (hdisj_rn : rem + 8 * (L + 1) ≤ num ∨ num + 8 * L ≤ rem)
    (hdisj_qd : quot + 8 * L ≤ den ∨ den + 8 * L ≤ quot)
    (hdisj_rd : rem + 8 * (L + 1) ≤ den ∨ den + 8 * L ≤ rem)
    (hL : L < 2 ^ 56) (hm : m < 64 * L) (hden_pos : 0 < getU s0 den L)
    (hpc : st.pc = pcAt (base + 16))
    (hx15 : st.getReg .x15 = BitVec.ofNat 64 (m + 1))
    (hx17 : st.getReg .x17 = BitVec.ofNat 64 (L + 1))
    (hreg : ∀ r, IsDivPreserved r → st.getReg r = s0.getReg r)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 quot)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 rem)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 num)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 den)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 L)
    (hmem : ∀ a, a < 2 ^ 64 → (a + 8 ≤ quot ∨ quot + 8 * L ≤ a) →
      (a + 8 ≤ rem ∨ rem + 8 * (L + 1) ≤ a) → rdW st a = rdW s0 a)
    (hq_inv : getU st quot L = (getU s0 num L / 2 ^ (m + 1) / getU s0 den L) * 2 ^ (m + 1))
    (hr_inv : getU st rem (L + 1) = (getU s0 num L / 2 ^ (m + 1)) % getU s0 den L) :
    ∃ st' : State, GuardedRunsLe regions image st st' (35 * L + 47) (35 * L + 47) ∧
      st'.pc = pcAt (base + 16) ∧
      st'.getReg .x15 = BitVec.ofNat 64 m ∧
      st'.getReg .x17 = BitVec.ofNat 64 (L + 1) ∧
      (∀ r, IsDivPreserved r → st'.getReg r = s0.getReg r) ∧
      (∀ a, a < 2 ^ 64 → (a + 8 ≤ quot ∨ quot + 8 * L ≤ a) →
        (a + 8 ≤ rem ∨ rem + 8 * (L + 1) ≤ a) → rdW st' a = rdW s0 a) ∧
      getU st' quot L = (getU s0 num L / 2 ^ m / getU s0 den L) * 2 ^ m ∧
      getU st' rem (L + 1) = (getU s0 num L / 2 ^ m) % getU s0 den L := by
  have hnum_lt := hnum.lt_pow64
  have hden_lt := hden.lt_pow64
  -- Slice extraction for the 3 sub-blocks inside `biDivUCode`
  have hs_shl : SliceAt image (base + 25) divShl1Code :=
    hslice.of_subslice_eq (by decide) rfl
  have hs_cmp : SliceAt image (base + 36) divCmpGeCode :=
    hslice.of_subslice_eq (by decide) rfl
  have hs_sub : SliceAt image (base + 53) divSubSetBitCode :=
    hslice.of_subslice_eq (by decide) rfl
  -- Execute `divHeadCode` (9 steps: offsets 16..24)
  have hnz : st.getReg .x15 ≠ st.getReg .x0 := by
    rw [hx15, getReg_x0]; intro h; have := congrArg BitVec.toNat h
    rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
  obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
    step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpc) hpc hnz
  obtain ⟨t2, rt2, hpct2, hmt2, hx15_2, hrt2⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpct1) hpct1 (by decide)
  have h15_2 : t2.getReg .x15 = BitVec.ofNat 64 m := by
    rw [hx15_2, hrt1 .x15, hx15, bv64_sub_one (by omega) (by omega), Nat.add_sub_cancel]
  obtain ⟨t3, rt3, hpct3, hmt3, hx5_3, hrt3⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpct2) hpct2 (by decide)
  obtain ⟨t4, rt4, hpct4, hmt4, hx5_4, hrt4⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpct3) hpct3 (by decide)
  obtain ⟨t5, rt5, hpct5, hmt5, hx5_5, hrt5⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpct4) hpct4 (by decide)
  have h5_3 : t3.getReg .x5 = BitVec.ofNat 64 (m / 64) := by
    rw [hx5_3, h15_2]; exact bv64_srli6_div64 (by omega)
  have h5_4 : t4.getReg .x5 = BitVec.ofNat 64 (8 * (m / 64)) := by
    rw [hx5_4, h5_3]; exact slli3_eq_mul8 (by omega)
  have h5_5 : t5.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (num + 8 * (m / 64)) := by
    rw [sext12_zero, BitVec.add_zero, hx5_5, hrt4 .x12 (by decide), hrt3 .x12 (by decide),
        hrt2 .x12 (by decide), hrt1 .x12, hreg .x12 ⟨by decide, by decide, by decide, by decide⟩,
        hx12, h5_4, bv64_add]
  obtain ⟨t6, rt6, hpct6, hmt6, hx6_6, hrt6⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hpct5) hpct5
      hnum (by omega) h5_5 (by decide)
  obtain ⟨t7, rt7, hpct7, hmt7, hx7_7, hrt7⟩ :=
    step_andi_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hpct6) hpct6 (by decide)
  obtain ⟨t8, rt8, hpct8, hmt8, hx6_8, hrt8⟩ :=
    step_srl_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hpct7) hpct7 (by decide)
  obtain ⟨t9, rt9, hpct9, hmt9, hx6_9, hrt9⟩ :=
    step_andi_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hpct8) hpct8 (by decide)
  have hm9 : t9.mem = st.mem :=
    hmt9.trans (hmt8.trans (hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1)))))))
  have hbit_val : (getU s0 num L / 2 ^ m) % 2 = ((rdW s0 (num + 8 * (m / 64))).toNat / 2 ^ (m % 64)) % 2 := by
    set w := m / 64
    set bi := m % 64
    have hm_eq : m = 64 * w + bi := by omega
    rw [hm_eq, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    have hsp := getU_split_at s0 num L w (by omega)
    rw [hsp, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt (getU_lt s0 num w), Nat.zero_add]
    have hsp2 := getU_split_at s0 (num + 8 * w) (L - w) 1 (by omega)
    have h64 : 2 ^ (64 * 1) = 2 ^ (64 - bi) * 2 ^ bi := by
      rw [← Nat.pow_add, show 64 - bi + bi = 64 * 1 by omega]
    rw [hsp2, show getU s0 (num + 8 * w) 1 = (rdW s0 (num + 8 * w)).toNat by
          rw [getU_succ, getU_zero, Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.add_zero],
        h64, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2))]
    have heven : 2 ∣ 2 ^ (64 - bi) := by
      rw [show 64 - bi = (64 - bi - 1) + 1 by omega, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    obtain ⟨k, hk⟩ := heven
    rw [hk, show getU s0 (num + 8 * w + 8 * 1) (L - w - 1) * (2 * k) =
        2 * (getU s0 (num + 8 * w + 8 * 1) (L - w - 1) * k) by ring,
        Nat.add_mul_mod_self_left]
  set b := (getU s0 num L / 2 ^ m) % 2
  have hx6_val : t9.getReg .x6 = BitVec.ofNat 64 b := by
    have hnum_rd : rdW t5 (num + 8 * (m / 64)) = rdW s0 (num + 8 * (m / 64)) := by
      have : rdW t5 (num + 8 * (m / 64)) = rdW st (num + 8 * (m / 64)) := by
        unfold rdW MachineState.getMem; rw [hmt5, hmt4, hmt3, hmt2, hmt1]
      rw [this]
      exact hmem (num + 8 * (m / 64)) (by omega)
        (by rcases hdisj_qn with h | h <;> omega) (by rcases hdisj_rn with h | h <;> omega)
    have h7_val : (t7.getReg .x7).toNat % 64 = m % 64 := by
      rw [hx7_7, hrt6 .x15 (by decide), hrt5 .x15 (by decide), hrt4 .x15 (by decide),
          hrt3 .x15 (by decide), h15_2, bv64_andi63_mod64 (by omega),
          bv64_toNat_eq (by omega), Nat.mod_eq_of_lt (Nat.mod_lt m (by decide))]
    rw [hx6_9, hx6_8, hrt7 .x6 (by decide), hx6_6, hnum_rd, h7_val,
        bv64_andi1_eq_mod2, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← hbit_val]
  have hreg9 : ∀ r, IsDivPreserved r → t9.getReg r = s0.getReg r := fun r hr =>
    (hrt9 r hr.1.2.1).trans ((hrt8 r hr.1.2.1).trans ((hrt7 r hr.1.2.2.1).trans
      ((hrt6 r hr.1.2.1).trans ((hrt5 r hr.1.1).trans ((hrt4 r hr.1.1).trans
        ((hrt3 r hr.1.1).trans ((hrt2 r hr.2.1).trans ((hrt1 r).trans (hreg r hr)))))))))
  have hx15_9 : t9.getReg .x15 = BitVec.ofNat 64 m := by
    rw [hrt9 .x15 (by decide), hrt8 .x15 (by decide), hrt7 .x15 (by decide),
        hrt6 .x15 (by decide), hrt5 .x15 (by decide), hrt4 .x15 (by decide),
        hrt3 .x15 (by decide), h15_2]
  have hx17_9 : t9.getReg .x17 = BitVec.ofNat 64 (L + 1) := by
    rw [hrt9 .x17 (by decide), hrt8 .x17 (by decide), hrt7 .x17 (by decide),
        hrt6 .x17 (by decide), hrt5 .x17 (by decide), hrt4 .x17 (by decide),
        hrt3 .x17 (by decide), hrt2 .x17 (by decide), hrt1 .x17, hx17]
  -- Sub-block 1: `divShl1`
  have hrem_fit : getU t9 rem (L + 1) < 2 ^ (64 * L) := by
    have : getU t9 rem (L + 1) = getU st rem (L + 1) := getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm9]
    rw [this, hr_inv]
    exact Nat.lt_trans (Nat.mod_lt _ hden_pos) (getU_lt s0 den L)
  obtain ⟨u1, ru1, hpcu1, hmem_u1, hreg_u1, hrem_u1⟩ :=
    divShl1_spec hs_shl hrem hL (by omega : b ≤ 1) hrem_fit hpct9 hx6_val
      ((hreg9 .x11 ⟨by decide, by decide, by decide, by decide⟩).trans hx11) hx17_9
  have hrem_u1_eq : getU u1 rem (L + 1) = 2 * ((getU s0 num L / 2 ^ (m + 1)) % getU s0 den L) + b := by
    have hmt9 : getU t9 rem (L + 1) = getU st rem (L + 1) :=
      getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm9]
    rw [hrem_u1, hmt9, hr_inv]
  -- Sub-block 2: `divCmpGe`
  obtain ⟨u2, ru2, hpcu2, hmu2, hx16_u2, hreg_u2⟩ :=
    divCmpGe_spec hs_cmp hrem.toRead hden hL hpcu1
      ((hreg_u1 .x11 (by decide)).trans ((hreg9 .x11 ⟨by decide, by decide, by decide, by decide⟩).trans hx11))
      ((hreg_u1 .x13 (by decide)).trans ((hreg9 .x13 ⟨by decide, by decide, by decide, by decide⟩).trans hx13))
      ((hreg_u1 .x14 (by decide)).trans ((hreg9 .x14 ⟨by decide, by decide, by decide, by decide⟩).trans hx14))
  have hden_u1 : getU u1 den L = getU s0 den L := getU_congr fun j hj => by
    rw [hmem_u1 (den + 8 * j) (by omega) (by rcases hdisj_rd with h | h <;> omega)]
    have : rdW t9 (den + 8 * j) = rdW st (den + 8 * j) := by unfold rdW MachineState.getMem; rw [hm9]
    rw [this]; exact hmem (den + 8 * j) (by omega)
      (by rcases hdisj_qd with h | h <;> omega) (by rcases hdisj_rd with h | h <;> omega)
  have hrem_u2 : getU u2 rem (L + 1) = getU u1 rem (L + 1) :=
    getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmu2]
  have hden_u2 : getU u2 den L = getU s0 den L := by
    rw [← hden_u1]; exact getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmu2]
  have hquot_u2 : getU u2 quot L = getU st quot L := getU_congr fun j hj => by
    have hquot_lt := hquot.lt_pow64
    have : rdW u2 (quot + 8 * j) = rdW u1 (quot + 8 * j) := by unfold rdW MachineState.getMem; rw [hmu2]
    rw [this, hmem_u1 (quot + 8 * j) (by omega) (by rcases hdisj_qr with h | h <;> omega)]
    unfold rdW MachineState.getMem; rw [hm9]
  -- Bit `m` of `quot` is 0 because `2^(m+1) ∣ getU u2 quot L`
  have hqbit0 : ((rdW u2 (quot + 8 * (m / 64))).toNat / 2 ^ (m % 64)) % 2 = 0 := by
    have hdiv_q : 2 ^ (m + 1) ∣ getU u2 quot L := by
      rw [hquot_u2, hq_inv]; exact Nat.dvd_mul_left _ _
    have hbit_q : (getU u2 quot L / 2 ^ m) % 2 = ((rdW u2 (quot + 8 * (m / 64))).toNat / 2 ^ (m % 64)) % 2 := by
      set w := m / 64; set bi := m % 64
      rw [show m = 64 * w + bi by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
      rw [getU_split_at u2 quot L w (by omega), Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
          Nat.div_eq_of_lt (getU_lt u2 quot w), Nat.zero_add]
      have h64 : 2 ^ (64 * 1) = 2 ^ (64 - bi) * 2 ^ bi := by
        rw [← Nat.pow_add, show 64 - bi + bi = 64 * 1 by omega]
      rw [getU_split_at u2 (quot + 8 * w) (L - w) 1 (by omega),
          show getU u2 (quot + 8 * w) 1 = (rdW u2 (quot + 8 * w)).toNat by
            rw [getU_succ, getU_zero, Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.add_zero],
          h64, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2))]
      have heven : 2 ∣ 2 ^ (64 - bi) := by
        rw [show 64 - bi = (64 - bi - 1) + 1 by omega, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
      obtain ⟨k, hk⟩ := heven
      rw [hk, show getU u2 (quot + 8 * w + 8 * 1) (L - w - 1) * (2 * k) =
          2 * (getU u2 (quot + 8 * w + 8 * 1) (L - w - 1) * k) by ring,
          Nat.add_mul_mod_self_left]
    rw [← hbit_q]
    obtain ⟨t, ht⟩ := hdiv_q
    rw [ht, Nat.pow_succ, show 2 ^ m * 2 * t = (2 * t) * 2 ^ m by ring,
        Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 2))]
    omega
  -- Sub-block 3: `divSubSetBit`
  set ge : Bool := decide (getU s0 den L ≤ getU u1 rem (L + 1))
  have hx16_ge : u2.getReg .x16 = if ge then 1#64 else 0#64 := by
    rw [hx16_u2, hden_u1]; simp only [ge, decide_eq_true_eq]
  obtain ⟨u3, ru3, hpcu3, hmem_u3, hreg_u3, hrem_u3, hquot_u3⟩ :=
    divSubSetBit_spec hs_sub hquot hrem hden hdisj_qr hdisj_rd hL hm
      (fun hg => by rw [hrem_u2, hden_u2]; exact of_decide_eq_true hg)
      hqbit0 hpcu2
      ((hreg_u2 .x10 (by decide) (by decide)).trans ((hreg_u1 .x10 (by decide)).trans
        ((hreg9 .x10 ⟨by decide, by decide, by decide, by decide⟩).trans hx10)))
      ((hreg_u2 .x11 (by decide) (by decide)).trans ((hreg_u1 .x11 (by decide)).trans
        ((hreg9 .x11 ⟨by decide, by decide, by decide, by decide⟩).trans hx11)))
      ((hreg_u2 .x13 (by decide) (by decide)).trans ((hreg_u1 .x13 (by decide)).trans
        ((hreg9 .x13 ⟨by decide, by decide, by decide, by decide⟩).trans hx13)))
      ((hreg_u2 .x14 (by decide) (by decide)).trans ((hreg_u1 .x14 (by decide)).trans
        ((hreg9 .x14 ⟨by decide, by decide, by decide, by decide⟩).trans hx14)))
      ((hreg_u2 .x15 (by decide) (by decide)).trans ((hreg_u1 .x15 (by decide)).trans hx15_9))
      hx16_ge
  -- Jump back to 16 (offset 84)
  obtain ⟨sf, rj, hpcf, hmf, hrj⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslice (k := 84) (by decide) hpcu3) hpcu3
      (pcAt_jl base (by omega) (by decide) (by decide))
  -- Prove exact div/mod step invariant
  set N := getU s0 num L
  set D := getU s0 den L
  have hN_step : N / 2 ^ m = 2 * (N / 2 ^ (m + 1)) + b := by
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    have hdm := Nat.div_add_mod (N / 2 ^ m) 2
    dsimp only [b]; linarith
  have hstep_divmod :
      (if ge then getU u1 rem (L + 1) - D else getU u1 rem (L + 1)) = (N / 2 ^ m) % D ∧
      (if ge then getU st quot L + 2 ^ m else getU st quot L) = (N / 2 ^ m / D) * 2 ^ m := by
    have hdm1 := Nat.div_add_mod (N / 2 ^ (m + 1)) D
    have hrm1 := Nat.mod_lt (N / 2 ^ (m + 1)) hden_pos
    have hrem1_lt : getU u1 rem (L + 1) < 2 * D := by rw [hrem_u1_eq]; omega
    have hN_decomp : N / 2 ^ m = 2 * (N / 2 ^ (m + 1) / D) * D + getU u1 rem (L + 1) := by
      rw [hN_step, hrem_u1_eq]; linarith
    by_cases hge : D ≤ getU u1 rem (L + 1)
    · have hgt : ge = true := decide_eq_true hge
      simp only [hgt, ↓reduceIte]
      have hN_d : N / 2 ^ m = D * (2 * (N / 2 ^ (m + 1) / D) + 1) + (getU u1 rem (L + 1) - D) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm D]; omega
      have hlt_sub : getU u1 rem (L + 1) - D < D := by omega
      constructor
      · rw [hN_d, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_sub]
      · rw [hN_d, Nat.mul_add_div hden_pos, Nat.div_eq_of_lt hlt_sub, Nat.add_zero,
            hq_inv, Nat.pow_succ, Nat.add_mul, Nat.one_mul]; ring
    · have hgf : ge = false := decide_eq_false hge
      simp only [hgf, Bool.false_eq_true, ↓reduceIte]
      have hlt_r : getU u1 rem (L + 1) < D := by omega
      constructor
      · rw [hN_decomp, Nat.mul_comm _ D, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_r]
      · rw [hN_decomp, Nat.mul_comm _ D, Nat.mul_add_div hden_pos, Nat.div_eq_of_lt hlt_r, Nat.add_zero,
            hq_inv, Nat.pow_succ]; ring
  have rhead := (((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9
  have rtot := ((((GuardedRunsLe.of_exact rhead).thenDo ru1).thenDo ru2).thenDo ru3).thenDo (GuardedRunsLe.of_exact rj)
  refine ⟨sf, rtot.mono (by omega) (by omega), hpcf,
    (hrj .x15).trans ((hreg_u3 .x15 (by decide)).trans ((hreg_u2 .x15 (by decide) (by decide)).trans
      ((hreg_u1 .x15 (by decide)).trans hx15_9))),
    (hrj .x17).trans ((hreg_u3 .x17 (by decide)).trans ((hreg_u2 .x17 (by decide) (by decide)).trans
      ((hreg_u1 .x17 (by decide)).trans hx17_9))),
    fun r hr => (hrj r).trans ((hreg_u3 r hr.1).trans ((hreg_u2 r hr.1 hr.2.2.1).trans
      ((hreg_u1 r hr.1).trans (hreg9 r hr)))),
    fun a ha hnq hnr => by
      have : rdW sf a = rdW u3 a := by unfold rdW MachineState.getMem; rw [hmf]
      rw [this, hmem_u3 a ha hnq hnr]
      have : rdW u2 a = rdW u1 a := by unfold rdW MachineState.getMem; rw [hmu2]
      rw [this, hmem_u1 a ha (by omega)]
      have : rdW t9 a = rdW st a := by unfold rdW MachineState.getMem; rw [hm9]
      rw [this]; exact hmem a ha hnq hnr,
    by
      have : getU sf quot L = getU u3 quot L := getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf]
      rw [this, hquot_u3, hquot_u2]; exact hstep_divmod.2,
    by
      have : getU sf rem (L + 1) = getU u3 rem (L + 1) := getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf]
      rw [this, hrem_u3, hrem_u2, hden_u2]; exact hstep_divmod.1⟩

/-- Complete relocatable specification of `biDivUCode` (86 instrs, leaf):
exact unsigned `L`-limb quotient and remainder (`getU sf quot L = N / D`, `getU sf rem L = N % D`,
`rdW sf (rem + 8*L) = 0#64`), preserving `IsCalleeSaved` and `x10..x14`. -/
theorem biDivU_spec {regions : MemoryRegions} {image : Image}
    {base quot rem num den L ret : Nat} {s0 : State}
    (hslice : SliceAt image base biDivUCode)
    (hquot : BufOk regions image quot L true)
    (hrem : BufOk regions image rem (L + 1) true)
    (hnum : BufOk regions image num L false)
    (hden : BufOk regions image den L false)
    (hdisj_qr : quot + 8 * L ≤ rem ∨ rem + 8 * (L + 1) ≤ quot)
    (hdisj_qn : quot + 8 * L ≤ num ∨ num + 8 * L ≤ quot)
    (hdisj_rn : rem + 8 * (L + 1) ≤ num ∨ num + 8 * L ≤ rem)
    (hdisj_qd : quot + 8 * L ≤ den ∨ den + 8 * L ≤ quot)
    (hdisj_rd : rem + 8 * (L + 1) ≤ den ∨ den + 8 * L ≤ rem)
    (hL1 : 1 ≤ L) (hL : L < 2 ^ 56) (hden_pos : 0 < getU s0 den L)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 quot)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 rem)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 num)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 den)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 L) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf
        (64 * L * (35 * L + 47) + 12 * L + 14) (64 * L * (35 * L + 47) + 12 * L + 14) ∧
      sf.pc = pcAt ret ∧
      (∀ a, a < 2 ^ 64 → (a + 8 ≤ quot ∨ quot + 8 * L ≤ a) →
        (a + 8 ≤ rem ∨ rem + 8 * (L + 1) ≤ a) → rdW sf a = rdW s0 a) ∧
      (∀ r, IsDivPreserved r → sf.getReg r = s0.getReg r) ∧
      getU sf quot L = getU s0 num L / getU s0 den L ∧
      getU sf rem L = getU s0 num L % getU s0 den L ∧
      rdW sf (rem + 8 * L) = 0#64 := by
  have hs_init : SliceAt image base divInitCode := by
    have h : SliceAt image (base + 0) divInitCode := hslice.of_subslice_eq (by decide) rfl
    simpa only [Nat.add_zero] using h
  obtain ⟨s16, rinit, hpc16, hx15_16, hx17_16, hmem16, hreg16, hq16, hr16⟩ :=
    divInit_spec hs_init hquot hrem hdisj_qr hL hpc hx10 hx11 hx14
  let Inv : Nat → State → Prop := fun m st =>
    st.pc = pcAt (base + 16) ∧
    st.getReg .x15 = BitVec.ofNat 64 m ∧
    st.getReg .x17 = BitVec.ofNat 64 (L + 1) ∧
    (∀ r, IsDivPreserved r → st.getReg r = s0.getReg r) ∧
    (∀ a, a < 2 ^ 64 → (a + 8 ≤ quot ∨ quot + 8 * L ≤ a) →
      (a + 8 ≤ rem ∨ rem + 8 * (L + 1) ≤ a) → rdW st a = rdW s0 a) ∧
    getU st quot L = (getU s0 num L / 2 ^ m / getU s0 den L) * 2 ^ m ∧
    getU st rem (L + 1) = (getU s0 num L / 2 ^ m) % getU s0 den L
  have hN0 : getU s0 num L / 2 ^ (64 * L) = 0 := Nat.div_eq_of_lt (getU_lt s0 num L)
  have h0 : Inv (64 * L) s16 := ⟨hpc16, hx15_16, hx17_16, hreg16, hmem16,
    by rw [hq16, hN0, Nat.zero_div, Nat.zero_mul],
    by rw [hr16, hN0, Nat.zero_mod]⟩
  have hdown : ∀ n ≤ 64 * L, ∀ st, Inv n st →
      ∃ sf, GuardedRunsLe regions image st sf (n * (35 * L + 47)) (n * (35 * L + 47)) ∧ Inv 0 sf := by
    intro n
    induction n with
    | zero => intro _ st hst; exact ⟨st, by rw [Nat.zero_mul]; exact GuardedRunsLe.zero _ _ _, hst⟩
    | succ m ih =>
      intro hm st ⟨hpcm, hx15m, hx17m, hregm, hmemm, hqm, hrm⟩
      obtain ⟨st1, r1, hpc1, hx15_1, hx17_1, hreg1, hmem1, hq1, hr1⟩ :=
        divU_iter_step hslice hquot hrem hnum hden hdisj_qr hdisj_qn hdisj_rn hdisj_qd hdisj_rd
          hL (by omega) hden_pos hpcm hx15m hx17m hregm hx10 hx11 hx12 hx13 hx14 hmemm hqm hrm
      obtain ⟨sf, rf, hinv0⟩ := ih (by omega) st1 ⟨hpc1, hx15_1, hx17_1, hreg1, hmem1, hq1, hr1⟩
      exact ⟨sf, (r1.thenDo rf).mono (le_of_eq (by ring)) (le_of_eq (by ring)), hinv0⟩
  obtain ⟨s0f, rloop, hpc0f, hx15_0f, _, hreg0f, hmem0f, hq0f, hr0f⟩ := hdown (64 * L) le_rfl s16 h0
  obtain ⟨s85, r85, hpc85, hm85, hr85⟩ :=
    step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpc0f) hpc0f
      (by rw [hx15_0f, getReg_x0]) (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨sf, rret, hpcf, hmf, hrf⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 85) (by decide) hpc85) hpc85
      ((hr85 .x1).trans ((hreg0f .x1 ⟨by decide, by decide, by decide, by decide⟩).trans hra)) hret
  have hm_sf : sf.mem = s0f.mem := hmf.trans hm85
  have hrem_full : getU sf rem (L + 1) = getU s0 num L % getU s0 den L := by
    have : getU sf rem (L + 1) = getU s0f rem (L + 1) := getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_sf]
    rw [this, hr0f, Nat.pow_zero, Nat.div_one]
  have htop0 : rdW sf (rem + 8 * L) = 0#64 := by
    have hlt := Nat.lt_trans (Nat.mod_lt (getU s0 num L) hden_pos) (getU_lt s0 den L)
    rw [← hrem_full, getU_succ] at hlt
    apply BitVec.eq_of_toNat_eq; rw [show (0#64).toNat = 0 from rfl]
    by_contra hne
    have hge : 2 ^ (64 * L) ≤ (rdW sf (rem + 8 * L)).toNat * 2 ^ (64 * L) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hrem_L : getU sf rem L = getU s0 num L % getU s0 den L := by
    rw [← hrem_full, getU_succ, htop0, show (0#64).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero]
  have rtot := (rinit.thenDo rloop).thenDo (GuardedRunsLe.of_exact (r85.thenDo rret))
  refine ⟨sf, rtot.mono (by omega) (by omega), hpcf,
    fun a ha hnq hnr => by
      have : rdW sf a = rdW s0f a := by unfold rdW MachineState.getMem; rw [hm_sf]
      rw [this]; exact hmem0f a ha hnq hnr,
    fun r hr => (hrf r).trans ((hr85 r).trans (hreg0f r hr)),
    by
      have : getU sf quot L = getU s0f quot L := getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_sf]
      rw [this, hq0f, Nat.pow_zero, Nat.div_one, Nat.mul_one],
    hrem_L, htop0⟩

-- =====================================================================

end Submission.Step0
