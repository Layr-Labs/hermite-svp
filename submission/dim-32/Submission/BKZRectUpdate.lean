import Submission.BKZRectTransfer
namespace HermiteSVP.Gen
open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP
set_option maxHeartbeats 0
def RectUpdbMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (a : Nat) : Prop :=
  a = lay.sb + 232 ∨ MulsHdr lay.sb a ∨
  InRange a lay.tb (lay.tb + 11 * (8 * FP_L_BTMP)) ∨
  InRange a (lay.slot 14) (lay.slot 18) ∨
  InRange a lay.btmpBase lay.dBase

/-- Memory frame for `fl_rect_updm` (`1096..1137`): touches only `sb+80`, `MulsHdr`, `slot 9..17`, and `MU_row[0..j-1]`. -/
def RectUpdmMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (j : Nat) (a : Nat) : Prop :=
  a = lay.sb + 80 ∨ MulsHdr lay.sb a ∨
  InRange a (lay.slot 9) (lay.slot 18) ∨
  InRange a lay.muRowBase (lay.muRowAddr j)

/-- Body memory frame for `fl_sr` (leaves `sb + 72` untouched for the `j` decrement at `1138`). -/
def RectSRBodyMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (a : Nat) : Prop :=
  a = lay.sb + 80 ∨ a = lay.sb + 232 ∨ MulsHdr lay.sb a ∨
  InRange a lay.tb (lay.slot 20) ∨
  InRange a lay.btmpBase lay.dBase ∨
  InRange a lay.muRowBase lay.muBase

/-- Memory frame for `fl_sr` (`1008..1141`): leaves `B`, `D`, `MU`, `T_ONE`, and `sb+0,64,96..120` untouched. -/
def RectSRMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (a : Nat) : Prop :=
  a = lay.sb + 72 ∨ RectSRBodyMod lay a

theorem not_rectSRBodyMod_sb72 {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) : ¬RectSRBodyMod lay (lay.sb + 72) := by
  intro h
  simp only [RectSRBodyMod, MulsHdr, InRange, RectLayout.slot, RectLayout.muRowBase, RectLayout.rBase,
    RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at h
  rcases h with h|h|h|h|h|h <;> omega

theorem not_rectUpdbMod_slot4 {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (p : FPParams) {t : Nat} (ht : t < FP_L_W) :
    ¬RectUpdbMod lay (lay.slot 4 + 8 * t) := by
  intro h
  have h11 : 11 * FP_L_BTMP ≤ 4 * FP_L_W := p.h11Btmp_le_4W
  simp only [RectUpdbMod, MulsHdr, InRange, RectLayout.slot, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at h
  rcases h with h|h|h|h|h <;> omega

theorem not_rectSRMod_hdr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) {off : Nat}
    (hoff : off = 0 ∨ off = 64 ∨ off = 96 ∨ off = 104 ∨ off = 112 ∨ off = 120) :
    ¬RectSRMod lay (lay.sb + off) := by
  intro h
  simp only [RectSRMod, RectSRBodyMod, MulsHdr, InRange, RectLayout.slot, RectLayout.muRowBase, RectLayout.rBase,
    RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at h
  rcases h with h|h|h|h|h|h|h
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases h with h|h|h|h <;> rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem not_rectSRMod_tone {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) {t : Nat} (ht : t < FP_L_W) :
    ¬RectSRMod lay (lay.slot 20 + 8 * t) := by
  intro h
  simp only [RectSRMod, RectSRBodyMod, MulsHdr, InRange, RectLayout.slot, RectLayout.muRowBase, RectLayout.rBase,
    RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at h
  rcases h with h|h|h|h|h|h|h
  · omega
  · omega
  · omega
  · rcases h with h|h|h|h <;> omega
  · omega
  · omega
  · omega

theorem not_rectSRMod_bAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) {r c t : Nat} (hr : r < k+1) (hc : c < k) (ht : t < FP_L_B) :
    ¬RectSRMod lay (lay.bAddr r c + 8 * t) := by
  intro h
  have hrc : r * k + c + 1 ≤ (k+1) * k := by
    have : r * k + k ≤ (k+1) * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
    omega
  have h1 : (r * k + c) * FP_L_B + t < (k+1) * k * FP_L_B := by
    have := Nat.mul_le_mul_right FP_L_B hrc; rw [Nat.add_mul, one_mul] at this; omega
  have hlo : lay.bBase ≤ lay.bAddr r c + 8 * t := by simp only [RectLayout.bAddr]; omega
  have hhi : lay.bAddr r c + 8 * t < lay.btmpBase := by
    have heq : lay.bAddr r c + 8 * t = lay.bBase + 8 * ((r * k + c) * FP_L_B + t) := by
      simp only [RectLayout.bAddr, RectLayout.bStride]; ring
    have heq2 : lay.btmpBase = lay.bBase + 8 * ((k+1) * k * FP_L_B) := by
      simp only [RectLayout.btmpBase, RectLayout.bStride]; ring
    omega
  have hbtmp_le : lay.btmpBase ≤ lay.muRowBase := by
    simp only [RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase]; omega
  simp only [RectSRMod, RectSRBodyMod, MulsHdr, InRange, RectLayout.slot, RectLayout.bBase, RectLayout.tb] at h hlo
  rcases h with h|h|h|h|h|h|h
  · omega
  · omega
  · omega
  · rcases h with h|h|h|h <;> omega
  · omega
  · omega
  · omega

theorem not_rectSRMod_muAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) {a b t : Nat} :
    ¬RectSRMod lay (lay.muAddr a b + 8 * t) := by
  intro h
  have hlo : lay.muBase ≤ lay.muAddr a b + 8 * t := by simp only [RectLayout.muAddr]; omega
  have hd_le : lay.dBase ≤ lay.muBase := by
    simp only [RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase]; omega
  have hslot_le : lay.slot 20 ≤ lay.muBase := by
    simp only [RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase,
      RectLayout.btmpBase, RectLayout.bBase, RectLayout.slot]; omega
  have hsb_le : lay.sb + 256 ≤ lay.muBase := by
    simp only [RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase,
      RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega
  simp only [RectSRMod, RectSRBodyMod, MulsHdr, InRange] at h
  rcases h with h|h|h|h|h|h|h
  · omega
  · omega
  · omega
  · rcases h with h|h|h|h <;> omega
  · omega
  · omega
  · omega

theorem not_rectSRMod_dAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) {j t : Nat} (hj : j < k+1) (ht : t < FP_L_W) :
    ¬RectSRMod lay (lay.dAddr j + 8 * t) := by
  intro h
  have hlo : lay.dBase ≤ lay.dAddr j + 8 * t := by simp only [RectLayout.dAddr]; omega
  have hhi : lay.dAddr j + 8 * t < lay.muRowBase := by
    have h1 : (j + 1) * (8 * FP_L_W) ≤ (k+1) * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, one_mul] at h1
    simp only [RectLayout.dAddr, RectLayout.muRowBase, RectLayout.rBase]; omega
  have hslot_le : lay.slot 20 ≤ lay.dBase := by
    simp only [RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.slot]; omega
  have hsb_le : lay.sb + 256 ≤ lay.dBase := by
    simp only [RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega
  simp only [RectSRMod, RectSRBodyMod, MulsHdr, InRange] at h
  rcases h with h|h|h|h|h|h|h
  · omega
  · omega
  · omega
  · rcases h with h|h|h|h <;> omega
  · omega
  · omega
  · omega

private theorem fl_rect_updb_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (p : FPParams) (B : Fin (k+1) → Fin k → Int)
    {j : Nat} (hj : j < k+1) (q : Int) (btmp0 : Fin k → Int)
    (hprod_fit : ∀ c : Fin k, -(2 ^ (64 * FP_L_BTMP - 1) : Int) ≤ q * B ⟨j, hj⟩ c ∧
      q * B ⟨j, hj⟩ c < 2 ^ (64 * FP_L_BTMP - 1))
    (hres_fit : ∀ c : Fin k, -(2 ^ (64 * FP_L_BTMP - 1) : Int) ≤ btmp0 c - q * B ⟨j, hj⟩ c ∧
      btmp0 c - q * B ⟨j, hj⟩ c < 2 ^ (64 * FP_L_BTMP - 1)) :
    ∀ (rem c : Nat) (s : State),
      (hcr : c + rem = k) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 2069) →
      RectRegs lay s →
      rdW s (lay.sb + 72) = BitVec.ofNat 64 j →
      rdW s (lay.sb + 232) = BitVec.ofNat 64 c →
      getS s (lay.slot 13) FP_L_BTMP = q →
      (∀ r u (hr : r < k+1) (hu : u < k), getS s (lay.bAddr r u) FP_L_B = B ⟨r, hr⟩ ⟨u, hu⟩) →
      (∀ t (ht : t < c), getS s (lay.btmpAddr t) FP_L_BTMP = btmp0 ⟨t, by omega⟩ - q * B ⟨j, hj⟩ ⟨t, by omega⟩) →
      (∀ t (_ht1 : c ≤ t) (ht2 : t < k), getS s (lay.btmpAddr t) FP_L_BTMP = btmp0 ⟨t, ht2⟩) →
      ∃ sf : State, GuardedRunsLe regions s sf
          (rem * (50 + (7 + 9 * FP_L_BTMP) + (120 + 64 * FP_L_BTMP + FP_L_BTMP * (13 + 21 * FP_L_BTMP)) + (4 + 15 * FP_L_BTMP)) + 2)
          (rem * (50 + (7 + 9 * FP_L_BTMP) + (120 + 64 * FP_L_BTMP + FP_L_BTMP * (13 + 21 * FP_L_BTMP)) + (4 + 15 * FP_L_BTMP)) + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 2110) ∧
        RectRegs lay sf ∧
        MemExcept s sf (RectUpdbMod lay) ∧
        (∀ t (ht : t < k), getS sf (lay.btmpAddr t) FP_L_BTMP = btmp0 ⟨t, ht⟩ - q * B ⟨j, hj⟩ ⟨t, ht⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs72r := hhdr.toRead.word (show 9 < 32 by decide)
  have hs232r := hhdr.toRead.word (show 29 < 32 by decide)
  have hs232w := hhdr.word (show 29 < 32 by decide)
  have hk_lt63 : k < 2 ^ 63 := by have := lay.hkRows; have := p.hN_lt; omega
  have hBtmp_pos : 0 < FP_L_BTMP := by have := p.hLB_pos; have := p.hLB_lt_Btmp; omega
  have hBtmp_le_W : FP_L_BTMP ≤ FP_L_W := p.hLBtmp_le_W
  have hslot13_ok : BufOk regions (lay.slot 13) FP_L_BTMP true :=
    (lay.slot_ok (idx := 13) (w := 1) (by decide)).sub (off := 0) (n := FP_L_BTMP) (by omega) |> fun h => by simpa using h
  have hslot14_ok : BufOk regions (lay.slot 14) FP_L_BTMP true :=
    (lay.slot_ok (idx := 14) (w := 1) (by decide)).sub (off := 0) (n := FP_L_BTMP) (by omega) |> fun h => by simpa using h
  have hslot16_ok : BufOk regions (lay.slot 16) (2 * FP_L_BTMP) true :=
    (lay.slot_ok (idx := 16) (w := 2) (by decide)).sub (off := 0) (n := 2 * FP_L_BTMP) (by omega) |> fun h => by simpa using h
  have hslot16_1_ok : BufOk regions (lay.slot 16) FP_L_BTMP true :=
    (hslot16_ok.sub (off := 0) (n := FP_L_BTMP) (by omega)) |> fun h => by simpa using h
  have htb_sa_ok : BufOk regions (lay.tb + 9 * (8 * FP_L_BTMP)) FP_L_BTMP true := by
    have h := (lay.slot_ok (idx := 0) (w := 11) (by decide)).sub (off := 9 * FP_L_BTMP) (n := FP_L_BTMP) (by omega)
    have haddr : lay.slot 0 + 8 * (9 * FP_L_BTMP) = lay.tb + 9 * (8 * FP_L_BTMP) := by
      simp only [RectLayout.slot]; ring
    rwa [haddr] at h
  have htb_sb_ok : BufOk regions (lay.tb + 10 * (8 * FP_L_BTMP)) FP_L_BTMP true := by
    have h := (lay.slot_ok (idx := 0) (w := 11) (by decide)).sub (off := 10 * FP_L_BTMP) (n := FP_L_BTMP) (by omega)
    have haddr : lay.slot 0 + 8 * (10 * FP_L_BTMP) = lay.tb + 10 * (8 * FP_L_BTMP) := by
      simp only [RectLayout.slot]; ring
    rwa [haddr] at h
  intro rem
  induction rem with
  | zero =>
    intro c s hc hpc hregs _ h232 _ _ hdone _
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 2069) (addr := lay.sb + 232) (by omega) hpc dec_2069
      (by rw [hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 2070) (target := 2110) (by omega) hpc1 dec_2070
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx5_1, h232, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_bge_true_of_ge (i := c) (L := k) (by omega) (by omega), hpc1]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s1.setPC) (pc_branch_fwd (idx := 2070) (off := 160) (target := 2110) (by decide) (by omega)))
    refine ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
      hpc2, RectRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr2 r).trans (hr1 r hne5)) hregs,
      MemExcept.of_mem_eq (hm2.trans hm1) _, fun t ht => by
        rw [getS_of_mem_eq (hm2.trans hm1) _ _]
        exact hdone t (by omega)⟩
  | succ rem ih =>
    intro c s hc hpc hregs h72 h232 hq_mem hB_mem hdone hrem
    have hck : c < k := by omega
    have hbtmp_ok := lay.btmpAddr_ok hck
    have hb_ok := lay.bAddr_ok hj hck
    -- 1055..1056: LD x5, 232(x21); BGE x5, x8, fl_rect_updb_d (not taken)
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 2069) (addr := lay.sb + 232) (by omega) hpc dec_2069
      (by rw [hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 2070) (target := 2071) (by omega) hpc1 dec_2070
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h232, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_bge_false_of_lt hck hk_lt63, hpc1, pc_add4]; rfl)
    -- 1057..1062: x11 = bAddr j c
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 2071) (addr := lay.sb + 72) (by omega) hpc2 dec_2071
      (by rw [(hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21), show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    have h72_2 : rdW s2 (lay.sb + 72) = BitVec.ofNat 64 j := by
      simp only [rdW, MachineState.getMem, hm2, hm1]; exact h72
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_mul_nat_ex (idx := 2072) (rd := .x6)
      (by omega) hpc3 dec_2072 (hx6_3.trans h72_2)
      ((hr3 .x27 (by decide)).trans ((hr2 .x27).trans ((hr1 .x27 (by decide)).trans hregs.hx27))) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_add_nat_ex (idx := 2073) (rd := .x6)
      (by omega) hpc4 dec_2073
      ((hr4 .x19 (by decide)).trans ((hr3 .x19 (by decide)).trans ((hr2 .x19).trans ((hr1 .x19 (by decide)).trans hregs.hx19))))
      hx6_4 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_li_nat_ex (idx := 2074) (rd := .x7) (rd_nat := 8 * FP_L_B)
      (by omega) hpc5 dec_2074 (by decide) (by decide) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ := step_mul_nat_ex (idx := 2075) (rd := .x7)
      (by omega) hpc6 dec_2075
      ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5).trans (hx5_1.trans h232))))))
      hx7_6 (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx11_8, hr8⟩ := step_add_nat_ex (idx := 2076) (rd := .x11)
      (by omega) hpc7 dec_2076 ((hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans hx6_5)) hx7_7 (by decide)
    -- 1063..1068: bi_sext(slot 14, bAddr j c, FP_L_B, FP_L_BTMP)
    obtain ⟨s9, r9, hpc9, hm9, hx10_9, hr9⟩ := step_li_nat_ex (idx := 2077) (rd := .x10) (rd_nat := 14)
      (by omega) hpc8 dec_2077 (by decide) (by decide) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx10_10, hr10⟩ := step_mul_nat_ex (idx := 2078) (rd := .x10)
      (by omega) hpc9 dec_2078 hx10_9
      ((hr9 .x18 (by decide)).trans ((hr8 .x18 (by decide)).trans ((hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18).trans ((hr1 .x18 (by decide)).trans hregs.hx18))))))))) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx10_11, hr11⟩ := step_add_nat_ex (idx := 2079) (rd := .x10)
      (by omega) hpc10 dec_2079
      ((hr10 .x22 (by decide)).trans ((hr9 .x22 (by decide)).trans ((hr8 .x22 (by decide)).trans ((hr7 .x22 (by decide)).trans ((hr6 .x22 (by decide)).trans ((hr5 .x22 (by decide)).trans ((hr4 .x22 (by decide)).trans ((hr3 .x22 (by decide)).trans ((hr2 .x22).trans ((hr1 .x22 (by decide)).trans hregs.hx22))))))))))
      hx10_10 (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx12_12, hr12⟩ := step_li_nat_ex (idx := 2080) (rd := .x12) (rd_nat := FP_L_B)
      (by omega) hpc11 dec_2080 (by decide) (by decide) (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx13_13, hr13⟩ := step_li_nat_ex (idx := 2081) (rd := .x13) (rd_nat := FP_L_BTMP)
      (by omega) hpc12 dec_2081 (by decide) (by decide) (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx1_14, hr14⟩ := step_jal_ex (regions := regions) (s := s13)
      (idx := 2082) (target := 773) (rd := .x1) (by omega) hpc13 dec_2082
      (pc_jal_bwd (idx := 2082) (off := 2091916) (target := 773) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm14_s : s14.mem = s.mem :=
      hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))))
    obtain ⟨s15, r15, hpc15, hreg15, hmem15, _, hsext15, _⟩ := run_bi_sext (regions := regions) (s := s14)
      (dst := lay.slot 14) (src := lay.bAddr j c) (Ls := FP_L_B) (Ld := FP_L_BTMP) (ret := 2083)
      hslot14_ok hb_ok.toRead
      (Or.inr (Or.inl (by simp only [RectLayout.slot, RectLayout.bAddr, RectLayout.bBase]; omega)))
      p.hLB_pos hBtmp_pos (by have := p.hW_lt; have := p.hLB_lt_Btmp; omega) (by have := p.hW_lt; omega)
      (by omega) hpc14 hx1_14
      ((hr14 .x10 (by decide)).trans ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans hx10_11)))
      ((hr14 .x11 (by decide)).trans ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans hx11_8))))))
      ((hr14 .x12 (by decide)).trans ((hr13 .x12 (by decide)).trans hx12_12))
      ((hr14 .x13 (by decide)).trans hx13_13)
    have hregs14 : RectRegs lay s14 :=
      RectRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr14 r hne.2.2.2.2.2.2.2).trans ((hr13 r hne.2.2.2.2.2.2.1).trans ((hr12 r hne.2.2.2.2.2.1).trans
          ((hr11 r hne.2.2.2.1).trans ((hr10 r hne.2.2.2.1).trans ((hr9 r hne.2.2.2.1).trans
            ((hr8 r hne.2.2.2.2.1).trans ((hr7 r hne.2.2.1).trans ((hr6 r hne.2.2.1).trans
              ((hr5 r hne.2.1).trans ((hr4 r hne.2.1).trans ((hr3 r hne.2.1).trans
                ((hr2 r).trans (hr1 r hne.1)))))))))))))) hregs
    have hregs15 : RectRegs lay s15 := RectRegs.of_leaf hreg15 hregs14
    -- 1069..1081: bi_mul_s(slot 16, slot 13, slot 14, FP_L_BTMP) with x18 = 8*FP_L_BTMP, then SLLI x18, x9, 3
    obtain ⟨m1, rm1, hpcm1, hmm1, hx10_m1, hrm1⟩ := step_li_nat_ex (idx := 2083) (rd := .x10) (rd_nat := 16)
      (by omega) hpc15 dec_2083 (by decide) (by decide) (by decide)
    obtain ⟨m2, rm2, hpcm2, hmm2, hx10_m2, hrm2⟩ := step_mul_nat_ex (idx := 2084) (rd := .x10)
      (by omega) hpcm1 dec_2084 hx10_m1 ((hrm1 .x18 (by decide)).trans hregs15.hx18) (by decide)
    obtain ⟨m3, rm3, hpcm3, hmm3, hx10_m3, hrm3⟩ := step_add_nat_ex (idx := 2085) (rd := .x10)
      (by omega) hpcm2 dec_2085 ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans hregs15.hx22)) hx10_m2 (by decide)
    obtain ⟨m4, rm4, hpcm4, hmm4, hx11_m4, hrm4⟩ := step_li_nat_ex (idx := 2086) (rd := .x11) (rd_nat := 13)
      (by omega) hpcm3 dec_2086 (by decide) (by decide) (by decide)
    obtain ⟨m5, rm5, hpcm5, hmm5, hx11_m5, hrm5⟩ := step_mul_nat_ex (idx := 2087) (rd := .x11)
      (by omega) hpcm4 dec_2087 hx11_m4 ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans hregs15.hx18)))) (by decide)
    obtain ⟨m6, rm6, hpcm6, hmm6, hx11_m6, hrm6⟩ := step_add_nat_ex (idx := 2088) (rd := .x11)
      (by omega) hpcm5 dec_2088 ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans hregs15.hx22))))) hx11_m5 (by decide)
    obtain ⟨m7, rm7, hpcm7, hmm7, hx12_m7, hrm7⟩ := step_li_nat_ex (idx := 2089) (rd := .x12) (rd_nat := 14)
      (by omega) hpcm6 dec_2089 (by decide) (by decide) (by decide)
    obtain ⟨m8, rm8, hpcm8, hmm8, hx12_m8, hrm8⟩ := step_mul_nat_ex (idx := 2090) (rd := .x12)
      (by omega) hpcm7 dec_2090 hx12_m7 ((hrm7 .x18 (by decide)).trans ((hrm6 .x18 (by decide)).trans ((hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans hregs15.hx18))))))) (by decide)
    obtain ⟨m9, rm9, hpcm9, hmm9, hx12_m9, hrm9⟩ := step_add_nat_ex (idx := 2091) (rd := .x12)
      (by omega) hpcm8 dec_2091 ((hrm8 .x22 (by decide)).trans ((hrm7 .x22 (by decide)).trans ((hrm6 .x22 (by decide)).trans ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans hregs15.hx22)))))))) hx12_m8 (by decide)
    obtain ⟨m10, rm10, hpcm10, hmm10, hx13_m10, hrm10⟩ := step_li_nat_ex (idx := 2092) (rd := .x13) (rd_nat := FP_L_BTMP)
      (by omega) hpcm9 dec_2092 (by decide) (by decide) (by decide)
    obtain ⟨m11, rm11, hpcm11, hmm11, hx18_m11, hrm11⟩ := step_li_nat_ex (idx := 2093) (rd := .x18) (rd_nat := 8 * FP_L_BTMP)
      (by omega) hpcm10 dec_2093 (by decide) (by decide) (by decide)
    obtain ⟨m12, rm12, hpcm12, hmm12, hx1_m12, hrm12⟩ := step_jal_ex (regions := regions) (s := m11)
      (idx := 2094) (target := 269) (rd := .x1) (by omega) hpcm11 dec_2094
      (pc_jal_bwd (idx := 2094) (off := 2089852) (target := 269) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm_m12_15 : m12.mem = s15.mem :=
      hmm12.trans (hmm11.trans (hmm10.trans (hmm9.trans (hmm8.trans (hmm7.trans (hmm6.trans (hmm5.trans (hmm4.trans (hmm3.trans (hmm2.trans hmm1))))))))))
    have hcs_m12_no18 : ∀ r, IsCalleeSaved r → r ≠ .x18 → r ≠ .x1 → m12.getReg r = s15.getReg r := fun r hr hne18 hne1 => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrm12 r hne1).trans ((hrm11 r hne18).trans ((hrm10 r hne.2.2.2).trans ((hrm9 r hne.2.2.1).trans
        ((hrm8 r hne.2.2.1).trans ((hrm7 r hne.2.2.1).trans ((hrm6 r hne.2.1).trans ((hrm5 r hne.2.1).trans
          ((hrm4 r hne.2.1).trans ((hrm3 r hne.1).trans ((hrm2 r hne.1).trans (hrm1 r hne.1)))))))))))
    obtain ⟨m13, rm13, hpcm13, hreg_m13, hmem_m13, hmul_m13⟩ := run_bi_mul_s (regions := regions) (s := m12)
      (dst := lay.slot 16) (pa := lay.slot 13) (pb := lay.slot 14) (L := FP_L_BTMP)
      (sb := lay.sb) (tb := lay.tb) (ret := 2095)
      hslot16_ok hslot13_ok.toRead hslot14_ok.toRead htb_sa_ok htb_sb_ok hhdr
      hBtmp_pos (by have := p.hW_lt; omega) (by omega)
      (Or.inr (by simp only [RectLayout.slot]; omega))
      (Or.inl (by simp only [RectLayout.slot]; omega))
      (Or.inl (by simp only [RectLayout.slot]; omega))
      (Or.inl (by simp only [RectLayout.slot]; omega))
      (Or.inr (by simp only [RectLayout.tb]; omega))
      (Or.inr (by simp only [RectLayout.tb]; omega))
      (Or.inr (by simp only [RectLayout.slot, RectLayout.tb]; omega))
      (Or.inr (by simp only [RectLayout.slot, RectLayout.tb]; omega))
      (Or.inr (by simp only [RectLayout.slot, RectLayout.tb]; omega))
      hpcm12 hx1_m12
      ((hrm12 .x10 (by decide)).trans ((hrm11 .x10 (by decide)).trans ((hrm10 .x10 (by decide)).trans ((hrm9 .x10 (by decide)).trans ((hrm8 .x10 (by decide)).trans ((hrm7 .x10 (by decide)).trans ((hrm6 .x10 (by decide)).trans ((hrm5 .x10 (by decide)).trans ((hrm4 .x10 (by decide)).trans hx10_m3)))))))))
      ((hrm12 .x11 (by decide)).trans ((hrm11 .x11 (by decide)).trans ((hrm10 .x11 (by decide)).trans ((hrm9 .x11 (by decide)).trans ((hrm8 .x11 (by decide)).trans ((hrm7 .x11 (by decide)).trans hx11_m6))))))
      ((hrm12 .x12 (by decide)).trans ((hrm11 .x12 (by decide)).trans ((hrm10 .x12 (by decide)).trans hx12_m9)))
      ((hrm12 .x13 (by decide)).trans ((hrm11 .x13 (by decide)).trans hx13_m10))
      ((hrm12 .x18 (by decide)).trans hx18_m11)
      ((hcs_m12_no18 .x21 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs15.hx21)
      ((hcs_m12_no18 .x22 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs15.hx22)
    -- 1081: SLLI x18, x9, 3 (restores RectRegs!)
    obtain ⟨m14, rm14, hpcm14, hmm14, hx18_m14, hrm14⟩ := step_slli3_nat_ex (idx := 2095) (rd := .x18)
      (by omega) hpcm13 dec_2095 ((hreg_m13 .x9 (by simp [IsCalleeSaved])).trans ((hcs_m12_no18 .x9 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs15.hx9))
      (by have := p.hW_lt; omega) (by decide)
    have hregs_m14 : RectRegs lay m14 :=
      { hx2 := (hrm14 .x2 (by decide)).trans ((hreg_m13 .x2 (by simp [IsCalleeSaved])).trans ((hcs_m12_no18 .x2 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs15.hx2))
        hx3 := (hrm14 .x3 (by decide)).trans ((hreg_m13 .x3 (by simp [IsCalleeSaved])).trans ((hcs_m12_no18 .x3 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs15.hx3))
        hx4 := (hrm14 .x4 (by decide)).trans ((hreg_m13 .x4 (by simp [IsCalleeSaved])).trans ((hcs_m12_no18 .x4 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs15.hx4))
        hx8 := (hrm14 .x8 (by decide)).trans ((hreg_m13 .x8 (by simp [IsCalleeSaved])).trans ((hcs_m12_no18 .x8 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs15.hx8))
        hx9 := (hrm14 .x9 (by decide)).trans ((hreg_m13 .x9 (by simp [IsCalleeSaved])).trans ((hcs_m12_no18 .x9 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs15.hx9))
        hx18 := hx18_m14
        hx19 := (hrm14 .x19 (by decide)).trans ((hreg_m13 .x19 (by simp [IsCalleeSaved])).trans ((hcs_m12_no18 .x19 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs15.hx19))
        hx20 := (hrm14 .x20 (by decide)).trans ((hreg_m13 .x20 (by simp [IsCalleeSaved])).trans ((hcs_m12_no18 .x20 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs15.hx20))
        hx21 := (hrm14 .x21 (by decide)).trans ((hreg_m13 .x21 (by simp [IsCalleeSaved])).trans ((hcs_m12_no18 .x21 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs15.hx21))
        hx22 := (hrm14 .x22 (by decide)).trans ((hreg_m13 .x22 (by simp [IsCalleeSaved])).trans ((hcs_m12_no18 .x22 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs15.hx22))
        hx23 := (hrm14 .x23 (by decide)).trans ((hreg_m13 .x23 (by simp [IsCalleeSaved])).trans ((hcs_m12_no18 .x23 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs15.hx23))
        hx24 := (hrm14 .x24 (by decide)).trans ((hreg_m13 .x24 (by simp [IsCalleeSaved])).trans ((hcs_m12_no18 .x24 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs15.hx24))
        hx25 := (hrm14 .x25 (by decide)).trans ((hreg_m13 .x25 (by simp [IsCalleeSaved])).trans ((hcs_m12_no18 .x25 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs15.hx25))
        hx26 := (hrm14 .x26 (by decide)).trans ((hreg_m13 .x26 (by simp [IsCalleeSaved])).trans ((hcs_m12_no18 .x26 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs15.hx26))
        hx27 := (hrm14 .x27 (by decide)).trans ((hreg_m13 .x27 (by simp [IsCalleeSaved])).trans ((hcs_m12_no18 .x27 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs15.hx27)) }
    -- Exact product value in slot 16 (low FP_L_BTMP limbs)
    have hprod_val : getS m14 (lay.slot 16) FP_L_BTMP = q * B ⟨j, hj⟩ ⟨c, hck⟩ := by
      have h13_val : getS m12 (lay.slot 13) FP_L_BTMP = q := by
        rw [show getS m12 (lay.slot 13) FP_L_BTMP = getS s15 (lay.slot 13) FP_L_BTMP from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm_m12_15]]
        rw [hmem15.getS_eq (by have := hslot13_ok.lt_pow64; omega) (Or.inl (by simp only [RectLayout.slot]; omega))]
        rw [show getS s14 (lay.slot 13) FP_L_BTMP = getS s (lay.slot 13) FP_L_BTMP from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm14_s]]
        exact hq_mem
      have h14_val : getS m12 (lay.slot 14) FP_L_BTMP = B ⟨j, hj⟩ ⟨c, hck⟩ := by
        rw [show getS m12 (lay.slot 14) FP_L_BTMP = getS s15 (lay.slot 14) FP_L_BTMP from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm_m12_15], hsext15 p.hLB_lt_Btmp.le]
        rw [show getS s14 (lay.bAddr j c) FP_L_B = getS s (lay.bAddr j c) FP_L_B from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm14_s]]
        exact hB_mem j c hj hck
      have h2L : getS m13 (lay.slot 16) (2 * FP_L_BTMP) = q * B ⟨j, hj⟩ ⟨c, hck⟩ := by
        rw [hmul_m13, h13_val, h14_val]
      have htrunc := getS_trunc_eq (s := m13) (s' := m14) (dst := lay.slot 16) (src := lay.slot 16)
        (Ls := 2 * FP_L_BTMP) (Ld := FP_L_BTMP) hBtmp_pos (by omega)
        (fun t _ => by simp [rdW, MachineState.getMem, hmm14])
        (by rw [h2L]; exact (hprod_fit ⟨c, hck⟩).1) (by rw [h2L]; exact (hprod_fit ⟨c, hck⟩).2)
      rw [htrunc, h2L]
    have hmem_m14_s : MemExcept s m14 (fun a => MulsHdr lay.sb a ∨
        InRange a lay.tb (lay.tb + 11 * (8 * FP_L_BTMP)) ∨ InRange a (lay.slot 14) (lay.slot 18)) := by
      have h1 : MemExcept s s15 (fun a => MulsHdr lay.sb a ∨
          InRange a lay.tb (lay.tb + 11 * (8 * FP_L_BTMP)) ∨ InRange a (lay.slot 14) (lay.slot 18)) :=
        (MemExcept.of_mem_eq hm14_s _).trans ((MemExcept.of_memOnlyIn_range hmem15).mono fun a ha => by
          right; right; simp only [InRange, RectLayout.slot] at ha ⊢; omega)
      have h2 : MemExcept s15 m14 (fun a => MulsHdr lay.sb a ∨
          InRange a lay.tb (lay.tb + 11 * (8 * FP_L_BTMP)) ∨ InRange a (lay.slot 14) (lay.slot 18)) :=
        ((MemExcept.of_mem_eq hm_m12_15 _).trans (hmem_m13.mono fun a ha => by
          rcases ha with h|h|h
          · right; right; simp only [InRange, RectLayout.slot] at h ⊢; omega
          · left; exact h
          · right; left; simp only [InRange] at h ⊢; omega)).trans (MemExcept.of_mem_eq hmm14 _)
      exact h1.trans h2
    -- 1082..1091: bi_sub(btmpAddr c, btmpAddr c, slot 16, FP_L_BTMP)
    obtain ⟨u1, ru1, hpcu1, hmu1, hx5_u1, hru1⟩ := step_ld_ex (regions := regions) (s := m14)
      (idx := 2096) (addr := lay.sb + 232) (by omega) hpcm14 dec_2096
      (by rw [hregs_m14.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    have h232_m14 : rdW m14 (lay.sb + 232) = BitVec.ofNat 64 c := by
      rw [hmem_m14_s (lay.sb + 232) (by omega) (by
        simp only [MulsHdr, InRange, RectLayout.slot, RectLayout.tb]; rintro (h|h)
        · rcases h with h|h|h|h <;> omega
        · omega), h232]
    obtain ⟨u2, ru2, hpcu2, hmu2, hx6_u2, hru2⟩ := step_li_nat_ex (idx := 2097) (rd := .x6) (rd_nat := 8 * FP_L_BTMP)
      (by omega) hpcu1 dec_2097 (by decide) (by decide) (by decide)
    obtain ⟨u3, ru3, hpcu3, hmu3, hx6_u3, hru3⟩ := step_mul_nat_ex (idx := 2098) (rd := .x6)
      (by omega) hpcu2 dec_2098 ((hru2 .x5 (by decide)).trans (hx5_u1.trans h232_m14)) hx6_u2 (by decide)
    obtain ⟨u4, ru4, hpcu4, hmu4, hx10_u4, hru4⟩ := step_add_nat_ex (idx := 2099) (rd := .x10)
      (by omega) hpcu3 dec_2099 ((hru3 .x20 (by decide)).trans ((hru2 .x20 (by decide)).trans ((hru1 .x20 (by decide)).trans hregs_m14.hx20))) hx6_u3 (by decide)
    obtain ⟨u5, ru5, hpcu5, hmu5, hx11_u5, hru5⟩ := step_addi_nat_ex (idx := 2100) (rd := .x11) (off := 0)
      (by omega) hpcu4 dec_2100 hx10_u4 (by decide) (by decide) (by decide)
    obtain ⟨u6, ru6, hpcu6, hmu6, hx12_u6, hru6⟩ := step_li_nat_ex (idx := 2101) (rd := .x12) (rd_nat := 16)
      (by omega) hpcu5 dec_2101 (by decide) (by decide) (by decide)
    obtain ⟨u7, ru7, hpcu7, hmu7, hx12_u7, hru7⟩ := step_mul_nat_ex (idx := 2102) (rd := .x12)
      (by omega) hpcu6 dec_2102 hx12_u6
      ((hru6 .x18 (by decide)).trans ((hru5 .x18 (by decide)).trans ((hru4 .x18 (by decide)).trans ((hru3 .x18 (by decide)).trans ((hru2 .x18 (by decide)).trans ((hru1 .x18 (by decide)).trans hregs_m14.hx18)))))) (by decide)
    obtain ⟨u8, ru8, hpcu8, hmu8, hx12_u8, hru8⟩ := step_add_nat_ex (idx := 2103) (rd := .x12)
      (by omega) hpcu7 dec_2103
      ((hru7 .x22 (by decide)).trans ((hru6 .x22 (by decide)).trans ((hru5 .x22 (by decide)).trans ((hru4 .x22 (by decide)).trans ((hru3 .x22 (by decide)).trans ((hru2 .x22 (by decide)).trans ((hru1 .x22 (by decide)).trans hregs_m14.hx22)))))))
      hx12_u7 (by decide)
    obtain ⟨u9, ru9, hpcu9, hmu9, hx13_u9, hru9⟩ := step_li_nat_ex (idx := 2104) (rd := .x13) (rd_nat := FP_L_BTMP)
      (by omega) hpcu8 dec_2104 (by decide) (by decide) (by decide)
    obtain ⟨u10, ru10, hpcu10, hmu10, hx1_u10, hru10⟩ := step_jal_ex (regions := regions) (s := u9)
      (idx := 2105) (target := 151) (rd := .x1) (by omega) hpcu9 dec_2105
      (pc_jal_bwd (idx := 2105) (off := 2089336) (target := 151) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hmu10_m14 : u10.mem = m14.mem :=
      hmu10.trans (hmu9.trans (hmu8.trans (hmu7.trans (hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1))))))))
    obtain ⟨u11, ru11, hpcu11, hreg_u11, hmem_u11, hsub_u11⟩ := run_bi_sub (regions := regions) (s := u10)
      (dst := lay.btmpAddr c) (pa := lay.btmpAddr c) (pb := lay.slot 16) (L := FP_L_BTMP) (ret := 2106)
      hbtmp_ok hbtmp_ok.toRead hslot16_1_ok.toRead (Or.inl rfl)
      (Or.inr (Or.inr (by simp only [RectLayout.slot, RectLayout.btmpAddr, RectLayout.btmpBase, RectLayout.bBase]; omega)))
      (by have := p.hW_lt; omega) (by omega) hpcu10 hx1_u10
      ((hru10 .x10 (by decide)).trans ((hru9 .x10 (by decide)).trans ((hru8 .x10 (by decide)).trans ((hru7 .x10 (by decide)).trans ((hru6 .x10 (by decide)).trans ((hru5 .x10 (by decide)).trans hx10_u4))))))
      (((hru10 .x11 (by decide)).trans ((hru9 .x11 (by decide)).trans ((hru8 .x11 (by decide)).trans ((hru7 .x11 (by decide)).trans ((hru6 .x11 (by decide)).trans hx11_u5))))) |>.trans (by simp [RectLayout.btmpAddr]))
      ((hru10 .x12 (by decide)).trans ((hru9 .x12 (by decide)).trans hx12_u8))
      ((hru10 .x13 (by decide)).trans hx13_u9)
    have hregs_u10 : RectRegs lay u10 :=
      RectRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hru10 r hne.2.2.2.2.2.2).trans ((hru9 r hne.2.2.2.2.2.1).trans ((hru8 r hne.2.2.2.2.1).trans
          ((hru7 r hne.2.2.2.2.1).trans ((hru6 r hne.2.2.2.2.1).trans ((hru5 r hne.2.2.2.1).trans
            ((hru4 r hne.2.2.1).trans ((hru3 r hne.2.1).trans ((hru2 r hne.2.1).trans (hru1 r hne.1)))))))))) hregs_m14
    have hregs_u11 : RectRegs lay u11 := RectRegs.of_leaf hreg_u11 hregs_u10
    -- 1092..1095: c := c + 1; J fl_rect_updb
    obtain ⟨u12, ru12, hpcu12, hmu12, hx5_u12, hru12⟩ := step_ld_ex (regions := regions) (s := u11)
      (idx := 2106) (addr := lay.sb + 232) (by omega) hpcu11 dec_2106
      (by rw [hregs_u11.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    have h232_u11 : rdW u11 (lay.sb + 232) = BitVec.ofNat 64 c := by
      rw [hmem_u11.rdW_eq (by omega) (by simp only [RectLayout.btmpAddr, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega),
        show rdW u10 (lay.sb + 232) = rdW m14 (lay.sb + 232) from by simp [rdW, MachineState.getMem, hmu10_m14], h232_m14]
    obtain ⟨u13, ru13, hpcu13, hmu13, hx5_u13, hru13⟩ := step_addi_nat_ex (idx := 2107) (rd := .x5) (off := 1)
      (by omega) hpcu12 dec_2107 (hx5_u12.trans h232_u11) (by decide) (by decide) (by decide)
    obtain ⟨u14, ru14, hpcu14, hwr_u14, hfr_u14, hru14⟩ := step_sd_ex (regions := regions) (s := u13)
      (idx := 2108) (addr := lay.sb + 232) (by omega) hpcu13 dec_2108
      (by rw [(hru13 .x21 (by decide)).trans ((hru12 .x21 (by decide)).trans hregs_u11.hx21),
        show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232w.1 hs232w.2.1 hs232w.2.2
    obtain ⟨u15, ru15, hpcu15, hmu15, hru15⟩ := step_j_ex (regions := regions) (s := u14)
      (idx := 2109) (target := 2069) (by omega) hpcu14 dec_2109
      (pc_jal_bwd (idx := 2109) (off := 2096992) (target := 2069) (by decide) (by decide) (by omega) (by omega))
    have hregs_u15 : RectRegs lay u15 :=
      RectRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hru15 r).trans ((hru14 r).trans ((hru13 r hne5).trans (hru12 r hne5)))) hregs_u11
    have hmem_step : MemExcept s u15 (RectUpdbMod lay) := by
      have h1 : MemExcept s m14 (RectUpdbMod lay) := hmem_m14_s.mono fun a ha => by
        rcases ha with h|h|h
        · right; left; exact h
        · right; right; left; exact h
        · right; right; right; left; exact h
      have h2 : MemExcept m14 u11 (RectUpdbMod lay) := (MemExcept.of_mem_eq hmu10_m14 _).trans
        ((MemExcept.of_memOnlyIn_range hmem_u11).mono fun a ha => by
          right; right; right; right; simp only [InRange, RectLayout.btmpAddr, RectLayout.dBase] at ha ⊢
          have h1 : (c + 1) * (8 * FP_L_BTMP) ≤ k * (8 * FP_L_BTMP) := Nat.mul_le_mul_right _ hck
          rw [Nat.add_mul, one_mul] at h1; omega)
      have h3 : MemExcept u11 u15 (RectUpdbMod lay) :=
        ((MemExcept.of_mem_eq (hmu13.trans hmu12) _).trans
          (fun a halt hnot => hfr_u14 a halt (fun heq => hnot (by subst heq; left; rfl)))).trans
            (MemExcept.of_mem_eq hmu15 _)
      exact (h1.trans h2).trans h3
    have hbtmp_c_new : getS u15 (lay.btmpAddr c) FP_L_BTMP = btmp0 ⟨c, hck⟩ - q * B ⟨j, hj⟩ ⟨c, hck⟩ := by
      have h_u10_c : getS u10 (lay.btmpAddr c) FP_L_BTMP = btmp0 ⟨c, hck⟩ := by
        rw [getS_of_mem_eq hmu10_m14]
        rw [hmem_m14_s.getS_eq hbtmp_ok.lt_pow64 (fun t ht => by
          intro h; rcases h with h|h|h
          · simp only [MulsHdr, InRange, RectLayout.btmpAddr, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at h; omega
          · simp only [InRange, RectLayout.btmpAddr, RectLayout.btmpBase, RectLayout.bBase] at h; omega
          · simp only [InRange, RectLayout.slot, RectLayout.btmpAddr, RectLayout.btmpBase, RectLayout.bBase] at h; omega)]
        exact hrem c le_rfl hck
      have h_u10_p : getS u10 (lay.slot 16) FP_L_BTMP = q * B ⟨j, hj⟩ ⟨c, hck⟩ := by
        rw [show getS u10 (lay.slot 16) FP_L_BTMP = getS m14 (lay.slot 16) FP_L_BTMP from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmu10_m14]]
        exact hprod_val
      have h_u11 : getS u11 (lay.btmpAddr c) FP_L_BTMP = btmp0 ⟨c, hck⟩ - q * B ⟨j, hj⟩ ⟨c, hck⟩ := by
        have h := getS_sub_of_mod hBtmp_pos hsub_u11
          (by rw [h_u10_c, h_u10_p]; exact (hres_fit ⟨c, hck⟩).1)
          (by rw [h_u10_c, h_u10_p]; exact (hres_fit ⟨c, hck⟩).2)
        rwa [h_u10_c, h_u10_p] at h
      have h_u15 : getS u15 (lay.btmpAddr c) FP_L_BTMP = getS u11 (lay.btmpAddr c) FP_L_BTMP := by
        apply getS_congr; intro t ht
        have h14 := hfr_u14 (lay.btmpAddr c + 8 * t) (by have := hbtmp_ok.lt_pow64; omega)
          (by simp only [RectLayout.btmpAddr, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega)
        simp only [rdW, MachineState.getMem, hmu15, hmu13, hmu12] at h14 ⊢; exact h14
      rw [h_u15, h_u11]
    have hq_u15 : getS u15 (lay.slot 13) FP_L_BTMP = q := by
      -- slot 13 is untouched by s15 (slot 14), m13 (slot 16..17, sa/sb <= slot 11), u11 (btmpAddr c), u14 (sb+232)
      have heq1 : getS m14 (lay.slot 13) FP_L_BTMP = getS s15 (lay.slot 13) FP_L_BTMP := by
        rw [show getS m14 (lay.slot 13) FP_L_BTMP = getS m13 (lay.slot 13) FP_L_BTMP from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmm14]]
        rw [hmem_m13.getS_eq (by have := hslot13_ok.lt_pow64; have := p.hLBtmp_le_W; omega) (fun t ht => by
          intro h; rcases h with h|h|h
          · simp only [InRange, RectLayout.slot] at h; omega
          · simp only [MulsHdr, InRange, RectLayout.slot, RectLayout.tb] at h; rcases h with h|h|h|h <;> omega
          · simp only [InRange, RectLayout.slot] at h; omega)]
        exact getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm_m12_15]
      have heq2 : getS s15 (lay.slot 13) FP_L_BTMP = q := by
        rw [hmem15.getS_eq (by have := hslot13_ok.lt_pow64; omega) (Or.inl (by simp only [RectLayout.slot]; omega)),
          show getS s14 (lay.slot 13) FP_L_BTMP = getS s (lay.slot 13) FP_L_BTMP from
            getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm14_s], hq_mem]
      have heq3 : getS u15 (lay.slot 13) FP_L_BTMP = getS m14 (lay.slot 13) FP_L_BTMP := by
        apply getS_congr; intro t ht
        have h14 := hfr_u14 (lay.slot 13 + 8 * t) (by have := hslot13_ok.lt_pow64; omega)
          (by simp only [RectLayout.slot, RectLayout.tb]; omega)
        have h11 := hmem_u11.rdW_eq (a := lay.slot 13 + 8 * t) (by have := hslot13_ok.lt_pow64; omega)
          (Or.inl (by simp only [RectLayout.slot, RectLayout.btmpAddr, RectLayout.btmpBase, RectLayout.bBase]; have := p.hLBtmp_le_W; omega))
        rw [rdW_of_mem_eq hmu15 _, h14, rdW_of_mem_eq (hmu13.trans hmu12) _, h11, rdW_of_mem_eq hmu10_m14 _]
      rw [heq3, heq1, heq2]
    have hbtmp_other : ∀ t (ht : t < k), t ≠ c → getS u15 (lay.btmpAddr t) FP_L_BTMP = getS s (lay.btmpAddr t) FP_L_BTMP := by
      intro t ht hne
      have h1 : getS u15 (lay.btmpAddr t) FP_L_BTMP = getS u11 (lay.btmpAddr t) FP_L_BTMP := by
        apply getS_congr; intro w hw
        have h14 := hfr_u14 (lay.btmpAddr t + 8 * w) (by have := (lay.btmpAddr_ok ht).lt_pow64; omega)
          (by simp only [RectLayout.btmpAddr, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega)
        simp only [rdW, MachineState.getMem, hmu15, hmu13, hmu12] at h14 ⊢; exact h14
      have h2 : getS u11 (lay.btmpAddr t) FP_L_BTMP = getS m14 (lay.btmpAddr t) FP_L_BTMP := by
        rw [hmem_u11.getS_eq (by have := (lay.btmpAddr_ok ht).lt_pow64; omega) (by
          simp only [RectLayout.btmpAddr]
          by_cases hlt : t < c
          · left; have h1 := Nat.mul_le_mul_right (8 * FP_L_BTMP) (show t + 1 ≤ c by omega); rw [Nat.add_mul, one_mul] at h1; omega
          · right; have h1 := Nat.mul_le_mul_right (8 * FP_L_BTMP) (show c + 1 ≤ t by omega); rw [Nat.add_mul, one_mul] at h1; omega)]
        exact getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmu10_m14]
      have h3 : getS m14 (lay.btmpAddr t) FP_L_BTMP = getS s (lay.btmpAddr t) FP_L_BTMP :=
        hmem_m14_s.getS_eq (lay.btmpAddr_ok ht).lt_pow64 (fun w hw => by
          intro h; rcases h with h|h
          · simp only [MulsHdr, InRange, RectLayout.btmpAddr, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at h
            rcases h with h|h|h|h <;> omega
          · simp only [InRange, RectLayout.slot, RectLayout.btmpAddr, RectLayout.btmpBase, RectLayout.bBase] at h; omega)
      rw [h1, h2, h3]
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ := ih (c + 1) u15 (by omega) hpcu15 hregs_u15
      (by rw [hmem_step (lay.sb + 72) (by omega) (by
        simp only [RectUpdbMod, MulsHdr, InRange, RectLayout.slot, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]
        rintro (h|h|h|h|h) <;> omega), h72])
      (by rw [show rdW u15 (lay.sb + 232) = rdW u14 (lay.sb + 232) from by simp [rdW, MachineState.getMem, hmu15], hwr_u14, hx5_u13])
      hq_u15
      (fun r u hr hu => by
        rw [hmem_step.getS_eq (lay.bAddr_ok hr hu).lt_pow64 (fun w hw => by
          intro h
          have hru : r * k + u + 1 ≤ (k+1) * k := by
            have : r * k + k ≤ (k+1) * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
            omega
          have h1 : (r * k + u) * FP_L_B + w < (k+1) * k * FP_L_B := by
            have := Nat.mul_le_mul_right FP_L_B hru; rw [Nat.add_mul, one_mul] at this; omega
          have hhi : lay.bAddr r u + 8 * w < lay.btmpBase := by
            have heq1 : lay.bAddr r u + 8 * w = lay.bBase + 8 * ((r * k + u) * FP_L_B + w) := by
              simp only [RectLayout.bAddr, RectLayout.bStride]; ring
            have heq2 : lay.btmpBase = lay.bBase + 8 * ((k+1) * k * FP_L_B) := by
              simp only [RectLayout.btmpBase, RectLayout.bStride]; ring
            omega
          simp only [RectUpdbMod, MulsHdr, InRange, RectLayout.slot, RectLayout.bAddr, RectLayout.bBase, RectLayout.tb] at h hhi
          rcases h with h|h|h|h|h <;> omega)]
        exact hB_mem r u hr hu)
      (fun t ht => by
        by_cases htc : t = c
        · subst htc; exact hbtmp_c_new
        · rw [hbtmp_other t (by omega) htc]; exact hdone t (by omega))
      (fun t ht1 ht2 => by
        rw [hbtmp_other t ht2 (by omega)]; exact hrem t (by omega) ht2)
    have hmax : max FP_L_B FP_L_BTMP = FP_L_BTMP := Nat.max_eq_right p.hLB_lt_Btmp.le
    have hr1_14 := (((((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)
    have hrm1_12 := (((((((((((GuardedRunsLe.of_exact rm1).thenDo (GuardedRunsLe.of_exact rm2)).thenDo (GuardedRunsLe.of_exact rm3)).thenDo (GuardedRunsLe.of_exact rm4)).thenDo (GuardedRunsLe.of_exact rm5)).thenDo (GuardedRunsLe.of_exact rm6)).thenDo (GuardedRunsLe.of_exact rm7)).thenDo (GuardedRunsLe.of_exact rm8)).thenDo (GuardedRunsLe.of_exact rm9)).thenDo (GuardedRunsLe.of_exact rm10)).thenDo (GuardedRunsLe.of_exact rm11)).thenDo (GuardedRunsLe.of_exact rm12)
    have hru1_10 := (((((((((GuardedRunsLe.of_exact ru1).thenDo (GuardedRunsLe.of_exact ru2)).thenDo (GuardedRunsLe.of_exact ru3)).thenDo (GuardedRunsLe.of_exact ru4)).thenDo (GuardedRunsLe.of_exact ru5)).thenDo (GuardedRunsLe.of_exact ru6)).thenDo (GuardedRunsLe.of_exact ru7)).thenDo (GuardedRunsLe.of_exact ru8)).thenDo (GuardedRunsLe.of_exact ru9)).thenDo (GuardedRunsLe.of_exact ru10)
    have hru12_15 := (((GuardedRunsLe.of_exact ru12).thenDo (GuardedRunsLe.of_exact ru13)).thenDo (GuardedRunsLe.of_exact ru14)).thenDo (GuardedRunsLe.of_exact ru15)
    have hr_body := (((((hr1_14.thenDo r15).thenDo hrm1_12).thenDo rm13).thenDo (GuardedRunsLe.of_exact rm14)).thenDo (hru1_10.thenDo ru11)).thenDo hru12_15
    refine ⟨sf, (hr_body.thenDo rf).mono (by rw [hmax, add_mul, one_mul] at *; omega) (by rw [hmax, add_mul, one_mul] at *; omega),
      hpcf, hregsf, hmem_step.trans hmemf, hdonef⟩

/-- Full verified `fl_rect_updb` (`1053..1095` -> `1096`). -/
theorem run_fl_rect_updb {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (p : FPParams) (B : Fin (k+1) → Fin k → Int)
    {s : State} {j : Nat} (hj : j < k+1) (q : Int) (btmp0 : Fin k → Int)
    (hprod_fit : ∀ c : Fin k, -(2 ^ (64 * FP_L_BTMP - 1) : Int) ≤ q * B ⟨j, hj⟩ c ∧
      q * B ⟨j, hj⟩ c < 2 ^ (64 * FP_L_BTMP - 1))
    (hres_fit : ∀ c : Fin k, -(2 ^ (64 * FP_L_BTMP - 1) : Int) ≤ btmp0 c - q * B ⟨j, hj⟩ c ∧
      btmp0 c - q * B ⟨j, hj⟩ c < 2 ^ (64 * FP_L_BTMP - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2067))
    (hregs : RectRegs lay s)
    (h72 : rdW s (lay.sb + 72) = BitVec.ofNat 64 j)
    (hq_mem : getS s (lay.slot 13) FP_L_BTMP = q)
    (hB_mem : ∀ r u (hr : r < k+1) (hu : u < k), getS s (lay.bAddr r u) FP_L_B = B ⟨r, hr⟩ ⟨u, hu⟩)
    (hbtmp_mem : ∀ t (ht : t < k), getS s (lay.btmpAddr t) FP_L_BTMP = btmp0 ⟨t, ht⟩) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyFPUpdb k) (cyFPUpdb k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 2110) ∧
      RectRegs lay sf ∧
      MemExcept s sf (RectUpdbMod lay) ∧
      (∀ t (ht : t < k), getS sf (lay.btmpAddr t) FP_L_BTMP = btmp0 ⟨t, ht⟩ - q * B ⟨j, hj⟩ ⟨t, ht⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hs232w := lay.hdr_ok.word (show 29 < 32 by decide)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_li_nat_ex (idx := 2067) (rd := .x5) (rd_nat := 0)
    (by omega) hpc dec_2067 (by decide) (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1)
    (idx := 2068) (addr := lay.sb + 232) (by omega) hpc1 dec_2068
    (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
    hs232w.1 hs232w.2.1 hs232w.2.2
  have hregs2 : RectRegs lay s2 :=
    RectRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr2 r).trans (hr1 r hne5)) hregs
  have hmem2 : MemExcept s s2 (RectUpdbMod lay) :=
    (MemExcept.of_mem_eq hm1 _).trans (fun a halt hnot => hfr2 a halt (fun heq => hnot (by subst heq; left; rfl)))
  have hmem2_eq : MemExcept s s2 (fun a => a = lay.sb + 232) :=
    (MemExcept.of_mem_eq hm1 _).trans (fun a halt hnot => hfr2 a halt hnot)
  obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ :=
    fl_rect_updb_loop lay p B hj q btmp0 hprod_fit hres_fit k 0 s2 (by omega) hpc2 hregs2
      (by rw [hmem2_eq (lay.sb + 72) (by omega) (by omega), h72])
      (hwr2.trans hx5_1)
      (by rw [hmem2_eq.getS_eq (by have := (lay.slot_ok (idx := 13) (w := 1) (by decide)).lt_pow64; have := p.hLBtmp_le_W; omega) (fun t _ => by simp only [RectLayout.slot, RectLayout.tb]; omega), hq_mem])
      (fun r u hr hu => by rw [hmem2_eq.getS_eq (lay.bAddr_ok hr hu).lt_pow64 (fun t _ => by simp only [RectLayout.bAddr, RectLayout.bBase, RectLayout.tb]; omega)]; exact hB_mem r u hr hu)
      (fun t ht => by omega)
      (fun t _ ht => by rw [hmem2_eq.getS_eq (lay.btmpAddr_ok ht).lt_pow64 (fun w _ => by simp only [RectLayout.btmpAddr, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega)]; exact hbtmp_mem t ht)
  refine ⟨sf, (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo rf).mono
    (by unfold cyFPUpdb; omega) (by unfold cyFPUpdb; omega), hpcf, hregsf, hmem2.trans hmemf, hdonef⟩

-- =====================================================================
-- 5. Verified `fl_rect_updm` (`1096..1137` -> `1138`)
-- =====================================================================

private theorem fl_rect_updm_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (p : FPParams) (MU : Nat → Nat → Int)
    {j : Nat} (hj : j < k+1) (q : Int) (MU_cur : Nat → Int)
    (hprod_fit : ∀ l < j, -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q * MU j l ∧ q * MU j l < 2 ^ (64 * FP_L_W - 1))
    (hres_fit : ∀ l < j, -(2 ^ (64 * FP_L_W - 1) : Int) ≤ MU_cur l - q * MU j l ∧ MU_cur l - q * MU j l < 2 ^ (64 * FP_L_W - 1)) :
    ∀ (rem l : Nat) (s : State),
      l + rem = j →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 2112) →
      RectRegs lay s →
      rdW s (lay.sb + 72) = BitVec.ofNat 64 j →
      rdW s (lay.sb + 80) = BitVec.ofNat 64 l →
      getS s (lay.slot 4) FP_L_W = q →
      (∀ t < j, getS s (lay.muAddr j t) FP_L_MU = MU j t) →
      (∀ t < l, getS s (lay.muRowAddr t) FP_L_W = MU_cur t - q * MU j t) →
      (∀ t, l ≤ t → t < j → getS s (lay.muRowAddr t) FP_L_W = MU_cur t) →
      ∃ sf : State, GuardedRunsLe regions s sf
          (rem * (50 + (7 + 9 * FP_L_W) + (120 + 64 * FP_L_W + FP_L_W * (13 + 21 * FP_L_W)) + (4 + 15 * FP_L_W)) + 3)
          (rem * (50 + (7 + 9 * FP_L_W) + (120 + 64 * FP_L_W + FP_L_W * (13 + 21 * FP_L_W)) + (4 + 15 * FP_L_W)) + 3) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 2152) ∧
        RectRegs lay sf ∧
        MemExcept s sf (RectUpdmMod lay j) ∧
        (∀ t < j, getS sf (lay.muRowAddr t) FP_L_W = MU_cur t - q * MU j t) := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs72r := hhdr.toRead.word (show 9 < 32 by decide)
  have hs80r := hhdr.toRead.word (show 10 < 32 by decide)
  have hs80w := hhdr.word (show 10 < 32 by decide)
  have hj_lt63 : j < 2 ^ 63 := by have := lay.hkRows; have := p.hN_lt; omega
  have hW_pos : 0 < FP_L_W := by have := p.hP_lt_W; omega
  have hLMU_pos : 0 < FP_L_MU := by have := p.hP_lt_LMU; omega
  have hslot4_ok : BufOk regions (lay.slot 4) FP_L_W true := by simpa using lay.slot_ok (idx := 4) (w := 1) (by decide)
  have hslot9_ok : BufOk regions (lay.slot 9) FP_L_W true := by simpa using lay.slot_ok (idx := 9) (w := 1) (by decide)
  have hslot10_ok : BufOk regions (lay.slot 10) FP_L_W true := by simpa using lay.slot_ok (idx := 10) (w := 1) (by decide)
  have hslot14_ok : BufOk regions (lay.slot 14) FP_L_W true := by simpa using lay.slot_ok (idx := 14) (w := 1) (by decide)
  have hslot16_ok : BufOk regions (lay.slot 16) (2 * FP_L_W) true := lay.slot_ok (idx := 16) (w := 2) (by decide)
  have hslot16_1_ok : BufOk regions (lay.slot 16) FP_L_W true := by simpa using lay.slot_ok (idx := 16) (w := 1) (by decide)
  intro rem
  induction rem with
  | zero =>
    intro l s hl hpc hregs h72 h80 _ _ hdone _
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 2112) (addr := lay.sb + 80) (by omega) hpc dec_2112
      (by rw [hregs.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 2113) (addr := lay.sb + 72) (by omega) hpc1 dec_2113
      (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    have h72_1 : rdW s1 (lay.sb + 72) = BitVec.ofNat 64 j := by simp only [rdW, MachineState.getMem, hm1]; exact h72
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2)
      (idx := 2114) (target := 2152) (by omega) hpc2 dec_2114
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h80), hx6_2.trans h72_1, bv64_bge_true_of_ge (i := l) (L := j) (by omega) (by omega), hpc2]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s2.setPC) (pc_branch_fwd (idx := 2114) (off := 152) (target := 2152) (by decide) (by omega)))
    refine ⟨s3, (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).mono (by omega) (by omega),
      hpc3, RectRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr3 r).trans ((hr2 r hne.2).trans (hr1 r hne.1))) hregs,
      MemExcept.of_mem_eq (hm3.trans (hm2.trans hm1)) _, fun t ht => by
        rw [getS_of_mem_eq (hm3.trans (hm2.trans hm1)) _ _]
        exact hdone t (by omega)⟩
  | succ rem ih =>
    intro l s hl hpc hregs h72 h80 hq_mem hMU_mem hdone hrem
    have hlj : l < j := by omega
    have hlk : l < k+1 := by omega
    have hmu_ok := lay.muAddr_ok hj hlj
    have hmur_ok := lay.muRowAddr_ok hlk
    -- 1098..1100: LD x5, 80(x21); LD x6, 72(x21); BGE x5, x6, fl_srn (not taken)
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 2112) (addr := lay.sb + 80) (by omega) hpc dec_2112
      (by rw [hregs.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 2113) (addr := lay.sb + 72) (by omega) hpc1 dec_2113
      (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    have h72_1 : rdW s1 (lay.sb + 72) = BitVec.ofNat 64 j := by simp only [rdW, MachineState.getMem, hm1]; exact h72
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2)
      (idx := 2114) (target := 2115) (by omega) hpc2 dec_2114
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h80), hx6_2.trans h72_1, bv64_bge_false_of_lt hlj hj_lt63, hpc2, pc_add4]; rfl)
    -- 1101..1107: x11 = lay.muAddr j l
    obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_addi_neg1_ex (idx := 2115) (rd := .x7)
      (by omega) hpc3 dec_2115 ((hr3 .x6).trans (hx6_2.trans h72_1)) (by omega) (by omega) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_mul_nat_ex (idx := 2116) (rd := .x7)
      (by omega) hpc4 dec_2116 ((hr4 .x6 (by decide)).trans ((hr3 .x6).trans (hx6_2.trans h72_1))) hx7_4 (by decide)
    have hjj_lt : j * (j - 1) < 2 ^ 64 := by
      have h1 : j * (j - 1) ≤ FP_N * FP_N := Nat.mul_le_mul (by have := lay.hkN; omega) (by have := lay.hkN; omega)
      have := p.hN_lt
      have : FP_N * FP_N < 2 ^ 40 := by nlinarith
      omega
    obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_srli1_nat_ex (idx := 2117) (rd := .x7)
      (by omega) hpc5 dec_2117 hx7_5 hjj_lt (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ := step_add_nat_ex (idx := 2118) (rd := .x7)
      (by omega) hpc6 dec_2118 hx7_6
      ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5).trans ((hr2 .x5 (by decide)).trans (hx5_1.trans h80)))))) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx11_8, hr8⟩ := step_li_nat_ex (idx := 2119) (rd := .x11) (rd_nat := 8 * FP_L_MU)
      (by omega) hpc7 dec_2119 (by decide) (by decide) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx7_9, hr9⟩ := step_mul_nat_ex (idx := 2120) (rd := .x7)
      (by omega) hpc8 dec_2120 ((hr8 .x7 (by decide)).trans hx7_7) hx11_8 (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx11_10, hr10⟩ := step_add_nat_ex (idx := 2121) (rd := .x11)
      (by omega) hpc9 dec_2121
      ((hr9 .x26 (by decide)).trans ((hr8 .x26 (by decide)).trans ((hr7 .x26 (by decide)).trans ((hr6 .x26 (by decide)).trans ((hr5 .x26 (by decide)).trans ((hr4 .x26 (by decide)).trans ((hr3 .x26).trans ((hr2 .x26 (by decide)).trans ((hr1 .x26 (by decide)).trans hregs.hx26)))))))))
      hx7_9 (by decide)
    -- 1108..1113: bi_sext(slot 14, muAddr j l, FP_L_MU, FP_L_W)
    obtain ⟨s11, r11, hpc11, hm11, hx10_11, hr11⟩ := step_li_nat_ex (idx := 2122) (rd := .x10) (rd_nat := 14)
      (by omega) hpc10 dec_2122 (by decide) (by decide) (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx10_12, hr12⟩ := step_mul_nat_ex (idx := 2123) (rd := .x10)
      (by omega) hpc11 dec_2123 hx10_11
      ((hr11 .x18 (by decide)).trans ((hr10 .x18 (by decide)).trans ((hr9 .x18 (by decide)).trans ((hr8 .x18 (by decide)).trans ((hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18).trans ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hregs.hx18))))))))))) (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx10_13, hr13⟩ := step_add_nat_ex (idx := 2124) (rd := .x10)
      (by omega) hpc12 dec_2124
      ((hr12 .x22 (by decide)).trans ((hr11 .x22 (by decide)).trans ((hr10 .x22 (by decide)).trans ((hr9 .x22 (by decide)).trans ((hr8 .x22 (by decide)).trans ((hr7 .x22 (by decide)).trans ((hr6 .x22 (by decide)).trans ((hr5 .x22 (by decide)).trans ((hr4 .x22 (by decide)).trans ((hr3 .x22).trans ((hr2 .x22 (by decide)).trans ((hr1 .x22 (by decide)).trans hregs.hx22))))))))))))
      hx10_12 (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx12_14, hr14⟩ := step_li_nat_ex (idx := 2125) (rd := .x12) (rd_nat := FP_L_MU)
      (by omega) hpc13 dec_2125 (by decide) (by decide) (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hx13_15, hr15⟩ := step_addi_nat_ex (idx := 2126) (rd := .x13) (off := 0)
      (by omega) hpc14 dec_2126
      ((hr14 .x9 (by decide)).trans ((hr13 .x9 (by decide)).trans ((hr12 .x9 (by decide)).trans ((hr11 .x9 (by decide)).trans ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hregs.hx9))))))))))))))
      (by decide) (by decide) (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx1_16, hr16⟩ := step_jal_ex (regions := regions) (s := s15)
      (idx := 2127) (target := 773) (rd := .x1) (by omega) hpc15 dec_2127
      (pc_jal_bwd (idx := 2127) (off := 2091736) (target := 773) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm16_s : s16.mem = s.mem :=
      hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))))))
    have hregs16 : RectRegs lay s16 :=
      RectRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr16 r hne.2.2.2.2.2.2.2).trans ((hr15 r hne.2.2.2.2.2.2.1).trans ((hr14 r hne.2.2.2.2.2.1).trans
          ((hr13 r hne.2.2.2.1).trans ((hr12 r hne.2.2.2.1).trans ((hr11 r hne.2.2.2.1).trans
            ((hr10 r hne.2.2.2.2.1).trans ((hr9 r hne.2.2.1).trans ((hr8 r hne.2.2.2.2.1).trans
              ((hr7 r hne.2.2.1).trans ((hr6 r hne.2.2.1).trans ((hr5 r hne.2.2.1).trans
                ((hr4 r hne.2.2.1).trans ((hr3 r).trans ((hr2 r hne.2.1).trans (hr1 r hne.1)))))))))))))))) hregs
    obtain ⟨s17, r17, hpc17, hreg17, hmem17, _, hsext17, _⟩ := run_bi_sext (regions := regions) (s := s16)
      (dst := lay.slot 14) (src := lay.muAddr j l) (Ls := FP_L_MU) (Ld := FP_L_W) (ret := 2128)
      hslot14_ok hmu_ok.toRead
      (Or.inr (Or.inl (by simp only [RectLayout.slot, RectLayout.muAddr, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase]; omega)))
      hLMU_pos hW_pos (by have := p.hLMU_le_W; have := p.hW_lt; omega) (by have := p.hW_lt; omega)
      (by omega) hpc16 hx1_16
      ((hr16 .x10 (by decide)).trans ((hr15 .x10 (by decide)).trans ((hr14 .x10 (by decide)).trans hx10_13)))
      ((hr16 .x11 (by decide)).trans ((hr15 .x11 (by decide)).trans ((hr14 .x11 (by decide)).trans ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans hx11_10))))))
      ((hr16 .x12 (by decide)).trans ((hr15 .x12 (by decide)).trans hx12_14))
      ((hr16 .x13 (by decide)).trans (by simpa using hx13_15))
    have hregs17 : RectRegs lay s17 := RectRegs.of_leaf hreg17 hregs16
    -- 1114..1124: bi_mul_s(slot 16, slot 4, slot 14, FP_L_W)
    obtain ⟨m1, rm1, hpcm1, hmm1, hx10_m1, hrm1⟩ := step_li_nat_ex (idx := 2128) (rd := .x10) (rd_nat := 16)
      (by omega) hpc17 dec_2128 (by decide) (by decide) (by decide)
    obtain ⟨m2, rm2, hpcm2, hmm2, hx10_m2, hrm2⟩ := step_mul_nat_ex (idx := 2129) (rd := .x10)
      (by omega) hpcm1 dec_2129 hx10_m1 ((hrm1 .x18 (by decide)).trans hregs17.hx18) (by decide)
    obtain ⟨m3, rm3, hpcm3, hmm3, hx10_m3, hrm3⟩ := step_add_nat_ex (idx := 2130) (rd := .x10)
      (by omega) hpcm2 dec_2130 ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans hregs17.hx22)) hx10_m2 (by decide)
    obtain ⟨m4, rm4, hpcm4, hmm4, hx11_m4, hrm4⟩ := step_li_nat_ex (idx := 2131) (rd := .x11) (rd_nat := 4)
      (by omega) hpcm3 dec_2131 (by decide) (by decide) (by decide)
    obtain ⟨m5, rm5, hpcm5, hmm5, hx11_m5, hrm5⟩ := step_mul_nat_ex (idx := 2132) (rd := .x11)
      (by omega) hpcm4 dec_2132 hx11_m4 ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans hregs17.hx18)))) (by decide)
    obtain ⟨m6, rm6, hpcm6, hmm6, hx11_m6, hrm6⟩ := step_add_nat_ex (idx := 2133) (rd := .x11)
      (by omega) hpcm5 dec_2133 ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans hregs17.hx22))))) hx11_m5 (by decide)
    obtain ⟨m7, rm7, hpcm7, hmm7, hx12_m7, hrm7⟩ := step_li_nat_ex (idx := 2134) (rd := .x12) (rd_nat := 14)
      (by omega) hpcm6 dec_2134 (by decide) (by decide) (by decide)
    obtain ⟨m8, rm8, hpcm8, hmm8, hx12_m8, hrm8⟩ := step_mul_nat_ex (idx := 2135) (rd := .x12)
      (by omega) hpcm7 dec_2135 hx12_m7 ((hrm7 .x18 (by decide)).trans ((hrm6 .x18 (by decide)).trans ((hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans hregs17.hx18))))))) (by decide)
    obtain ⟨m9, rm9, hpcm9, hmm9, hx12_m9, hrm9⟩ := step_add_nat_ex (idx := 2136) (rd := .x12)
      (by omega) hpcm8 dec_2136 ((hrm8 .x22 (by decide)).trans ((hrm7 .x22 (by decide)).trans ((hrm6 .x22 (by decide)).trans ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans hregs17.hx22)))))))) hx12_m8 (by decide)
    obtain ⟨m10, rm10, hpcm10, hmm10, hx13_m10, hrm10⟩ := step_addi_nat_ex (idx := 2137) (rd := .x13) (off := 0)
      (by omega) hpcm9 dec_2137 ((hrm9 .x9 (by decide)).trans ((hrm8 .x9 (by decide)).trans ((hrm7 .x9 (by decide)).trans ((hrm6 .x9 (by decide)).trans ((hrm5 .x9 (by decide)).trans ((hrm4 .x9 (by decide)).trans ((hrm3 .x9 (by decide)).trans ((hrm2 .x9 (by decide)).trans ((hrm1 .x9 (by decide)).trans hregs17.hx9))))))))) (by decide) (by decide) (by decide)
    obtain ⟨m11, rm11, hpcm11, hmm11, hx1_m11, hrm11⟩ := step_jal_ex (regions := regions) (s := m10)
      (idx := 2138) (target := 269) (rd := .x1) (by omega) hpcm10 dec_2138
      (pc_jal_bwd (idx := 2138) (off := 2089676) (target := 269) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm_m11_17 : m11.mem = s17.mem :=
      hmm11.trans (hmm10.trans (hmm9.trans (hmm8.trans (hmm7.trans (hmm6.trans (hmm5.trans (hmm4.trans (hmm3.trans (hmm2.trans hmm1)))))))))
    have hregs_m11 : RectRegs lay m11 :=
      RectRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrm11 r hne.2.2.2.2).trans ((hrm10 r hne.2.2.2.1).trans ((hrm9 r hne.2.2.1).trans
          ((hrm8 r hne.2.2.1).trans ((hrm7 r hne.2.2.1).trans ((hrm6 r hne.2.1).trans ((hrm5 r hne.2.1).trans
            ((hrm4 r hne.2.1).trans ((hrm3 r hne.1).trans ((hrm2 r hne.1).trans (hrm1 r hne.1))))))))))) hregs17
    obtain ⟨m12, rm12, hpcm12, hreg_m12, hmem_m12, hmul_m12⟩ := run_bi_mul_s (regions := regions) (s := m11)
      (dst := lay.slot 16) (pa := lay.slot 4) (pb := lay.slot 14) (L := FP_L_W)
      (sb := lay.sb) (tb := lay.tb) (ret := 2139)
      hslot16_ok hslot4_ok.toRead hslot14_ok.toRead hslot9_ok hslot10_ok hhdr
      hW_pos (by have := p.hW_lt; omega) (by omega)
      (Or.inr (by simp only [RectLayout.slot]; omega))
      (Or.inr (by simp only [RectLayout.slot]; omega))
      (Or.inl (by simp only [RectLayout.slot]; omega))
      (Or.inl (by simp only [RectLayout.slot]; omega))
      (Or.inr (by simp only [RectLayout.tb]; omega))
      (Or.inr (by simp only [RectLayout.tb]; omega))
      (Or.inr (by simp only [RectLayout.slot, RectLayout.tb]; omega))
      (Or.inr (by simp only [RectLayout.slot, RectLayout.tb]; omega))
      (Or.inr (by simp only [RectLayout.slot, RectLayout.tb]; omega))
      hpcm11 hx1_m11
      ((hrm11 .x10 (by decide)).trans ((hrm10 .x10 (by decide)).trans ((hrm9 .x10 (by decide)).trans ((hrm8 .x10 (by decide)).trans ((hrm7 .x10 (by decide)).trans ((hrm6 .x10 (by decide)).trans ((hrm5 .x10 (by decide)).trans ((hrm4 .x10 (by decide)).trans hx10_m3))))))))
      ((hrm11 .x11 (by decide)).trans ((hrm10 .x11 (by decide)).trans ((hrm9 .x11 (by decide)).trans ((hrm8 .x11 (by decide)).trans ((hrm7 .x11 (by decide)).trans hx11_m6)))))
      ((hrm11 .x12 (by decide)).trans ((hrm10 .x12 (by decide)).trans hx12_m9))
      ((hrm11 .x13 (by decide)).trans (by simpa using hx13_m10))
      hregs_m11.hx18 hregs_m11.hx21 hregs_m11.hx22
    have hregs_m12 : RectRegs lay m12 := RectRegs.of_calleeSaved hreg_m12 hregs_m11
    have hmem_m12_s : MemExcept s m12 (fun a => MulsHdr lay.sb a ∨ InRange a (lay.slot 9) (lay.slot 18)) := by
      have h1 : MemExcept s s17 (fun a => MulsHdr lay.sb a ∨ InRange a (lay.slot 9) (lay.slot 18)) :=
        (MemExcept.of_mem_eq hm16_s _).trans ((MemExcept.of_memOnlyIn_range hmem17).mono fun a ha => by
          right; simp only [InRange, RectLayout.slot] at ha ⊢; omega)
      have h2 : MemExcept s17 m12 (fun a => MulsHdr lay.sb a ∨ InRange a (lay.slot 9) (lay.slot 18)) :=
        (MemExcept.of_mem_eq hm_m11_17 _).trans (hmem_m12.mono fun a ha => by
          rcases ha with h|h|h
          · right; simp only [InRange, RectLayout.slot] at h ⊢; omega
          · left; exact h
          · right; simp only [InRange, RectLayout.slot] at h ⊢; omega)
      exact h1.trans h2
    have hprod_val : getS m12 (lay.slot 16) FP_L_W = q * MU j l := by
      have h4_val : getS m11 (lay.slot 4) FP_L_W = q := by
        rw [show getS m11 (lay.slot 4) FP_L_W = getS s17 (lay.slot 4) FP_L_W from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm_m11_17]]
        rw [hmem17.getS_eq (by have := hslot4_ok.lt_pow64; omega) (Or.inl (by simp only [RectLayout.slot]; omega))]
        rw [show getS s16 (lay.slot 4) FP_L_W = getS s (lay.slot 4) FP_L_W from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm16_s]]
        exact hq_mem
      have h14_val : getS m11 (lay.slot 14) FP_L_W = MU j l := by
        rw [show getS m11 (lay.slot 14) FP_L_W = getS s17 (lay.slot 14) FP_L_W from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm_m11_17], hsext17 p.hLMU_le_W]
        rw [show getS s16 (lay.muAddr j l) FP_L_MU = getS s (lay.muAddr j l) FP_L_MU from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm16_s]]
        exact hMU_mem l hlj
      have h2L : getS m12 (lay.slot 16) (2 * FP_L_W) = q * MU j l := by rw [hmul_m12, h4_val, h14_val]
      have htrunc := getS_trunc_eq (s := m12) (s' := m12) (dst := lay.slot 16) (src := lay.slot 16)
        (Ls := 2 * FP_L_W) (Ld := FP_L_W) hW_pos (by omega) (fun _ _ => rfl)
        (by rw [h2L]; exact (hprod_fit l hlj).1) (by rw [h2L]; exact (hprod_fit l hlj).2)
      rw [htrunc, h2L]
    -- 1125..1133: bi_sub(muRowAddr l, muRowAddr l, slot 16, FP_L_W)
    obtain ⟨u1, ru1, hpcu1, hmu1, hx5_u1, hru1⟩ := step_ld_ex (regions := regions) (s := m12)
      (idx := 2139) (addr := lay.sb + 80) (by omega) hpcm12 dec_2139
      (by rw [hregs_m12.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    have h80_m12 : rdW m12 (lay.sb + 80) = BitVec.ofNat 64 l := by
      rw [hmem_m12_s (lay.sb + 80) (by omega) (by
        simp only [MulsHdr, InRange, RectLayout.slot, RectLayout.tb]; rintro (h|h)
        · rcases h with h|h|h|h <;> omega
        · omega), h80]
    obtain ⟨u2, ru2, hpcu2, hmu2, hx5_u2, hru2⟩ := step_mul_nat_ex (idx := 2140) (rd := .x5)
      (by omega) hpcu1 dec_2140 (hx5_u1.trans h80_m12) ((hru1 .x18 (by decide)).trans hregs_m12.hx18) (by decide)
    obtain ⟨u3, ru3, hpcu3, hmu3, hx10_u3, hru3⟩ := step_add_nat_ex (idx := 2141) (rd := .x10)
      (by omega) hpcu2 dec_2141 ((hru2 .x25 (by decide)).trans ((hru1 .x25 (by decide)).trans hregs_m12.hx25)) hx5_u2 (by decide)
    obtain ⟨u4, ru4, hpcu4, hmu4, hx11_u4, hru4⟩ := step_addi_nat_ex (idx := 2142) (rd := .x11) (off := 0)
      (by omega) hpcu3 dec_2142 hx10_u3 (by decide) (by decide) (by decide)
    obtain ⟨u5, ru5, hpcu5, hmu5, hx12_u5, hru5⟩ := step_li_nat_ex (idx := 2143) (rd := .x12) (rd_nat := 16)
      (by omega) hpcu4 dec_2143 (by decide) (by decide) (by decide)
    obtain ⟨u6, ru6, hpcu6, hmu6, hx12_u6, hru6⟩ := step_mul_nat_ex (idx := 2144) (rd := .x12)
      (by omega) hpcu5 dec_2144 hx12_u5
      ((hru5 .x18 (by decide)).trans ((hru4 .x18 (by decide)).trans ((hru3 .x18 (by decide)).trans ((hru2 .x18 (by decide)).trans ((hru1 .x18 (by decide)).trans hregs_m12.hx18))))) (by decide)
    obtain ⟨u7, ru7, hpcu7, hmu7, hx12_u7, hru7⟩ := step_add_nat_ex (idx := 2145) (rd := .x12)
      (by omega) hpcu6 dec_2145
      ((hru6 .x22 (by decide)).trans ((hru5 .x22 (by decide)).trans ((hru4 .x22 (by decide)).trans ((hru3 .x22 (by decide)).trans ((hru2 .x22 (by decide)).trans ((hru1 .x22 (by decide)).trans hregs_m12.hx22))))))
      hx12_u6 (by decide)
    obtain ⟨u8, ru8, hpcu8, hmu8, hx13_u8, hru8⟩ := step_addi_nat_ex (idx := 2146) (rd := .x13) (off := 0)
      (by omega) hpcu7 dec_2146
      ((hru7 .x9 (by decide)).trans ((hru6 .x9 (by decide)).trans ((hru5 .x9 (by decide)).trans ((hru4 .x9 (by decide)).trans ((hru3 .x9 (by decide)).trans ((hru2 .x9 (by decide)).trans ((hru1 .x9 (by decide)).trans hregs_m12.hx9))))))) (by decide) (by decide) (by decide)
    obtain ⟨u9, ru9, hpcu9, hmu9, hx1_u9, hru9⟩ := step_jal_ex (regions := regions) (s := u8)
      (idx := 2147) (target := 151) (rd := .x1) (by omega) hpcu8 dec_2147
      (pc_jal_bwd (idx := 2147) (off := 2089168) (target := 151) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hmu9_m12 : u9.mem = m12.mem :=
      hmu9.trans (hmu8.trans (hmu7.trans (hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1)))))))
    obtain ⟨u10, ru10, hpcu10, hreg_u10, hmem_u10, hsub_u10⟩ := run_bi_sub (regions := regions) (s := u9)
      (dst := lay.muRowAddr l) (pa := lay.muRowAddr l) (pb := lay.slot 16) (L := FP_L_W) (ret := 2148)
      hmur_ok hmur_ok.toRead hslot16_1_ok.toRead (Or.inl rfl)
      (Or.inr (Or.inr (by simp only [RectLayout.slot, RectLayout.muRowAddr, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase]; omega)))
      (by have := p.hW_lt; omega) (by omega) hpcu9 hx1_u9
      ((hru9 .x10 (by decide)).trans ((hru8 .x10 (by decide)).trans ((hru7 .x10 (by decide)).trans ((hru6 .x10 (by decide)).trans ((hru5 .x10 (by decide)).trans ((hru4 .x10 (by decide)).trans hx10_u3))))))
      (((hru9 .x11 (by decide)).trans ((hru8 .x11 (by decide)).trans ((hru7 .x11 (by decide)).trans ((hru6 .x11 (by decide)).trans ((hru5 .x11 (by decide)).trans hx11_u4))))) |>.trans (by simp [RectLayout.muRowAddr]))
      ((hru9 .x12 (by decide)).trans ((hru8 .x12 (by decide)).trans hx12_u7))
      ((hru9 .x13 (by decide)).trans (by simpa using hx13_u8))
    have hregs_u9 : RectRegs lay u9 :=
      RectRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hru9 r hne.2.2.2.2.2).trans ((hru8 r hne.2.2.2.2.1).trans ((hru7 r hne.2.2.2.1).trans
          ((hru6 r hne.2.2.2.1).trans ((hru5 r hne.2.2.2.1).trans ((hru4 r hne.2.2.1).trans
            ((hru3 r hne.2.1).trans ((hru2 r hne.1).trans (hru1 r hne.1))))))))) hregs_m12
    have hregs_u10 : RectRegs lay u10 := RectRegs.of_leaf hreg_u10 hregs_u9
    -- 1134..1137: l := l + 1; J fl_rect_updm
    obtain ⟨u11, ru11, hpcu11, hmu11, hx5_u11, hru11⟩ := step_ld_ex (regions := regions) (s := u10)
      (idx := 2148) (addr := lay.sb + 80) (by omega) hpcu10 dec_2148
      (by rw [hregs_u10.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    have h80_u10 : rdW u10 (lay.sb + 80) = BitVec.ofNat 64 l := by
      rw [hmem_u10.rdW_eq (by omega) (by simp only [RectLayout.muRowAddr, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega),
        show rdW u9 (lay.sb + 80) = rdW m12 (lay.sb + 80) from by simp [rdW, MachineState.getMem, hmu9_m12], h80_m12]
    obtain ⟨u12, ru12, hpcu12, hmu12, hx5_u12, hru12⟩ := step_addi_nat_ex (idx := 2149) (rd := .x5) (off := 1)
      (by omega) hpcu11 dec_2149 (hx5_u11.trans h80_u10) (by decide) (by decide) (by decide)
    obtain ⟨u13, ru13, hpcu13, hwr_u13, hfr_u13, hru13⟩ := step_sd_ex (regions := regions) (s := u12)
      (idx := 2150) (addr := lay.sb + 80) (by omega) hpcu12 dec_2150
      (by rw [(hru12 .x21 (by decide)).trans ((hru11 .x21 (by decide)).trans hregs_u10.hx21),
        show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80w.1 hs80w.2.1 hs80w.2.2
    obtain ⟨u14, ru14, hpcu14, hmu14, hru14⟩ := step_j_ex (regions := regions) (s := u13)
      (idx := 2151) (target := 2112) (by omega) hpcu13 dec_2151
      (pc_jal_bwd (idx := 2151) (off := 2096996) (target := 2112) (by decide) (by decide) (by omega) (by omega))
    have hregs_u14 : RectRegs lay u14 :=
      RectRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hru14 r).trans ((hru13 r).trans ((hru12 r hne5).trans (hru11 r hne5)))) hregs_u10
    have hmem_step : MemExcept s u14 (RectUpdmMod lay j) := by
      have h1 : MemExcept s m12 (RectUpdmMod lay j) := hmem_m12_s.mono fun a ha => by
        rcases ha with h|h
        · right; left; exact h
        · right; right; left; exact h
      have h2 : MemExcept m12 u10 (RectUpdmMod lay j) := (MemExcept.of_mem_eq hmu9_m12 _).trans
        ((MemExcept.of_memOnlyIn_range hmem_u10).mono fun a ha => by
          right; right; right; simp only [InRange, RectLayout.muRowAddr] at ha ⊢
          have h1 : (l + 1) * (8 * FP_L_W) ≤ j * (8 * FP_L_W) := Nat.mul_le_mul_right _ hlj
          rw [Nat.add_mul, one_mul] at h1; omega)
      have h3 : MemExcept u10 u14 (RectUpdmMod lay j) :=
        ((MemExcept.of_mem_eq (hmu12.trans hmu11) _).trans
          (fun a halt hnot => hfr_u13 a halt (fun heq => hnot (by subst heq; left; rfl)))).trans
            (MemExcept.of_mem_eq hmu14 _)
      exact (h1.trans h2).trans h3
    have hmur_l_new : getS u14 (lay.muRowAddr l) FP_L_W = MU_cur l - q * MU j l := by
      have h_u9_l : getS u9 (lay.muRowAddr l) FP_L_W = MU_cur l := by
        rw [show getS u9 (lay.muRowAddr l) FP_L_W = getS m12 (lay.muRowAddr l) FP_L_W from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmu9_m12]]
        rw [hmem_m12_s.getS_eq hmur_ok.lt_pow64 (fun w hw => by
          intro h; rcases h with h|h
          · simp only [MulsHdr, InRange, RectLayout.muRowAddr, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at h
            rcases h with h|h|h|h <;> omega
          · simp only [InRange, RectLayout.slot, RectLayout.muRowAddr, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase] at h; omega)]
        exact hrem l le_rfl hlj
      have h_u9_p : getS u9 (lay.slot 16) FP_L_W = q * MU j l := by
        rw [show getS u9 (lay.slot 16) FP_L_W = getS m12 (lay.slot 16) FP_L_W from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmu9_m12]]
        exact hprod_val
      have h_u10 : getS u10 (lay.muRowAddr l) FP_L_W = MU_cur l - q * MU j l := by
        have h := getS_sub_of_mod hW_pos hsub_u10
          (by rw [h_u9_l, h_u9_p]; exact (hres_fit l hlj).1)
          (by rw [h_u9_l, h_u9_p]; exact (hres_fit l hlj).2)
        rwa [h_u9_l, h_u9_p] at h
      have h_u14 : getS u14 (lay.muRowAddr l) FP_L_W = getS u10 (lay.muRowAddr l) FP_L_W := by
        apply getS_congr; intro w hw
        have h13 := hfr_u13 (lay.muRowAddr l + 8 * w) (by have := hmur_ok.lt_pow64; omega)
          (by simp only [RectLayout.muRowAddr, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega)
        simp only [rdW, MachineState.getMem, hmu14, hmu12, hmu11] at h13 ⊢; exact h13
      rw [h_u14, h_u10]
    have hmur_other : ∀ t (ht : t < j), t ≠ l → getS u14 (lay.muRowAddr t) FP_L_W = getS s (lay.muRowAddr t) FP_L_W := by
      intro t ht hne
      have htk : t < k+1 := by omega
      have h1 : getS u14 (lay.muRowAddr t) FP_L_W = getS u10 (lay.muRowAddr t) FP_L_W := by
        apply getS_congr; intro w hw
        have h13 := hfr_u13 (lay.muRowAddr t + 8 * w) (by have := (lay.muRowAddr_ok htk).lt_pow64; omega)
          (by simp only [RectLayout.muRowAddr, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega)
        simp only [rdW, MachineState.getMem, hmu14, hmu12, hmu11] at h13 ⊢; exact h13
      have h2 : getS u10 (lay.muRowAddr t) FP_L_W = getS m12 (lay.muRowAddr t) FP_L_W := by
        rw [hmem_u10.getS_eq (by have := (lay.muRowAddr_ok htk).lt_pow64; omega) (by
          simp only [RectLayout.muRowAddr]
          by_cases hlt : t < l
          · left; have h1 := Nat.mul_le_mul_right (8 * FP_L_W) (show t + 1 ≤ l by omega); rw [Nat.add_mul, one_mul] at h1; omega
          · right; have h1 := Nat.mul_le_mul_right (8 * FP_L_W) (show l + 1 ≤ t by omega); rw [Nat.add_mul, one_mul] at h1; omega)]
        exact getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmu9_m12]
      have h3 : getS m12 (lay.muRowAddr t) FP_L_W = getS s (lay.muRowAddr t) FP_L_W :=
        hmem_m12_s.getS_eq (lay.muRowAddr_ok htk).lt_pow64 (fun w hw => by
          intro h; rcases h with h|h
          · simp only [MulsHdr, InRange, RectLayout.muRowAddr, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at h
            rcases h with h|h|h|h <;> omega
          · simp only [InRange, RectLayout.slot, RectLayout.muRowAddr, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase] at h; omega)
      rw [h1, h2, h3]
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ := ih (l + 1) u14 (by omega) hpcu14 hregs_u14
      (by rw [hmem_step (lay.sb + 72) (by omega) (by
        simp only [RectUpdmMod, MulsHdr, InRange, RectLayout.slot, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]
        rintro (h|h|h|h)
        · omega
        · rcases h with h|h|h|h <;> omega
        · omega
        · omega), h72])
      (by rw [show rdW u14 (lay.sb + 80) = rdW u13 (lay.sb + 80) from by simp [rdW, MachineState.getMem, hmu14], hwr_u13, hx5_u12])
      (by rw [hmem_step.getS_eq hslot4_ok.lt_pow64 (fun w hw => by
        simp only [RectUpdmMod, MulsHdr, InRange, RectLayout.slot, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]
        rintro (h|h|h|h)
        · omega
        · rcases h with h|h|h|h <;> omega
        · omega
        · omega), hq_mem])
      (fun t ht => by
        rw [hmem_step.getS_eq (lay.muAddr_ok hj ht).lt_pow64 (fun w hw => by
          have hlo : lay.muBase ≤ lay.muAddr j t + 8 * w := by simp only [RectLayout.muAddr]; omega
          have hle_mu : lay.muRowAddr j ≤ lay.muBase := by
            simp only [RectLayout.muRowAddr, RectLayout.muBase]
            exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hj.le) _
          simp only [RectUpdmMod, MulsHdr, InRange, RectLayout.slot, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at hlo hle_mu ⊢
          rintro (h|h|h|h)
          · omega
          · rcases h with h|h|h|h <;> omega
          · omega
          · omega)]
        exact hMU_mem t ht)
      (fun t ht => by
        by_cases htl : t = l
        · subst htl; exact hmur_l_new
        · rw [hmur_other t (by omega) htl]; exact hdone t (by omega))
      (fun t ht1 ht2 => by
        rw [hmur_other t ht2 (by omega)]; exact hrem t (by omega) ht2)
    have hmax : max FP_L_MU FP_L_W = FP_L_W := Nat.max_eq_right p.hLMU_le_W
    have hr1_16 := (((((((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)
    have hrm1_11 := ((((((((((GuardedRunsLe.of_exact rm1).thenDo (GuardedRunsLe.of_exact rm2)).thenDo (GuardedRunsLe.of_exact rm3)).thenDo (GuardedRunsLe.of_exact rm4)).thenDo (GuardedRunsLe.of_exact rm5)).thenDo (GuardedRunsLe.of_exact rm6)).thenDo (GuardedRunsLe.of_exact rm7)).thenDo (GuardedRunsLe.of_exact rm8)).thenDo (GuardedRunsLe.of_exact rm9)).thenDo (GuardedRunsLe.of_exact rm10)).thenDo (GuardedRunsLe.of_exact rm11)
    have hru1_9 := ((((((((GuardedRunsLe.of_exact ru1).thenDo (GuardedRunsLe.of_exact ru2)).thenDo (GuardedRunsLe.of_exact ru3)).thenDo (GuardedRunsLe.of_exact ru4)).thenDo (GuardedRunsLe.of_exact ru5)).thenDo (GuardedRunsLe.of_exact ru6)).thenDo (GuardedRunsLe.of_exact ru7)).thenDo (GuardedRunsLe.of_exact ru8)).thenDo (GuardedRunsLe.of_exact ru9)
    have hru11_14 := (((GuardedRunsLe.of_exact ru11).thenDo (GuardedRunsLe.of_exact ru12)).thenDo (GuardedRunsLe.of_exact ru13)).thenDo (GuardedRunsLe.of_exact ru14)
    have hr_body := ((((hr1_16.thenDo r17).thenDo hrm1_11).thenDo rm12).thenDo (hru1_9.thenDo ru10)).thenDo hru11_14
    refine ⟨sf, (hr_body.thenDo rf).mono (by rw [hmax, add_mul, one_mul] at *; omega) (by rw [hmax, add_mul, one_mul] at *; omega),
      hpcf, hregsf, hmem_step.trans hmemf, hdonef⟩

/-- Full verified `fl_rect_updm` (`1096..1137` -> `1138`). -/
theorem run_fl_rect_updm {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (p : FPParams) (MU : Nat → Nat → Int)
    {s : State} {j : Nat} (hj : j < k+1) (q : Int) (MU_cur : Nat → Int)
    (hprod_fit : ∀ l < j, -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q * MU j l ∧ q * MU j l < 2 ^ (64 * FP_L_W - 1))
    (hres_fit : ∀ l < j, -(2 ^ (64 * FP_L_W - 1) : Int) ≤ MU_cur l - q * MU j l ∧ MU_cur l - q * MU j l < 2 ^ (64 * FP_L_W - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2110))
    (hregs : RectRegs lay s)
    (h72 : rdW s (lay.sb + 72) = BitVec.ofNat 64 j)
    (hq_mem : getS s (lay.slot 4) FP_L_W = q)
    (hMU_mem : ∀ t < j, getS s (lay.muAddr j t) FP_L_MU = MU j t)
    (hMUr_mem : ∀ t < j, getS s (lay.muRowAddr t) FP_L_W = MU_cur t) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyFPUpdm k) (cyFPUpdm k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 2152) ∧
      RectRegs lay sf ∧
      MemExcept s sf (RectUpdmMod lay j) ∧
      (∀ t < j, getS sf (lay.muRowAddr t) FP_L_W = MU_cur t - q * MU j t) := by
  have hsb_lt := lay.sb_lt_pow64
  have hs80w := lay.hdr_ok.word (show 10 < 32 by decide)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_li_nat_ex (idx := 2110) (rd := .x5) (rd_nat := 0)
    (by omega) hpc dec_2110 (by decide) (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1)
    (idx := 2111) (addr := lay.sb + 80) (by omega) hpc1 dec_2111
    (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
    hs80w.1 hs80w.2.1 hs80w.2.2
  have hregs2 : RectRegs lay s2 :=
    RectRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr2 r).trans (hr1 r hne5)) hregs
  have hmem2 : MemExcept s s2 (RectUpdmMod lay j) :=
    (MemExcept.of_mem_eq hm1 _).trans (fun a halt hnot => hfr2 a halt (fun heq => hnot (by subst heq; left; rfl)))
  have hmem2_eq : MemExcept s s2 (fun a => a = lay.sb + 80) :=
    (MemExcept.of_mem_eq hm1 _).trans (fun a halt hnot => hfr2 a halt hnot)
  obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ :=
    fl_rect_updm_loop lay p MU hj q MU_cur hprod_fit hres_fit j 0 s2 (by omega) hpc2 hregs2
      (by rw [hmem2_eq (lay.sb + 72) (by omega) (by omega), h72])
      (hwr2.trans hx5_1)
      (by rw [hmem2_eq.getS_eq (by have := (lay.slot_ok (idx := 4) (w := 1) (by decide)).lt_pow64; omega) (fun t _ => by simp only [RectLayout.slot, RectLayout.tb]; omega), hq_mem])
      (fun t ht => by rw [hmem2_eq.getS_eq (lay.muAddr_ok hj ht).lt_pow64 (fun w _ => by simp only [RectLayout.muAddr, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega)]; exact hMU_mem t ht)
      (fun t ht => by omega)
      (fun t _ ht => by rw [hmem2_eq.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun w _ => by simp only [RectLayout.muRowAddr, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega)]; exact hMUr_mem t ht)
  have hj_le_k : j ≤ k := by omega
  have hmul : j * (50 + (7 + 9 * FP_L_W) + (120 + 64 * FP_L_W + FP_L_W * (13 + 21 * FP_L_W)) + (4 + 15 * FP_L_W)) ≤
      k * (50 + (7 + 9 * FP_L_W) + (120 + 64 * FP_L_W + FP_L_W * (13 + 21 * FP_L_W)) + (4 + 15 * FP_L_W)) :=
    Nat.mul_le_mul_right _ hj_le_k
  refine ⟨sf, (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo rf).mono
    (by unfold cyFPUpdm; omega) (by unfold cyFPUpdm; omega), hpcf, hregsf, hmem2.trans hmemf, hdonef⟩


#print axioms run_fl_rect_updb
#print axioms run_fl_rect_updm
end HermiteSVP.Gen
