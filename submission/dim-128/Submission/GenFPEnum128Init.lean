import Submission.GenBiAddmul128
import Submission.FPEnumFastMath

/-!
# Verified `fp_enum_block128` Initialization (`GenFPEnum128Init`, PC `2085..2181 → 2182`)

Certifies:
1. `run_en128_init_hdr` (`2085..2114`): computes `eb = sbEnd`, writes `sb+240 = eb`, `eb+0 = ra`,
   `eb+8 = a`, `eb+48 = q`, `eb+40 = 0`, and all 8 `int128`-stride `EnumPtrs`.
2. `run_en128_init_arrs` (`2115..2129`): zeroes `xArr[2*q]`, `bestX[2*q]`, sets `bestX[0] := 1`,
   zeroes `nzArr[q]`.
3. `run_en128_init_rem0` (`2130..2181`): computes `rem0 = bestRem = rem[q] = fpRem0 (D a)`,
   sets `cur_r = q - 1`, falls into `lbl_en128_fresh (2182)`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Exact cycle budget for `fp_enum_block128` initialization (`2085..2181 → 2182`). -/
def cyEn128Init (q : Nat) : Nat :=
  180 + 30 * q + (3 + 6 * (2 * FP_L_W)) + (4 + 15 * FP_L_W) +
  (5 + 6 * FP_L_W) + (175 + 170 * FP_L_W + 128 * FP_L_W * (76 + 40 * FP_L_W)) +
  (4 + 15 * FP_L_W) + 2 * (3 + 8 * FP_L_W)

private theorem fpRegs_of_leaf_init {regions : MemoryRegions} {k inL outL : Nat}
    {lay : FPLayout regions k inL outL} {s s' : State}
    (h : ∀ r, IsNotLeafTemp r → s'.getReg r = s.getReg r) (hr : FPRegs lay s) :
    FPRegs lay s' :=
  FPRegs.of_sregs (fun r hmem => h r (by
    rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hr

private theorem fpRegs_of_cs_init {regions : MemoryRegions} {k inL outL : Nat}
    {lay : FPLayout regions k inL outL} {s s' : State}
    (h : ∀ r, IsCalleeSaved r → r ≠ .x1 → s'.getReg r = s.getReg r) (hr : FPRegs lay s) :
    FPRegs lay s' :=
  FPRegs.of_sregs (fun r hmem => h r
    (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [IsCalleeSaved])
    (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hr

private theorem cdivMod_to_enumScratch128 {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a : Nat}
    (h : CdivMod (elay.slot 4) FP_L_W elay.sb elay.tb a) : EnumScratchMod elay a := by
  unfold CdivMod SdivHdr InRange at h
  unfold EnumScratchMod InRange
  simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢
  rcases h with h|h|(h|h|h)|h|h|h
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))

/-- Part 1 (`2085..2114`): computes `eb`, saves `sb+240`, `eb+0=ra`, `eb+8=a`, `eb+48=q`, `eb+40=0`, and `EnumPtrs`. -/
private theorem run_en128_init_hdr {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b ret : Nat} {s : State}
    (hq_pos : 0 < b - a) (hab : b ≤ k)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_enum_block128))
    (hregs : FPRegs elay.toFPLayout s)
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 b) :
    ∃ sf : State, GuardedRunsLe regions s sf 35 35 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 2115) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (fun addr => addr = elay.sb + 240 ∨ InRange addr elay.eb (elay.eb + 128)) ∧
      EnumPtrs elay a b sf ∧
      rdW sf (elay.eb + 0) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      sf.getReg .x5 = BitVec.ofNat 64 elay.eb ∧
      sf.getReg .x6 = BitVec.ofNat 64 (b - a) := by
  have hkN := elay.hkN; have hN_lt : FP_N < 2 ^ 20 := by decide
  have hlt_h := elay.ehdr_ok.lt_pow64
  have hlt_s := elay.hdr_ok.lt_pow64
  have hge_eb : elay.sb + 240 < elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega
  have hlt_eb : ∀ off < 128, elay.eb + off < 2 ^ 64 := fun off hoff => by omega
  have hne_eb : ∀ a b : Nat, a ≠ b → elay.eb + a ≠ elay.eb + b := fun a b h heq => h (Nat.add_left_cancel heq)
  have hlt_s240 : elay.sb + 240 < 2 ^ 64 := by omega
  have hne_s_e : ∀ off : Nat, elay.sb + 240 ≠ elay.eb + off := fun off => by omega
  have hs240 := elay.hdr_ok.word (show 30 < 32 by decide)
  have he0 := elay.ehdr_ok.word (show 0 < 16 by decide)
  have he1 := elay.ehdr_ok.word (show 1 < 16 by decide)
  have he5 := elay.ehdr_ok.word (show 5 < 16 by decide)
  have he6 := elay.ehdr_ok.word (show 6 < 16 by decide)
  have he8 := elay.ehdr_ok.word (show 8 < 16 by decide)
  have he9 := elay.ehdr_ok.word (show 9 < 16 by decide)
  have he10 := elay.ehdr_ok.word (show 10 < 16 by decide)
  have he11 := elay.ehdr_ok.word (show 11 < 16 by decide)
  have he12 := elay.ehdr_ok.word (show 12 < 16 by decide)
  have he13 := elay.ehdr_ok.word (show 13 < 16 by decide)
  have he14 := elay.ehdr_ok.word (show 14 < 16 by decide)
  have he15 := elay.ehdr_ok.word (show 15 < 16 by decide)
  -- 2085..2090: eb = muBase + (k*(k-1)/2)*520
  obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_addi_neg1_ex (idx := 2085) (by decide) hpc dec_2085 hregs.hx8 (by omega) (by omega) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_mul_nat_ex (idx := 2086) (by decide) hpc1 dec_2086 ((hr1 .x8 (by decide)).trans hregs.hx8) hx6_1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_srli1_nat_ex (idx := 2087) (by decide) hpc2 dec_2087 hx6_2 (by
    have h1 : k * (k - 1) ≤ FP_N * FP_N := Nat.mul_le_mul hkN (le_trans (Nat.sub_le k 1) hkN)
    have h2 : FP_N * FP_N < 2 ^ 40 := by decide
    exact lt_of_le_of_lt h1 (lt_trans h2 (by decide))) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ := step_li_nat_ex (idx := 2088) (rd := .x5) (rd_nat := 8 * FP_L_MU) (by decide) hpc3 dec_2088 (by decide) (by decide) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_mul_nat_ex (idx := 2089) (by decide) hpc4 dec_2089 ((hr4 .x6 (by decide)).trans hx6_3) hx5_4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ := step_add_nat_ex (idx := 2090) (by decide) hpc5 dec_2090
    ((hr5 .x26 (by decide)).trans ((hr4 .x26 (by decide)).trans ((hr3 .x26 (by decide)).trans
      ((hr2 .x26 (by decide)).trans ((hr1 .x26 (by decide)).trans hregs.hx26))))) hx6_5 (by decide)
  have hx5_6v : s6.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_6
  have hm6_s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
  have hkeep6 : ∀ r, r ≠ .x5 → r ≠ .x6 → s6.getReg r = s.getReg r := fun r h5 h6 =>
    (hr6 r h5).trans ((hr5 r h6).trans ((hr4 r h5).trans ((hr3 r h6).trans ((hr2 r h6).trans (hr1 r h6)))))
  have hregs6 : FPRegs elay.toFPLayout s6 := FPRegs.of_sregs (fun r hmem =>
    hkeep6 r (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
             (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs
  -- 2091..2096: store eb, ra, a, q, 0
  obtain ⟨s7, r7, hpc7, hwr7, hfr7, hr7⟩ := step_sd_ex (idx := 2091) (addr := elay.sb + 240) (by decide) hpc6 dec_2091
    (by rw [hregs6.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2
  obtain ⟨s8, r8, hpc8, hwr8, hfr8, hr8⟩ := step_sd_ex (idx := 2092) (addr := elay.eb + 0) (by decide) hpc7 dec_2092
    (by rw [(hr7 .x5).trans hx5_6v, sext12_zero, BitVec.add_zero]; rfl) he0.1 he0.2.1 he0.2.2
  obtain ⟨s9, r9, hpc9, hwr9, hfr9, hr9⟩ := step_sd_ex (idx := 2093) (addr := elay.eb + 8) (by decide) hpc8 dec_2093
    (by rw [(hr8 .x5).trans ((hr7 .x5).trans hx5_6v), show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) he1.1 he1.2.1 he1.2.2
  obtain ⟨s10, r10, hpc10, hm10, hx6_10, hr10⟩ := step_sub_nat_ex (idx := 2094) (by decide) hpc9 dec_2094
    ((hr9 .x11).trans ((hr8 .x11).trans ((hr7 .x11).trans ((hkeep6 .x11 (by decide) (by decide)).trans hx11))))
    ((hr9 .x10).trans ((hr8 .x10).trans ((hr7 .x10).trans ((hkeep6 .x10 (by decide) (by decide)).trans hx10))))
    (by omega) (by omega) (by decide)
  have hx5_10 : s10.getReg .x5 = BitVec.ofNat 64 elay.eb :=
    (hr10 .x5 (by decide)).trans ((hr9 .x5).trans ((hr8 .x5).trans ((hr7 .x5).trans hx5_6v)))
  obtain ⟨s11, r11, hpc11, hwr11, hfr11, hr11⟩ := step_sd_ex (idx := 2095) (addr := elay.eb + 48) (by decide) hpc10 dec_2095
    (by rw [hx5_10, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) he6.1 he6.2.1 he6.2.2
  obtain ⟨s12, r12, hpc12, hwr12, hfr12, hr12⟩ := step_sd_ex (idx := 2096) (addr := elay.eb + 40) (by decide) hpc11 dec_2096
    (by rw [(hr11 .x5).trans hx5_10, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) he5.1 he5.2.1 he5.2.2
  have hx5_12 : s12.getReg .x5 = BitVec.ofNat 64 elay.eb := (hr12 .x5).trans ((hr11 .x5).trans hx5_10)
  have hx6_12 : s12.getReg .x6 = BitVec.ofNat 64 (b - a) := (hr12 .x6).trans ((hr11 .x6).trans hx6_10)
  have hregs12 : FPRegs elay.toFPLayout s12 := FPRegs.of_sregs (fun r hmem =>
    (hr12 r).trans ((hr11 r).trans ((hr10 r (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
      ((hr9 r).trans ((hr8 r).trans (hr7 r)))))) hregs6
  -- 2097..2114: 8 array pointers into eb+64..120
  obtain ⟨s13, r13, hpc13, hm13, hx7_13, hr13⟩ := step_addi_nat_ex (idx := 2097) (rd := .x7) (off := 128) (by decide) hpc12 dec_2097 hx5_12 (by decide) (by decide) (by decide)
  obtain ⟨s14, r14, hpc14, hwr14, hfr14, hr14⟩ := step_sd_ex (idx := 2098) (addr := elay.eb + 64) (by decide) hpc13 dec_2098
    (by rw [(hr13 .x5 (by decide)).trans hx5_12, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]) he8.1 he8.2.1 he8.2.2
  obtain ⟨s15, r15, hpc15, hm15, hx7_15, hr15⟩ := step_addi_nat_ex (idx := 2099) (rd := .x7) (off := 16 * FP_MAX_Q) (by decide) hpc14 dec_2099
    ((hr14 .x7).trans hx7_13) (by decide) (by decide) (by decide)
  obtain ⟨s16, r16, hpc16, hwr16, hfr16, hr16⟩ := step_sd_ex (idx := 2100) (addr := elay.eb + 72) (by decide) hpc15 dec_2100
    (by rw [(hr15 .x5 (by decide)).trans ((hr14 .x5).trans ((hr13 .x5 (by decide)).trans hx5_12)),
            show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)]) he9.1 he9.2.1 he9.2.2
  obtain ⟨s17, r17, hpc17, hm17, hx7_17, hr17⟩ := step_addi_nat_ex (idx := 2101) (rd := .x7) (off := 16 * FP_MAX_Q) (by decide) hpc16 dec_2101
    ((hr16 .x7).trans hx7_15) (by decide) (by decide) (by decide)
  obtain ⟨s18, r18, hpc18, hwr18, hfr18, hr18⟩ := step_sd_ex (idx := 2102) (addr := elay.eb + 80) (by decide) hpc17 dec_2102
    (by rw [(hr17 .x5 (by decide)).trans ((hr16 .x5).trans ((hr15 .x5 (by decide)).trans ((hr14 .x5).trans ((hr13 .x5 (by decide)).trans hx5_12)))),
            show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)]) he10.1 he10.2.1 he10.2.2
  obtain ⟨s19, r19, hpc19, hm19, hx7_19, hr19⟩ := step_addi_nat_ex (idx := 2103) (rd := .x7) (off := 16 * FP_MAX_Q) (by decide) hpc18 dec_2103
    ((hr18 .x7).trans hx7_17) (by decide) (by decide) (by decide)
  obtain ⟨s20, r20, hpc20, hwr20, hfr20, hr20⟩ := step_sd_ex (idx := 2104) (addr := elay.eb + 88) (by decide) hpc19 dec_2104
    (by rw [(hr19 .x5 (by decide)).trans ((hr18 .x5).trans ((hr17 .x5 (by decide)).trans ((hr16 .x5).trans ((hr15 .x5 (by decide)).trans ((hr14 .x5).trans ((hr13 .x5 (by decide)).trans hx5_12)))))),
            show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)]) he11.1 he11.2.1 he11.2.2
  obtain ⟨s21, r21, hpc21, hm21, hx7_21, hr21⟩ := step_addi_nat_ex (idx := 2105) (rd := .x7) (off := 8 * FP_MAX_Q) (by decide) hpc20 dec_2105
    ((hr20 .x7).trans hx7_19) (by decide) (by decide) (by decide)
  obtain ⟨s22, r22, hpc22, hwr22, hfr22, hr22⟩ := step_sd_ex (idx := 2106) (addr := elay.eb + 96) (by decide) hpc21 dec_2106
    (by rw [(hr21 .x5 (by decide)).trans ((hr20 .x5).trans ((hr19 .x5 (by decide)).trans ((hr18 .x5).trans ((hr17 .x5 (by decide)).trans ((hr16 .x5).trans ((hr15 .x5 (by decide)).trans ((hr14 .x5).trans ((hr13 .x5 (by decide)).trans hx5_12)))))))),
            show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)]) he12.1 he12.2.1 he12.2.2
  have hkeep22 : ∀ r, r ≠ .x7 → s22.getReg r = s12.getReg r := fun r h7 =>
    (hr22 r).trans ((hr21 r h7).trans ((hr20 r).trans ((hr19 r h7).trans ((hr18 r).trans ((hr17 r h7).trans
      ((hr16 r).trans ((hr15 r h7).trans ((hr14 r).trans (hr13 r h7)))))))))
  obtain ⟨s23, r23, hpc23, hm23, hx28_23, hr23⟩ := step_li_nat_ex (idx := 2107) (rd := .x28) (rd_nat := FP_MAX_Q + 1) (by decide) hpc22 dec_2107 (by decide) (by decide) (by decide)
  obtain ⟨s24, r24, hpc24, hm24, hx28_24, hr24⟩ := step_mul_nat_ex (idx := 2108) (by decide) hpc23 dec_2108 hx28_23
    ((hr23 .x18 (by decide)).trans ((hkeep22 .x18 (by decide)).trans hregs12.hx18)) (by decide)
  obtain ⟨s25, r25, hpc25, hm25, hx7_25, hr25⟩ := step_add_nat_ex (idx := 2109) (by decide) hpc24 dec_2109
    ((hr24 .x7 (by decide)).trans ((hr23 .x7 (by decide)).trans ((hr22 .x7).trans hx7_21))) hx28_24 (by decide)
  obtain ⟨s26, r26, hpc26, hwr26, hfr26, hr26⟩ := step_sd_ex (idx := 2110) (addr := elay.eb + 104) (by decide) hpc25 dec_2110
    (by rw [(hr25 .x5 (by decide)).trans ((hr24 .x5 (by decide)).trans ((hr23 .x5 (by decide)).trans ((hkeep22 .x5 (by decide)).trans hx5_12))),
            show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)]) he13.1 he13.2.1 he13.2.2
  have hx18_26 : s26.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) :=
    (hr26 .x18).trans ((hr25 .x18 (by decide)).trans ((hr24 .x18 (by decide)).trans ((hr23 .x18 (by decide)).trans ((hkeep22 .x18 (by decide)).trans hregs12.hx18))))
  obtain ⟨s27, r27, hpc27, hm27, hx7_27, hr27⟩ := step_add_nat_ex (idx := 2111) (by decide) hpc26 dec_2111 ((hr26 .x7).trans hx7_25) hx18_26 (by decide)
  obtain ⟨s28, r28, hpc28, hwr28, hfr28, hr28⟩ := step_sd_ex (idx := 2112) (addr := elay.eb + 112) (by decide) hpc27 dec_2112
    (by rw [(hr27 .x5 (by decide)).trans ((hr26 .x5).trans ((hr25 .x5 (by decide)).trans ((hr24 .x5 (by decide)).trans ((hr23 .x5 (by decide)).trans ((hkeep22 .x5 (by decide)).trans hx5_12))))),
            show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)]) he14.1 he14.2.1 he14.2.2
  obtain ⟨s29, r29, hpc29, hm29, hx7_29, hr29⟩ := step_add_nat_ex (idx := 2113) (by decide) hpc28 dec_2113 ((hr28 .x7).trans hx7_27) ((hr28 .x18).trans ((hr27 .x18 (by decide)).trans hx18_26)) (by decide)
  obtain ⟨s30, r30, hpc30, hwr30, hfr30, hr30⟩ := step_sd_ex (idx := 2114) (addr := elay.eb + 120) (by decide) hpc29 dec_2114
    (by rw [(hr29 .x5 (by decide)).trans ((hr28 .x5).trans ((hr27 .x5 (by decide)).trans ((hr26 .x5).trans ((hr25 .x5 (by decide)).trans ((hr24 .x5 (by decide)).trans ((hr23 .x5 (by decide)).trans ((hkeep22 .x5 (by decide)).trans hx5_12))))))),
            show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)]) he15.1 he15.2.1 he15.2.2
  have hkeep30 : ∀ r, r ≠ .x7 → r ≠ .x28 → s30.getReg r = s12.getReg r := fun r h7 h28 =>
    (hr30 r).trans ((hr29 r h7).trans ((hr28 r).trans ((hr27 r h7).trans ((hr26 r).trans ((hr25 r h7).trans
      ((hr24 r h28).trans ((hr23 r h28).trans (hkeep22 r h7))))))))
  have hregs30 : FPRegs elay.toFPLayout s30 := FPRegs.of_sregs (fun r hmem =>
    hkeep30 r (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
              (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs12
  have hmem30_s : MemExcept s s30 (fun addr => addr = elay.sb + 240 ∨ InRange addr elay.eb (elay.eb + 128)) := fun addr ha hnot => by
    have hne_s : addr ≠ elay.sb + 240 := fun h => hnot (Or.inl h)
    have hne_e : ∀ off < 128, addr ≠ elay.eb + off := fun off hoff heq => hnot (Or.inr ⟨by omega, by omega⟩)
    rw [hfr30 addr ha (hne_e 120 (by decide)), rdW_of_mem_eq hm29, hfr28 addr ha (hne_e 112 (by decide)), rdW_of_mem_eq hm27,
        hfr26 addr ha (hne_e 104 (by decide)), rdW_of_mem_eq (hm25.trans (hm24.trans hm23)),
        hfr22 addr ha (hne_e 96 (by decide)), rdW_of_mem_eq hm21, hfr20 addr ha (hne_e 88 (by decide)), rdW_of_mem_eq hm19,
        hfr18 addr ha (hne_e 80 (by decide)), rdW_of_mem_eq hm17, hfr16 addr ha (hne_e 72 (by decide)), rdW_of_mem_eq hm15,
        hfr14 addr ha (hne_e 64 (by decide)), rdW_of_mem_eq hm13, hfr12 addr ha (hne_e 40 (by decide)),
        hfr11 addr ha (hne_e 48 (by decide)), rdW_of_mem_eq hm10, hfr9 addr ha (hne_e 8 (by decide)),
        hfr8 addr ha (hne_e 0 (by decide)), hfr7 addr ha hne_s, rdW_of_mem_eq hm6_s]
  have hfr_tail : ∀ addr, addr < 2 ^ 64 → (∀ off ∈ ([64, 72, 80, 88, 96, 104, 112, 120] : List Nat), addr ≠ elay.eb + off) →
      rdW s30 addr = rdW s12 addr := fun addr ha hne => by
    rw [hfr30 addr ha (hne 120 (by decide)), rdW_of_mem_eq hm29, hfr28 addr ha (hne 112 (by decide)), rdW_of_mem_eq hm27,
        hfr26 addr ha (hne 104 (by decide)), rdW_of_mem_eq (hm25.trans (hm24.trans hm23)),
        hfr22 addr ha (hne 96 (by decide)), rdW_of_mem_eq hm21, hfr20 addr ha (hne 88 (by decide)), rdW_of_mem_eq hm19,
        hfr18 addr ha (hne 80 (by decide)), rdW_of_mem_eq hm17, hfr16 addr ha (hne 72 (by decide)), rdW_of_mem_eq hm15,
        hfr14 addr ha (hne 64 (by decide)), rdW_of_mem_eq hm13]
  have hne_lt64 : ∀ a < 64, ∀ off ∈ ([64, 72, 80, 88, 96, 104, 112, 120] : List Nat), elay.eb + a ≠ elay.eb + off := by
    intro a ha off hoff
    have hge64 : 64 ≤ off := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact hne_eb a off (Nat.ne_of_lt (Nat.lt_of_lt_of_le ha hge64))
  have hptrs30 : EnumPtrs elay a b s30 := {
    heb := by
      rw [hfr_tail _ hlt_s240 (fun off _ => hne_s_e off),
          hfr12 _ hlt_s240 (hne_s_e 40), hfr11 _ hlt_s240 (hne_s_e 48), rdW_of_mem_eq hm10,
          hfr9 _ hlt_s240 (hne_s_e 8), hfr8 _ hlt_s240 (hne_s_e 0), hwr7, hx5_6v]
    ha := by
      rw [hfr_tail _ (hlt_eb 8 (by decide)) (hne_lt64 8 (by decide)),
          hfr12 _ (hlt_eb 8 (by decide)) (hne_eb 8 40 (by decide)),
          hfr11 _ (hlt_eb 8 (by decide)) (hne_eb 8 48 (by decide)), rdW_of_mem_eq hm10, hwr9,
          hr8 .x10, hr7 .x10, hkeep6 .x10 (by decide) (by decide), hx10]
    hq := by
      rw [hfr_tail _ (hlt_eb 48 (by decide)) (hne_lt64 48 (by decide)),
          hfr12 _ (hlt_eb 48 (by decide)) (hne_eb 48 40 (by decide)), hwr11, hx6_10]
    hpx := by
      rw [hfr30 _ (hlt_eb 64 (by decide)) (hne_eb 64 120 (by decide)), rdW_of_mem_eq hm29,
          hfr28 _ (hlt_eb 64 (by decide)) (hne_eb 64 112 (by decide)), rdW_of_mem_eq hm27,
          hfr26 _ (hlt_eb 64 (by decide)) (hne_eb 64 104 (by decide)), rdW_of_mem_eq (hm25.trans (hm24.trans hm23)),
          hfr22 _ (hlt_eb 64 (by decide)) (hne_eb 64 96 (by decide)), rdW_of_mem_eq hm21,
          hfr20 _ (hlt_eb 64 (by decide)) (hne_eb 64 88 (by decide)), rdW_of_mem_eq hm19,
          hfr18 _ (hlt_eb 64 (by decide)) (hne_eb 64 80 (by decide)), rdW_of_mem_eq hm17,
          hfr16 _ (hlt_eb 64 (by decide)) (hne_eb 64 72 (by decide)), rdW_of_mem_eq hm15, hwr14, hx7_13]; rfl
    hpbx := by
      rw [hfr30 _ (hlt_eb 72 (by decide)) (hne_eb 72 120 (by decide)), rdW_of_mem_eq hm29,
          hfr28 _ (hlt_eb 72 (by decide)) (hne_eb 72 112 (by decide)), rdW_of_mem_eq hm27,
          hfr26 _ (hlt_eb 72 (by decide)) (hne_eb 72 104 (by decide)), rdW_of_mem_eq (hm25.trans (hm24.trans hm23)),
          hfr22 _ (hlt_eb 72 (by decide)) (hne_eb 72 96 (by decide)), rdW_of_mem_eq hm21,
          hfr20 _ (hlt_eb 72 (by decide)) (hne_eb 72 88 (by decide)), rdW_of_mem_eq hm19,
          hfr18 _ (hlt_eb 72 (by decide)) (hne_eb 72 80 (by decide)), rdW_of_mem_eq hm17, hwr16, hx7_15]; rfl
    hphi := by
      rw [hfr30 _ (hlt_eb 80 (by decide)) (hne_eb 80 120 (by decide)), rdW_of_mem_eq hm29,
          hfr28 _ (hlt_eb 80 (by decide)) (hne_eb 80 112 (by decide)), rdW_of_mem_eq hm27,
          hfr26 _ (hlt_eb 80 (by decide)) (hne_eb 80 104 (by decide)), rdW_of_mem_eq (hm25.trans (hm24.trans hm23)),
          hfr22 _ (hlt_eb 80 (by decide)) (hne_eb 80 96 (by decide)), rdW_of_mem_eq hm21,
          hfr20 _ (hlt_eb 80 (by decide)) (hne_eb 80 88 (by decide)), rdW_of_mem_eq hm19, hwr18, hx7_17]; rfl
    hpnz := by
      rw [hfr30 _ (hlt_eb 88 (by decide)) (hne_eb 88 120 (by decide)), rdW_of_mem_eq hm29,
          hfr28 _ (hlt_eb 88 (by decide)) (hne_eb 88 112 (by decide)), rdW_of_mem_eq hm27,
          hfr26 _ (hlt_eb 88 (by decide)) (hne_eb 88 104 (by decide)), rdW_of_mem_eq (hm25.trans (hm24.trans hm23)),
          hfr22 _ (hlt_eb 88 (by decide)) (hne_eb 88 96 (by decide)), rdW_of_mem_eq hm21, hwr20, hx7_19]; rfl
    hprem := by
      rw [hfr30 _ (hlt_eb 96 (by decide)) (hne_eb 96 120 (by decide)), rdW_of_mem_eq hm29,
          hfr28 _ (hlt_eb 96 (by decide)) (hne_eb 96 112 (by decide)), rdW_of_mem_eq hm27,
          hfr26 _ (hlt_eb 96 (by decide)) (hne_eb 96 104 (by decide)), rdW_of_mem_eq (hm25.trans (hm24.trans hm23)), hwr22, hx7_21]; rfl
    hpbr := by
      rw [hfr30 _ (hlt_eb 104 (by decide)) (hne_eb 104 120 (by decide)), rdW_of_mem_eq hm29,
          hfr28 _ (hlt_eb 104 (by decide)) (hne_eb 104 112 (by decide)), rdW_of_mem_eq hm27, hwr26, hx7_25]; rfl
    hpr0 := by
      rw [hfr30 _ (hlt_eb 112 (by decide)) (hne_eb 112 120 (by decide)), rdW_of_mem_eq hm29, hwr28, hx7_27]; rfl
    hpsj := by rw [hwr30, hx7_29]; rfl
  }
  have hra30 : rdW s30 (elay.eb + 0) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hfr_tail _ (hlt_eb 0 (by decide)) (hne_lt64 0 (by decide)),
        hfr12 _ (hlt_eb 0 (by decide)) (hne_eb 0 40 (by decide)),
        hfr11 _ (hlt_eb 0 (by decide)) (hne_eb 0 48 (by decide)), rdW_of_mem_eq hm10,
        hfr9 _ (hlt_eb 0 (by decide)) (hne_eb 0 8 (by decide)), hwr8, hr7 .x1, hkeep6 .x1 (by decide) (by decide), hra]
  have ha1 := ((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
    (((GuardedRunsLe.of_exact r7).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9))
  have ha2 := ((((((GuardedRunsLe.of_exact r10).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo
    (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo
    ((((GuardedRunsLe.of_exact r16).thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19))
  have ha3 := ((((((GuardedRunsLe.of_exact r20).thenDo (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo
    (GuardedRunsLe.of_exact r23)).thenDo (GuardedRunsLe.of_exact r24)).thenDo (GuardedRunsLe.of_exact r25)).thenDo
    (((((GuardedRunsLe.of_exact r26).thenDo (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo
      (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30))
  exact ⟨s30, ((ha1.thenDo ha2).thenDo ha3).mono (by omega) (by omega), hpc30, hregs30, hmem30_s, hptrs30, hra30,
    (hkeep30 .x5 (by decide) (by decide)).trans hx5_12, (hkeep30 .x6 (by decide) (by decide)).trans hx6_12⟩

/-- Part 2 (`2115..2129 → 2130`): zeroes `xArr[2*q]`, `bestX[2*q]`, sets `bestX[0] := 1`, zeroes `nzArr[q]`. -/
private theorem run_en128_init_arrs {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b : Nat} {s : State}
    (hq_pos : 0 < b - a) (hq_le : b - a ≤ FP_MAX_Q)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2115))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 elay.eb)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 (b - a)) :
    ∃ sf : State, GuardedRunsLe regions s sf (30 + 30 * (b - a)) (30 + 30 * (b - a)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 2130) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (fun addr => InRange addr elay.xBase elay.remBase) ∧
      (∀ t < b - a, getS sf (elay.bestXAddr t) 2 = if t = 0 then 1 else 0) ∧
      (∀ t < b - a, rdW sf (elay.nzAddr t) = BitVec.ofNat 64 0) := by
  have hq_lt60 : 2 * (b - a) < 2 ^ 60 := by
    have : FP_MAX_Q < 2 ^ 20 := by decide
    omega
  have hlt_h := elay.ehdr_ok.lt_pow64
  have hlt_s := elay.hdr_ok.lt_pow64
  have hord : elay.sb + 256 ≤ elay.eb ∧ elay.eb + 128 = elay.xBase ∧ elay.xBase + 16 * FP_MAX_Q = elay.bestXBase ∧
      elay.bestXBase + 16 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 16 * FP_MAX_Q = elay.nzBase ∧
      elay.nzBase + 8 * FP_MAX_Q = elay.remBase := by
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega
  have hlt_eb : ∀ off < 128, elay.eb + off < 2 ^ 64 := fun off hoff => by omega
  have hlt_s240 : elay.sb + 240 < 2 ^ 64 := by omega
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he6 := elay.ehdr_ok.toRead.word (show 6 < 16 by decide)
  have he8 := elay.ehdr_ok.toRead.word (show 8 < 16 by decide)
  have he9 := elay.ehdr_ok.toRead.word (show 9 < 16 by decide)
  have he11 := elay.ehdr_ok.toRead.word (show 11 < 16 by decide)
  have hbx0w := elay.bestXArr_ok.word (show 0 < 2 * FP_MAX_Q by decide)
  have hx_ok : BufOk regions elay.xBase (2 * (b - a)) true := elay.xArr_ok.sub (off := 0) (n := 2 * (b - a)) (by omega)
  have hbx_ok : BufOk regions elay.bestXBase (2 * (b - a)) true := elay.bestXArr_ok.sub (off := 0) (n := 2 * (b - a)) (by omega)
  have hnz_ok : BufOk regions elay.nzBase (b - a) true := elay.nzArr_ok.sub (off := 0) (n := b - a) (by omega)
  -- 2115..2117: bi_zero(xBase, 2*q)
  obtain ⟨s1, r1, hpc1, hm1, hx10_1, hr1⟩ := step_ld_ex (idx := 2115) (addr := elay.eb + 64) (by decide) hpc dec_2115
    (by rw [hx5, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]) he8.1 he8.2.1 he8.2.2 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx11_2, hr2⟩ := step_slli1_nat_ex (idx := 2116) (by decide) hpc1 dec_2116
    ((hr1 .x6 (by decide)).trans hx6) (by omega) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx1_3, hr3⟩ := step_jal_ex (idx := 2117) (target := lbl_bi_zero) (rd := .x1) (by decide) hpc2 dec_2117
    (pc_jal_bwd (idx := 2117) (off := 2089048) (target := 91) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hregs3 : FPRegs elay.toFPLayout s3 := FPRegs.of_sregs (fun r hmem => by
    have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr3 r hne.1).trans ((hr2 r hne.2.2).trans (hr1 r hne.2.1))) hregs
  obtain ⟨s4, r4, hpc4, hreg4, hmem4, _⟩ := run_bi_zero hx_ok hq_lt60 (by omega) hpc3 hx1_3
    (by rw [hr3 .x10 (by decide), hr2 .x10 (by decide), hx10_1, hptrs.hpx]) ((hr3 .x11 (by decide)).trans hx11_2)
  have hregs4 := fpRegs_of_leaf_init hreg4 hregs3
  have hmem4_s : MemExcept s s4 (fun addr => InRange addr elay.xBase (elay.xBase + 8 * (2 * (b - a)))) :=
    (MemExcept.of_mem_eq (hm3.trans (hm2.trans hm1)) _).trans (MemExcept.of_memOnlyIn_range hmem4)
  -- 2118..2122: bi_zero(bestXBase, 2*q)
  obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_ld_ex (idx := 2118) (addr := elay.sb + 240) (by decide) hpc4 dec_2118
    (by rw [hregs4.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_5v : s5.getReg .x5 = BitVec.ofNat 64 elay.eb := by
    rw [hx5_5, hmem4_s _ (by omega) (by unfold InRange; omega), hptrs.heb]
  obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ := step_ld_ex (idx := 2119) (addr := elay.eb + 72) (by decide) hpc5 dec_2119
    (by rw [hx5_5v, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)]) he9.1 he9.2.1 he9.2.2 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ := step_ld_ex (idx := 2120) (addr := elay.eb + 48) (by decide) hpc6 dec_2120
    (by rw [(hr6 .x5 (by decide)).trans hx5_5v, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) he6.1 he6.2.1 he6.2.2 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx11_8, hr8⟩ := step_slli1_nat_ex (idx := 2121) (by decide) hpc7 dec_2121
    (by rw [hx6_7, rdW_of_mem_eq (hm6.trans hm5), hmem4_s _ (by omega) (by unfold InRange; omega), hptrs.hq]) (by omega) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx1_9, hr9⟩ := step_jal_ex (idx := 2122) (target := lbl_bi_zero) (rd := .x1) (by decide) hpc8 dec_2122
    (pc_jal_bwd (idx := 2122) (off := 2089028) (target := 91) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hregs9 : FPRegs elay.toFPLayout s9 := FPRegs.of_sregs (fun r hmem => by
    have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 := by
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr9 r hne.1).trans ((hr8 r hne.2.2.2.2).trans ((hr7 r hne.2.2.1).trans ((hr6 r hne.2.2.2.1).trans (hr5 r hne.2.1))))) hregs4
  obtain ⟨s10, r10, hpc10, hreg10, hmem10, hbx_z⟩ := run_bi_zero hbx_ok hq_lt60 (by omega) hpc9 hx1_9
    (by rw [hr9 .x10 (by decide), hr8 .x10 (by decide), hr7 .x10 (by decide), hx10_6, rdW_of_mem_eq hm5,
            hmem4_s _ (by omega) (by unfold InRange; omega), hptrs.hpbx]) ((hr9 .x11 (by decide)).trans hx11_8)
  have hregs10 := fpRegs_of_leaf_init hreg10 hregs9
  have hmem10_4 : MemExcept s4 s10 (fun addr => InRange addr elay.bestXBase (elay.bestXBase + 8 * (2 * (b - a)))) :=
    (MemExcept.of_mem_eq (hm9.trans (hm8.trans (hm7.trans (hm6.trans hm5)))) _).trans (MemExcept.of_memOnlyIn_range hmem10)
  have hmem10_s : MemExcept s s10 (fun addr => InRange addr elay.xBase elay.hiBase) :=
    (hmem4_s.mono fun _ h => by unfold InRange at h ⊢; omega).trans (hmem10_4.mono fun _ h => by unfold InRange at h ⊢; omega)
  -- 2123..2129: bestX[0] := 1; bi_zero(nzBase, q)
  obtain ⟨s11, r11, hpc11, hm11, hx5_11, hr11⟩ := step_ld_ex (idx := 2123) (addr := elay.sb + 240) (by decide) hpc10 dec_2123
    (by rw [hregs10.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_11v : s11.getReg .x5 = BitVec.ofNat 64 elay.eb := by
    rw [hx5_11, hmem10_s _ (by omega) (by unfold InRange; omega), hptrs.heb]
  obtain ⟨s12, r12, hpc12, hm12, hx7_12, hr12⟩ := step_ld_ex (idx := 2124) (addr := elay.eb + 72) (by decide) hpc11 dec_2124
    (by rw [hx5_11v, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)]) he9.1 he9.2.1 he9.2.2 (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx28_13, hr13⟩ := step_li_nat_ex (idx := 2125) (rd := .x28) (rd_nat := 1) (by decide) hpc12 dec_2125 (by decide) (by decide) (by decide)
  obtain ⟨s14, r14, hpc14, hwr14, hfr14, hr14⟩ := step_sd_ex (idx := 2126) (addr := elay.bestXBase) (by decide) hpc13 dec_2126
    (by rw [hr13 .x7 (by decide), hx7_12, rdW_of_mem_eq hm11, hmem10_s _ (by omega) (by unfold InRange; omega), hptrs.hpbx, sext12_zero, BitVec.add_zero])
    hbx0w.1 hbx0w.2.1 hbx0w.2.2
  have hx5_14 : s14.getReg .x5 = BitVec.ofNat 64 elay.eb :=
    (hr14 .x5).trans ((hr13 .x5 (by decide)).trans ((hr12 .x5 (by decide)).trans hx5_11v))
  have hmem14_10 : MemExcept s10 s14 (fun addr => addr = elay.bestXBase) := fun addr ha hne => by
    rw [hfr14 addr ha hne, rdW_of_mem_eq (hm13.trans (hm12.trans hm11))]
  obtain ⟨s15, r15, hpc15, hm15, hx10_15, hr15⟩ := step_ld_ex (idx := 2127) (addr := elay.eb + 88) (by decide) hpc14 dec_2127
    (by rw [hx5_14, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)]) he11.1 he11.2.1 he11.2.2 (by decide)
  obtain ⟨s16, r16, hpc16, hm16, hx11_16, hr16⟩ := step_ld_ex (idx := 2128) (addr := elay.eb + 48) (by decide) hpc15 dec_2128
    (by rw [(hr15 .x5 (by decide)).trans hx5_14, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) he6.1 he6.2.1 he6.2.2 (by decide)
  obtain ⟨s17, r17, hpc17, hm17, hx1_17, hr17⟩ := step_jal_ex (idx := 2129) (target := lbl_bi_zero) (rd := .x1) (by decide) hpc16 dec_2129
    (pc_jal_bwd (idx := 2129) (off := 2089000) (target := 91) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hregs17 : FPRegs elay.toFPLayout s17 := FPRegs.of_sregs (fun r hmem => by
    have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x28 := by
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr17 r hne.1).trans ((hr16 r hne.2.2.2.2.1).trans ((hr15 r hne.2.2.2.1).trans ((hr14 r).trans
      ((hr13 r hne.2.2.2.2.2).trans ((hr12 r hne.2.2.1).trans (hr11 r hne.2.1))))))) hregs10
  obtain ⟨s18, r18, hpc18, hreg18, hmem18, hnz_z⟩ := run_bi_zero hnz_ok (by omega) (by omega) hpc17 hx1_17
    (by rw [hr17 .x10 (by decide), hr16 .x10 (by decide), hx10_15, hmem14_10 _ (by omega) (by omega),
            hmem10_s _ (by omega) (by unfold InRange; omega), hptrs.hpnz])
    (by rw [hr17 .x11 (by decide), hx11_16, rdW_of_mem_eq hm15, hmem14_10 _ (by omega) (by omega),
            hmem10_s _ (by omega) (by unfold InRange; omega), hptrs.hq])
  have hmem18_14 : MemExcept s14 s18 (fun addr => InRange addr elay.nzBase (elay.nzBase + 8 * (b - a))) :=
    (MemExcept.of_mem_eq (hm17.trans (hm16.trans hm15)) _).trans (MemExcept.of_memOnlyIn_range hmem18)
  have hmem18_s : MemExcept s s18 (fun addr => InRange addr elay.xBase elay.remBase) :=
    ((hmem10_s.mono fun _ h => by unfold InRange at h ⊢; omega).trans
      (hmem14_10.mono fun a ha => by subst ha; unfold InRange; omega)).trans
      (hmem18_14.mono fun _ h => by unfold InRange at h ⊢; omega)
  have hbx_rd : ∀ w < 2 * (b - a), rdW s10 (elay.bestXBase + 8 * w) = 0#64 := fun w hw => by
    have h0 : getU s10 elay.bestXBase (2 * (b - a)) = getU s10 elay.bestXBase (2 * (b - a)) := rfl
    have h1 := getU_eq_zero_iff (s := s10) (ptr := elay.bestXBase) (L := 2 * (b - a))
    have h2 : ∀ j < 2 * (b - a), (rdW s10 (elay.bestXBase + 8 * j)).toNat = 0 := by
      have hzero : ∀ L p, getU s10 p L = 0 → ∀ j < L, (rdW s10 (p + 8 * j)).toNat = 0 := by
        intro L; induction L with
        | zero => intro p _ j hj; omega
        | succ m ihm =>
          intro p hU j hj
          have hsp := getU_split s10 p 1 m
          rw [show 1 + m = m + 1 by omega] at hsp
          have hu1 : getU s10 p 1 = (rdW s10 p).toNat := by simp [getU]
          rw [hu1, hU] at hsp
          have h0_0 : (rdW s10 p).toNat = 0 := Nat.eq_zero_of_add_eq_zero_right hsp.symm
          have hm_0 : getU s10 (p + 8) m = 0 :=
            (Nat.mul_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_left hsp.symm)).resolve_left (by decide)
          cases j with
          | zero => simpa using h0_0
          | succ j' => simpa [show p + 8 + 8 * j' = p + 8 * (j' + 1) by ring] using ihm (p + 8) hm_0 j' (by omega)
      exact hzero (2 * (b - a)) elay.bestXBase hbx_z
    exact BitVec.eq_of_toNat_eq (by simpa using h2 w hw)
  have hnz_rd : ∀ t < b - a, rdW s18 (elay.nzAddr t) = BitVec.ofNat 64 0 := fun t ht => by
    have hzero : ∀ L p, getU s18 p L = 0 → ∀ j < L, (rdW s18 (p + 8 * j)).toNat = 0 := by
      intro L; induction L with
      | zero => intro p _ j hj; omega
      | succ m ihm =>
        intro p hU j hj
        have hsp := getU_split s18 p 1 m
        rw [show 1 + m = m + 1 by omega] at hsp
        have hu1 : getU s18 p 1 = (rdW s18 p).toNat := by simp [getU]
        rw [hu1, hU] at hsp
        have h0_0 : (rdW s18 p).toNat = 0 := Nat.eq_zero_of_add_eq_zero_right hsp.symm
        have hm_0 : getU s18 (p + 8) m = 0 :=
          (Nat.mul_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_left hsp.symm)).resolve_left (by decide)
        cases j with
        | zero => simpa using h0_0
        | succ j' => simpa [show p + 8 + 8 * j' = p + 8 * (j' + 1) by ring] using ihm (p + 8) hm_0 j' (by omega)
    exact BitVec.eq_of_toNat_eq (by simpa [EnumLayout.nzAddr] using hzero (b - a) elay.nzBase hnz_z t ht)
  have hbx_final : ∀ t < b - a, getS s18 (elay.bestXAddr t) 2 = if t = 0 then 1 else 0 := fun t ht => by
    have hlt_b := (elay.bestXAddr_ok (r := t) (by omega)).lt_pow64
    have h1 : rdW s18 (elay.bestXAddr t) = rdW s14 (elay.bestXAddr t) :=
      hmem18_14 _ (by omega) (by unfold InRange EnumLayout.bestXAddr; omega)
    have h2 : rdW s18 (elay.bestXAddr t + 8) = rdW s14 (elay.bestXAddr t + 8) :=
      hmem18_14 _ (by omega) (by unfold InRange EnumLayout.bestXAddr; omega)
    rw [getS2_eq_hi_lo, h1, h2]
    by_cases ht0 : t = 0
    · subst ht0
      have hw0 : rdW s14 (elay.bestXAddr 0) = BitVec.ofNat 64 1 := by
        simp only [EnumLayout.bestXAddr, mul_zero, add_zero]; rw [hwr14, hx28_13]
      have hw1 : rdW s14 (elay.bestXAddr 0 + 8) = 0#64 := by
        rw [hmem14_10 _ (by omega) (by simp [EnumLayout.bestXAddr])]
        simpa [EnumLayout.bestXAddr] using hbx_rd 1 (by omega)
      rw [hw0, hw1]; decide
    · have hw0 : rdW s14 (elay.bestXAddr t) = 0#64 := by
        rw [hmem14_10 _ (by omega) (by simp [EnumLayout.bestXAddr]; omega)]
        simpa [EnumLayout.bestXAddr, show 16 * t = 8 * (2 * t) by ring] using hbx_rd (2 * t) (by omega)
      have hw1 : rdW s14 (elay.bestXAddr t + 8) = 0#64 := by
        rw [hmem14_10 _ (by omega) (by simp [EnumLayout.bestXAddr]; omega)]
        simpa [EnumLayout.bestXAddr, show elay.bestXBase + 16 * t + 8 = elay.bestXBase + 8 * (2 * t + 1) by ring] using hbx_rd (2 * t + 1) (by omega)
      rw [hw0, hw1, ite_eq_right_iff.mpr (fun h => absurd h ht0)]; decide
  have hr_a := (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo r4
  have hr_b := (((((GuardedRunsLe.of_exact r5).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo
    (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo r10
  have hr_c := (((((((GuardedRunsLe.of_exact r11).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo
    (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo
    (GuardedRunsLe.of_exact r17)).thenDo r18
  exact ⟨s18, ((hr_a.thenDo hr_b).thenDo hr_c).mono (by omega) (by omega), hpc18, fpRegs_of_leaf_init hreg18 hregs17,
    hmem18_s, hbx_final, hnz_rd⟩

/-- Opaque-to-`omega` alias for `2 ^ (64 * FP_L_W - 1)` so `omega` never expands a 6015-bit literal. -/
private def fpBoundWInit : Int := 2 ^ (64 * FP_L_W - 1)

private theorem fpBoundWInit_pos : (0 : Int) < fpBoundWInit := by
  unfold fpBoundWInit; positivity

private theorem fpBoundWInit_eq : fpBoundWInit = 2 ^ (64 * FP_L_W - 1) := rfl

private theorem div1000_unique {a g : Int} (hlo : 1000 * g ≤ a) (hhi : a < 1000 * (g + 1)) :
    g = a / 1000 := by
  have hm := Int.mul_ediv_add_emod a 1000
  have hnn : (0 : Int) ≤ a % 1000 := Int.emod_nonneg a (by decide)
  have hlt : a % 1000 < 1000 := Int.emod_lt_of_pos a (by decide)
  have h1 : g - a / 1000 ≤ 0 := by
    by_contra h; push Not at h
    have : (1 : Int) ≤ g - a / 1000 := h
    linarith only [this, hlo, hm, hlt]
  have h2 : a / 1000 - g ≤ 0 := by
    by_contra h; push Not at h
    have : (1 : Int) ≤ a / 1000 - g := h
    linarith only [this, hhi, hm, hnn]
  linarith only [h1, h2]

private theorem div1000_bounds {Da : Int} (hpos : 0 < Da) (hmul : 1001 * Da < fpBoundWInit) :
    0 ≤ (1001 * Da) / 1000 ∧ (1001 * Da) / 1000 + 1 < fpBoundWInit := by
  have hnn : (0 : Int) ≤ (1001 * Da) / 1000 := Int.ediv_nonneg (by linarith only [hpos]) (by norm_num)
  have hm := Int.mul_ediv_add_emod (1001 * Da) 1000
  have hrm : (0 : Int) ≤ (1001 * Da) % 1000 := Int.emod_nonneg (1001 * Da) (by decide)
  refine ⟨hnn, ?_⟩
  linarith only [hpos, hmul, hm, hrm, hnn]

private theorem neg_pow_add_one_lt {Da B : Int} (hDa : 0 < Da) (hB : 0 < B) :
    -B + 1 < 1001 * Da := by linarith

/-- Part 3 (`2130..2181 → 2182`): computes `rem0 = bestRem = rem[q] = fpRem0 (D a)` and sets `cur_r = q - 1`. -/
private theorem run_en128_init_rem0 {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b : Nat} {Da : Int} {s : State}
    (hq_pos : 0 < b - a) (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q)
    (hDa_pos : 0 < Da) (hDa_mul : 1001 * Da < fpBoundWInit)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2130))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (htone : getS s (elay.slot 20) FP_L_W = 1)
    (hDa_mem : getS s (elay.dAddr a) FP_L_W = Da) :
    ∃ sf : State, GuardedRunsLe regions s sf
        (110 + (3 + 6 * (2 * FP_L_W)) + (4 + 15 * FP_L_W) + (5 + 6 * FP_L_W) +
          (175 + 170 * FP_L_W + 128 * FP_L_W * (76 + 40 * FP_L_W)) + (4 + 15 * FP_L_W) + 2 * (3 + 8 * FP_L_W))
        (110 + (3 + 6 * (2 * FP_L_W)) + (4 + 15 * FP_L_W) + (5 + 6 * FP_L_W) +
          (175 + 170 * FP_L_W + 128 * FP_L_W * (76 + 40 * FP_L_W)) + (4 + 15 * FP_L_W) + 2 * (3 + 8 * FP_L_W)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_fresh) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (fun addr => EnumScratchMod elay addr ∨ addr = elay.eb + 24 ∨
        InRange addr (elay.remAddr (b - a)) (elay.remAddr (b - a) + 8 * FP_L_W) ∨
        InRange addr elay.bestRemAddr elay.sjBase) ∧
      getS sf elay.rem0Addr FP_L_W = fpRem0 Da ∧
      getS sf elay.bestRemAddr FP_L_W = fpRem0 Da ∧
      getS sf (elay.remAddr (b - a)) FP_L_W = fpRem0 Da ∧
      rdW sf (elay.eb + 24) = BitVec.ofNat 64 (b - a - 1) := by
  have hlt_h := elay.ehdr_ok.lt_pow64
  have hlt_s := elay.hdr_ok.lt_pow64
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hge_d : elay.slot 20 + 8 * FP_L_W ≤ elay.dAddr a := by
    simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hlt_eb : ∀ off < 128, elay.eb + off < 2 ^ 64 := fun off hoff => by omega
  have hlt_s240 : elay.sb + 240 < 2 ^ 64 := by omega
  have hord_e : elay.sb + 256 ≤ elay.eb ∧ elay.eb + 128 ≤ elay.remBase ∧
      elay.remBase + (b - a) * (8 * FP_L_W) + 8 * FP_L_W ≤ elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr ∧ elay.rem0Addr + 8 * FP_L_W = elay.sjBase := by
    refine ⟨?_, ?_, ?_, rfl, rfl⟩
    · simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
        FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega
    · simp only [EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega
    · simp only [EnumLayout.bestRemAddr]
      have := Nat.mul_le_mul_right (8 * FP_L_W) hq_le
      rw [Nat.add_mul, Nat.one_mul]; omega
  have hs240_lt_rem : elay.sb + 240 < elay.remBase := by omega
  have heb_lt_rem : ∀ off < 128, elay.eb + off < elay.remBase := fun off hoff => by omega
  have hnot_r0 : ∀ addr, addr < elay.remBase → ¬ InRange addr elay.rem0Addr (elay.rem0Addr + 8 * FP_L_W) := fun addr h h2 => by
    unfold InRange at h2; omega
  have hnot_br : ∀ addr, addr < elay.remBase → ¬ InRange addr elay.bestRemAddr (elay.bestRemAddr + 8 * FP_L_W) := fun addr h h2 => by
    unfold InRange at h2; omega
  have hnot_rq : ∀ addr, addr < elay.remBase → ¬ InRange addr (elay.remAddr (b - a)) (elay.remAddr (b - a) + 8 * FP_L_W) := fun addr h h2 => by
    unfold InRange EnumLayout.remAddr at h2; omega
  have hdisj_eb_scr : ∀ off < 128, ¬ EnumScratchMod elay (elay.eb + off) := fun off hoff h => by
    unfold EnumScratchMod InRange at h; simp only [FPLayout.slot, FPLayout.tb] at h hge_eb; rcases h with h|h|h|h <;> omega
  have hdisj_s240_scr : ¬ EnumScratchMod elay (elay.sb + 240) := fun h => by
    unfold EnumScratchMod InRange at h; simp only [FPLayout.slot, FPLayout.tb] at h; rcases h with h|h|h|h <;> omega
  have hda_ok := elay.dAddr_ok (j := a) (by omega)
  have hs0_2 := elay.slot_ok (idx := 0) (w := 2) (by decide)
  have hs0_1 : BufOk regions (elay.slot 0) FP_L_W true := by simpa using elay.slot_ok (idx := 0) (w := 1) (by decide)
  have hs4_2 := elay.slot_ok (idx := 4) (w := 2) (by decide)
  have hs4_1 : BufOk regions (elay.slot 4) FP_L_W true := by simpa using elay.slot_ok (idx := 4) (w := 1) (by decide)
  have hs6_ok : BufOk regions (elay.tb + 6 * (8 * FP_L_W)) (FP_L_W + 1) true :=
    (elay.slot_ok (idx := 6) (w := 2) (by decide)).sub (off := 0) (n := FP_L_W + 1) (by decide)
  have hs11_ok : BufOk regions (elay.tb + 11 * (8 * FP_L_W)) (2 * FP_L_W) true :=
    elay.slot_ok (idx := 11) (w := 2) (by decide)
  have hs15_1 : BufOk regions (elay.slot 15) FP_L_W true := by simpa using elay.slot_ok (idx := 15) (w := 1) (by decide)
  have hs20_1 : BufOk regions (elay.slot 20) FP_L_W true := by simpa using elay.slot_ok (idx := 20) (w := 1) (by decide)
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he1 := elay.ehdr_ok.toRead.word (show 1 < 16 by decide)
  have he3w := elay.ehdr_ok.word (show 3 < 16 by decide)
  have he6 := elay.ehdr_ok.toRead.word (show 6 < 16 by decide)
  have he12 := elay.ehdr_ok.toRead.word (show 12 < 16 by decide)
  have he13 := elay.ehdr_ok.toRead.word (show 13 < 16 by decide)
  have he14 := elay.ehdr_ok.toRead.word (show 14 < 16 by decide)
  -- 2130..2132: bi_zero(slot 0, 2*L_W)
  obtain ⟨s1, r1, hpc1, hm1, hx10_1, hr1⟩ := step_addi_nat_ex (idx := 2130) (rd := .x10) (off := 0) (by decide) hpc dec_2130 hregs.hx22 (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx10_1
  obtain ⟨s2, r2, hpc2, hm2, hx11_2, hr2⟩ := step_slli1_nat_ex (idx := 2131) (by decide) hpc1 dec_2131 ((hr1 .x9 (by decide)).trans hregs.hx9) (by decide) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx1_3, hr3⟩ := step_jal_ex (idx := 2132) (target := lbl_bi_zero) (rd := .x1) (by decide) hpc2 dec_2132
    (pc_jal_bwd (idx := 2132) (off := 2088988) (target := 91) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hregs3 : FPRegs elay.toFPLayout s3 := FPRegs.of_sregs (fun r hmem => by
    have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr3 r hne.1).trans ((hr2 r hne.2.2).trans (hr1 r hne.2.1))) hregs
  obtain ⟨s4, r4, hpc4, hreg4, hmem4, hz0_4⟩ := run_bi_zero hs0_2 (by decide) (by decide) hpc3 hx1_3
    (by rw [hr3 .x10 (by decide), hr2 .x10 (by decide), hx10_1]; rfl) ((hr3 .x11 (by decide)).trans hx11_2)
  have hregs4 := fpRegs_of_leaf_init hreg4 hregs3
  have hmem4_s : MemExcept s s4 (EnumScratchMod elay) :=
    (MemExcept.of_mem_eq (hm3.trans (hm2.trans hm1)) _).trans ((MemExcept.of_memOnlyIn_range hmem4).mono fun addr h =>
      Or.inr (Or.inr (Or.inr (by unfold InRange at h ⊢; simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega))))
  -- 2133..2140: bi_mul_small(slot 0, dAddr a, 1001, L_W)
  obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_ld_ex (idx := 2133) (addr := elay.sb + 240) (by decide) hpc4 dec_2133
    (by rw [hregs4.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ := step_ld_ex (idx := 2134) (addr := elay.eb + 8) (by decide) hpc5 dec_2134
    (by rw [hx5_5, hmem4_s _ (by omega) hdisj_s240_scr, hptrs.heb, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) he1.1 he1.2.1 he1.2.2 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ := step_mul_nat_ex (idx := 2135) (by decide) hpc6 dec_2135
    (by rw [hx6_6, rdW_of_mem_eq hm5, hmem4_s _ (by omega) (hdisj_eb_scr 8 (by decide)), hptrs.ha])
    ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans hregs4.hx18)) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx11_8, hr8⟩ := step_add_nat_ex (idx := 2136) (by decide) hpc7 dec_2136
    ((hr7 .x23 (by decide)).trans ((hr6 .x23 (by decide)).trans ((hr5 .x23 (by decide)).trans hregs4.hx23))) hx6_7 (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx10_9, hr9⟩ := step_addi_nat_ex (idx := 2137) (rd := .x10) (off := 0) (by decide) hpc8 dec_2137
    ((hr8 .x22 (by decide)).trans ((hr7 .x22 (by decide)).trans ((hr6 .x22 (by decide)).trans ((hr5 .x22 (by decide)).trans hregs4.hx22)))) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx10_9
  obtain ⟨s10, r10, hpc10, hm10, hx12_10, hr10⟩ := step_li_nat_ex (idx := 2138) (rd := .x12) (rd_nat := 1001) (by decide) hpc9 dec_2138 (by decide) (by decide) (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx13_11, hr11⟩ := step_addi_nat_ex (idx := 2139) (rd := .x13) (off := 0) (by decide) hpc10 dec_2139
    ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans hregs4.hx9)))))) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx13_11
  obtain ⟨s12, r12, hpc12, hm12, hx1_12, hr12⟩ := step_jal_ex (idx := 2140) (target := lbl_bi_mul_small) (rd := .x1) (by decide) hpc11 dec_2140
    (pc_jal_bwd (idx := 2140) (off := 2091620) (target := 757) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm12_4 : s12.mem = s4.mem := hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans hm5))))))
  have hregs12 : FPRegs elay.toFPLayout s12 := FPRegs.of_sregs (fun r hmem => by
    have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr12 r hne.1).trans ((hr11 r hne.2.2.2.2.2.2).trans ((hr10 r hne.2.2.2.2.2.1).trans ((hr9 r hne.2.2.2.1).trans
      ((hr8 r hne.2.2.2.2.1).trans ((hr7 r hne.2.2.1).trans ((hr6 r hne.2.2.1).trans (hr5 r hne.2.1)))))))) hregs4
  obtain ⟨s13, r13, hpc13, hreg13, hmem13, hmul13⟩ := run_bi_mul_small hs0_1 hda_ok.toRead
    (Or.inr (Or.inl (by simp only [FPLayout.slot] at hge_d ⊢; omega))) (by decide) (by omega) hpc12 hx1_12
    (by rw [hr12 .x10 (by decide), hr11 .x10 (by decide), hr10 .x10 (by decide), hx10_9]; rfl)
    (by rw [hr12 .x11 (by decide), hr11 .x11 (by decide), hr10 .x11 (by decide), hr9 .x11 (by decide), hx11_8]; rfl)
    ((hr12 .x12 (by decide)).trans ((hr11 .x12 (by decide)).trans hx12_10)) ((hr12 .x13 (by decide)).trans hx13_11)
  have hDa_12 : getS s12 (elay.dAddr a) FP_L_W = Da := by
    rw [getS_of_mem_eq hm12_4, hmem4_s.getS_eq hda_ok.lt_pow64 (fun w hw h => by
      unfold EnumScratchMod InRange at h; simp only [FPLayout.slot, FPLayout.tb] at h hge_d; rcases h with h|h|h|h <;> omega), hDa_mem]
  have hs0_13_2W : getS s13 (elay.slot 0) (2 * FP_L_W) = 1001 * Da := by
    have hsp := getU_split s13 (elay.slot 0) FP_L_W FP_L_W
    rw [show FP_L_W + FP_L_W = 2 * FP_L_W by omega] at hsp
    have hhi0 : getU s13 (elay.slot 0 + 8 * FP_L_W) FP_L_W = 0 := by
      have hsp4 := getU_split s4 (elay.slot 0) FP_L_W FP_L_W
      rw [show FP_L_W + FP_L_W = 2 * FP_L_W by omega, hz0_4] at hsp4
      have hhi4 : getU s4 (elay.slot 0 + 8 * FP_L_W) FP_L_W = 0 := by
        have hmul0 : 2 ^ (64 * FP_L_W) * getU s4 (elay.slot 0 + 8 * FP_L_W) FP_L_W = 0 :=
          Nat.eq_zero_of_add_eq_zero_left hsp4.symm
        exact (Nat.mul_eq_zero.mp hmul0).resolve_left (by positivity)
      have heq : getU s13 (elay.slot 0 + 8 * FP_L_W) FP_L_W = getU s4 (elay.slot 0 + 8 * FP_L_W) FP_L_W :=
        getU_congr fun j hj => by
          rw [hmem13 _ (by have := hs0_2.lt_pow64; omega) (Or.inr (by omega)), rdW_of_mem_eq hm12_4]
      rw [heq, hhi4]
    have hlo_eq : getS s13 (elay.slot 0) FP_L_W = 1001 * Da := by
      have hm_int : ((BitVec.ofNat 64 1001).toNat : Int) = 1001 := by decide
      have hbw_pos := fpBoundWInit_pos
      have hcomm : Da * 1001 = 1001 * Da := by ring
      have h1 := getS_mul_small_eq (s := s12) (s' := s13) (dst := elay.slot 0) (pa := elay.dAddr a) (L := FP_L_W) (m := BitVec.ofNat 64 1001)
        (by decide) hmul13
        (by rw [hDa_12, hm_int, ← fpBoundWInit_eq]; linarith only [hcomm, hDa_pos, hbw_pos])
        (by rw [hDa_12, hm_int, ← fpBoundWInit_eq]; linarith only [hcomm, hDa_mul])
      rw [h1, hDa_12, hm_int]; ring
    have hlo_U : (getU s13 (elay.slot 0) FP_L_W : Int) = 1001 * Da := by
      unfold getS at hlo_eq; dsimp only at hlo_eq
      split_ifs at hlo_eq with h
      · exact hlo_eq
      · have hltI : (getU s13 (elay.slot 0) FP_L_W : Int) < (2 : Int) ^ (64 * FP_L_W) :=
          by exact_mod_cast getU_lt_pow64 s13 (elay.slot 0) FP_L_W
        push_cast at hlo_eq; linarith only [hlo_eq, hltI, hDa_pos]
    have hU2 : (getU s13 (elay.slot 0) (2 * FP_L_W) : Int) = 1001 * Da := by
      rw [hsp, hhi0, mul_zero, add_zero]; exact hlo_U
    unfold getS; dsimp only
    have hlt2 : getU s13 (elay.slot 0) (2 * FP_L_W) < 2 ^ (64 * (2 * FP_L_W) - 1) := by
      have hle : fpBoundWInit ≤ (2 : Int) ^ (64 * (2 * FP_L_W) - 1) := by
        rw [fpBoundWInit_eq]; exact pow_le_pow_right₀ (by norm_num) (by decide)
      have hltI : (getU s13 (elay.slot 0) (2 * FP_L_W) : Int) < (2 : Int) ^ (64 * (2 * FP_L_W) - 1) := by
        linarith only [hU2, hDa_mul, hle]
      exact_mod_cast hltI
    rw [ite_eq_left hlt2]; exact hU2
  have hregs13 := fpRegs_of_leaf_init hreg13 hregs12
  have hmem13_s : MemExcept s s13 (EnumScratchMod elay) :=
    (hmem4_s.trans (MemExcept.of_mem_eq hm12_4 _)).trans ((MemExcept.of_memOnlyIn_range hmem13).mono fun addr h =>
      Or.inr (Or.inr (Or.inr (by unfold InRange at h ⊢; simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega))))
  -- 2141..2154: bi_set_i64(slot 15, 1000, L_W); bi_fdiv_pos(slot 4, slot 0, slot 15)
  obtain ⟨s14, r14, hpc14, hm14, hx10_14, hr14⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2141) (slot := 15) (rd := .x10)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc13 hregs13.hx18 hregs13.hx22 dec_2141 dec_2142 dec_2143
  obtain ⟨s15, r15, hpc15, hm15, hx11_15, hr15⟩ := step_li_nat_ex (idx := 2144) (rd := .x11) (rd_nat := 1000) (by decide) hpc14 dec_2144 (by decide) (by decide) (by decide)
  obtain ⟨s16, r16, hpc16, hm16, hx12_16, hr16⟩ := step_addi_nat_ex (idx := 2145) (rd := .x12) (off := 0) (by decide) hpc15 dec_2145
    ((hr15 .x9 (by decide)).trans ((hr14 .x9 (by decide)).trans hregs13.hx9)) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx12_16
  obtain ⟨s17, r17, hpc17, hm17, hx1_17, hr17⟩ := step_jal_ex (idx := 2146) (target := lbl_bi_set_i64) (rd := .x1) (by decide) hpc16 dec_2146
    (pc_jal_bwd (idx := 2146) (off := 2089004) (target := 109) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hregs17 : FPRegs elay.toFPLayout s17 := FPRegs.of_sregs (fun r hmem => by
    have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr17 r hne.1).trans ((hr16 r hne.2.2.2).trans ((hr15 r hne.2.2.1).trans (hr14 r hne.2.1)))) hregs13
  obtain ⟨s18, r18, hpc18, hreg18, hmem18, hs15_18⟩ := run_bi_set_i64 hs15_1 (by decide) (by decide) (by omega) hpc17 hx1_17
    ((hr17 .x10 (by decide)).trans ((hr16 .x10 (by decide)).trans ((hr15 .x10 (by decide)).trans hx10_14)))
    ((hr17 .x11 (by decide)).trans ((hr16 .x11 (by decide)).trans hx11_15)) ((hr17 .x12 (by decide)).trans hx12_16)
  have hregs18 := fpRegs_of_leaf_init hreg18 hregs17
  have hmem18_13 : MemExcept s13 s18 (fun addr => InRange addr (elay.slot 15) (elay.slot 15 + 8 * FP_L_W)) :=
    (MemExcept.of_mem_eq (hm17.trans (hm16.trans (hm15.trans hm14))) _).trans (MemExcept.of_memOnlyIn_range hmem18)
  obtain ⟨s19, r19, hpc19, hm19, hx10_19, hr19⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2147) (slot := 4) (rd := .x10)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc18 hregs18.hx18 hregs18.hx22 dec_2147 dec_2148 dec_2149
  obtain ⟨s20, r20, hpc20, hm20, hx11_20, hr20⟩ := step_addi_nat_ex (idx := 2150) (rd := .x11) (off := 0) (by decide) hpc19 dec_2150
    ((hr19 .x22 (by decide)).trans hregs18.hx22) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx11_20
  obtain ⟨s21, r21, hpc21, hm21, hx12_21, hr21⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2151) (slot := 15) (rd := .x12)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc20
    ((hr20 .x18 (by decide)).trans ((hr19 .x18 (by decide)).trans hregs18.hx18))
    ((hr20 .x22 (by decide)).trans ((hr19 .x22 (by decide)).trans hregs18.hx22)) dec_2151 dec_2152 dec_2153
  obtain ⟨s22, r22, hpc22, hm22, hx1_22, hr22⟩ := step_jal_ex (idx := 2154) (target := lbl_bi_fdiv_pos) (rd := .x1) (by decide) hpc21 dec_2154
    (pc_jal_bwd (idx := 2154) (off := 2090580) (target := 511) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm22_18 : s22.mem = s18.mem := hm22.trans (hm21.trans (hm20.trans hm19))
  have hregs22 : FPRegs elay.toFPLayout s22 := FPRegs.of_sregs (fun r hmem => by
    have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr22 r hne.1).trans ((hr21 r hne.2.2.2).trans ((hr20 r hne.2.2.1).trans (hr19 r hne.2.1)))) hregs18
  have hs0_22 : getS s22 (elay.slot 0) (2 * FP_L_W) = 1001 * Da := by
    rw [getS_of_mem_eq hm22_18, hmem18_13.getS_eq hs0_2.lt_pow64 (fun w hw h => by
      unfold InRange at h; simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at h hw; omega), hs0_13_2W]
  have hs15_22 : getS s22 (elay.slot 15) FP_L_W = 1000 := by
    rw [getS_of_mem_eq hm22_18, hs15_18]; decide
  obtain ⟨s23, r23, hpc23, hreg23, hmem23, hlo23, hhi23⟩ := run_bi_fdiv_pos hs4_2 hs0_2.toRead hs15_1.toRead hs6_ok hs11_ok elay.hdr_ok
    (by decide) (by decide) (by decide)
    (Or.inl (by simp [FPLayout.slot, FP_L_W])) (Or.inr (by simp [FPLayout.slot, FP_L_W])) (Or.inl (by simp [FPLayout.slot, FP_L_W]))
    (Or.inr (by simp [FPLayout.slot, FP_L_W])) (Or.inl (by simp [FPLayout.slot, FP_L_W]))
    (Or.inr (by simp [FPLayout.slot, FP_L_W])) (Or.inr (by simp [FP_L_W])) (Or.inr (by simp [FPLayout.slot, FP_L_W])) (Or.inl (by simp [FPLayout.slot, FP_L_W]))
    (Or.inr (by simp [FPLayout.slot, FPLayout.tb])) (Or.inr (by simp [FPLayout.tb])) (Or.inr (by simp [FPLayout.slot, FPLayout.tb]))
    (Or.inr (by simp [FPLayout.slot, FPLayout.tb])) (Or.inr (by simp [FPLayout.tb]))
    (by rw [hs15_22]; decide) (by rw [hs0_22]; exact neg_pow_add_one_lt hDa_pos (by positivity))
    hpc22 hx1_22 ((hr22 .x10 (by decide)).trans ((hr21 .x10 (by decide)).trans ((hr20 .x10 (by decide)).trans hx10_19)))
    (by rw [hr22 .x11 (by decide), hr21 .x11 (by decide), hx11_20]; rfl)
    ((hr22 .x12 (by decide)).trans hx12_21) hregs22.hx9 hregs22.hx18 hregs22.hx21 hregs22.hx22
  have hq_23_2W : getS s23 (elay.slot 4) (2 * FP_L_W) = (1001 * Da) / 1000 := by
    rw [hs0_22, hs15_22] at hlo23 hhi23
    exact div1000_unique hlo23 hhi23
  have hdiv_b := div1000_bounds hDa_pos hDa_mul
  have hbw_pos := fpBoundWInit_pos
  have hq_23_W : getS s23 (elay.slot 4) FP_L_W = (1001 * Da) / 1000 := by
    have := getS_trunc_eq (s := s23) (s' := s23) (dst := elay.slot 4) (src := elay.slot 4)
      (Ls := 2 * FP_L_W) (Ld := FP_L_W) (by decide) (by decide) (fun _ _ => rfl)
      (by rw [hq_23_2W, ← fpBoundWInit_eq]; linarith only [hdiv_b.1, hbw_pos])
      (by rw [hq_23_2W, ← fpBoundWInit_eq]; linarith only [hdiv_b.2])
    rwa [hq_23_2W] at this
  have hregs23 := fpRegs_of_cs_init (fun r hr _ => hreg23 r hr) hregs22
  have hmem23_s : MemExcept s s23 (EnumScratchMod elay) :=
    ((hmem13_s.trans (hmem18_13.mono fun addr h => Or.inr (Or.inr (Or.inr (by unfold InRange at h ⊢; simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega))))).trans
      (MemExcept.of_mem_eq hm22_18 _)).trans (hmem23.mono fun _ h => cdivMod_to_enumScratch128 elay h)
  -- 2155..2164: bi_add(rem0Addr, slot 4, T_ONE, L_W)
  obtain ⟨s24, r24, hpc24, hm24, hx5_24, hr24⟩ := step_ld_ex (idx := 2155) (addr := elay.sb + 240) (by decide) hpc23 dec_2155
    (by rw [hregs23.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  obtain ⟨s25, r25, hpc25, hm25, hx10_25, hr25⟩ := step_ld_ex (idx := 2156) (addr := elay.eb + 112) (by decide) hpc24 dec_2156
    (by rw [hx5_24, hmem23_s _ hlt_s240 hdisj_s240_scr, hptrs.heb, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)]) he14.1 he14.2.1 he14.2.2 (by decide)
  obtain ⟨s26, r26, hpc26, hm26, hx11_26, hr26⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2157) (slot := 4) (rd := .x11)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc25
    ((hr25 .x18 (by decide)).trans ((hr24 .x18 (by decide)).trans hregs23.hx18))
    ((hr25 .x22 (by decide)).trans ((hr24 .x22 (by decide)).trans hregs23.hx22)) dec_2157 dec_2158 dec_2159
  obtain ⟨s27, r27, hpc27, hm27, hx12_27, hr27⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2160) (slot := 20) (rd := .x12)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc26
    ((hr26 .x18 (by decide)).trans ((hr25 .x18 (by decide)).trans ((hr24 .x18 (by decide)).trans hregs23.hx18)))
    ((hr26 .x22 (by decide)).trans ((hr25 .x22 (by decide)).trans ((hr24 .x22 (by decide)).trans hregs23.hx22))) dec_2160 dec_2161 dec_2162
  obtain ⟨s28, r28, hpc28, hm28, hx13_28, hr28⟩ := step_addi_nat_ex (idx := 2163) (rd := .x13) (off := 0) (by decide) hpc27 dec_2163
    ((hr27 .x9 (by decide)).trans ((hr26 .x9 (by decide)).trans ((hr25 .x9 (by decide)).trans ((hr24 .x9 (by decide)).trans hregs23.hx9)))) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx13_28
  obtain ⟨s29, r29, hpc29, hm29, hx1_29, hr29⟩ := step_jal_ex (idx := 2164) (target := lbl_bi_add) (rd := .x1) (by decide) hpc28 dec_2164
    (pc_jal_bwd (idx := 2164) (off := 2089028) (target := 133) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm29_23 : s29.mem = s23.mem := hm29.trans (hm28.trans (hm27.trans (hm26.trans (hm25.trans hm24))))
  have hregs29 : FPRegs elay.toFPLayout s29 := FPRegs.of_sregs (fun r hmem => by
    have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr29 r hne.1).trans ((hr28 r hne.2.2.2.2.2).trans ((hr27 r hne.2.2.2.2.1).trans
      ((hr26 r hne.2.2.2.1).trans ((hr25 r hne.2.2.1).trans (hr24 r hne.2.1)))))) hregs23
  have hr0_ge : elay.eb ≤ elay.rem0Addr := by
    simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega
  obtain ⟨s30, r30, hpc30, hreg30, hmem30, hadd30⟩ := run_bi_add elay.rem0_ok hs4_1.toRead hs20_1.toRead
    (Or.inr (Or.inr (by simp only [FPLayout.slot] at hge_eb ⊢; omega))) (Or.inr (Or.inr (by omega)))
    (by decide) (by omega) hpc29 hx1_29
    (by rw [hr29 .x10 (by decide), hr28 .x10 (by decide), hr27 .x10 (by decide), hr26 .x10 (by decide), hx10_25, rdW_of_mem_eq hm24,
            hmem23_s _ (hlt_eb 112 (by decide)) (hdisj_eb_scr 112 (by decide)), hptrs.hpr0])
    ((hr29 .x11 (by decide)).trans ((hr28 .x11 (by decide)).trans ((hr27 .x11 (by decide)).trans hx11_26)))
    ((hr29 .x12 (by decide)).trans ((hr28 .x12 (by decide)).trans hx12_27)) ((hr29 .x13 (by decide)).trans hx13_28)
  have htone_29 : getS s29 (elay.slot 20) FP_L_W = 1 := by
    rw [getS_of_mem_eq hm29_23, hmem23_s.getS_eq hs20_1.lt_pow64 (fun w hw h => by
      unfold EnumScratchMod InRange at h; simp only [FPLayout.slot, FPLayout.tb] at h; rcases h with h|h|h|h <;> omega), htone]
  have hrem0_30 : getS s30 elay.rem0Addr FP_L_W = fpRem0 Da := by
    have hq29 : getS s29 (elay.slot 4) FP_L_W = (1001 * Da) / 1000 := by rw [getS_of_mem_eq hm29_23, hq_23_W]
    rw [getS_add_of_bi_add (by decide) hadd30
        (by rw [hq29, htone_29, ← fpBoundWInit_eq]; linarith only [hdiv_b.1, hbw_pos])
        (by rw [hq29, htone_29, ← fpBoundWInit_eq]; linarith only [hdiv_b.2]), hq29, htone_29]; rfl
  have hregs30 := fpRegs_of_leaf_init hreg30 hregs29
  have hmem30_23 : MemExcept s23 s30 (fun addr => InRange addr elay.rem0Addr (elay.rem0Addr + 8 * FP_L_W)) :=
    (MemExcept.of_mem_eq hm29_23 _).trans (MemExcept.of_memOnlyIn_range hmem30)
  -- 2165..2169: bi_copy(bestRemAddr, rem0Addr, L_W)
  obtain ⟨s31, r31, hpc31, hm31, hx5_31, hr31⟩ := step_ld_ex (idx := 2165) (addr := elay.sb + 240) (by decide) hpc30 dec_2165
    (by rw [hregs30.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_31v : s31.getReg .x5 = BitVec.ofNat 64 elay.eb := by
    rw [hx5_31, hmem30_23 _ hlt_s240 (hnot_r0 _ hs240_lt_rem), hmem23_s _ hlt_s240 hdisj_s240_scr, hptrs.heb]
  obtain ⟨s32, r32, hpc32, hm32, hx10_32, hr32⟩ := step_ld_ex (idx := 2166) (addr := elay.eb + 104) (by decide) hpc31 dec_2166
    (by rw [hx5_31v, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)]) he13.1 he13.2.1 he13.2.2 (by decide)
  obtain ⟨s33, r33, hpc33, hm33, hx11_33, hr33⟩ := step_ld_ex (idx := 2167) (addr := elay.eb + 112) (by decide) hpc32 dec_2167
    (by rw [(hr32 .x5 (by decide)).trans hx5_31v, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)]) he14.1 he14.2.1 he14.2.2 (by decide)
  obtain ⟨s34, r34, hpc34, hm34, hx12_34, hr34⟩ := step_addi_nat_ex (idx := 2168) (rd := .x12) (off := 0) (by decide) hpc33 dec_2168
    ((hr33 .x9 (by decide)).trans ((hr32 .x9 (by decide)).trans ((hr31 .x9 (by decide)).trans hregs30.hx9))) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx12_34
  obtain ⟨s35, r35, hpc35, hm35, hx1_35, hr35⟩ := step_jal_ex (idx := 2169) (target := lbl_bi_copy) (rd := .x1) (by decide) hpc34 dec_2169
    (pc_jal_bwd (idx := 2169) (off := 2088872) (target := 99) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hregs35 : FPRegs elay.toFPLayout s35 := FPRegs.of_sregs (fun r hmem => by
    have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr35 r hne.1).trans ((hr34 r hne.2.2.2.2).trans ((hr33 r hne.2.2.2.1).trans ((hr32 r hne.2.2.1).trans (hr31 r hne.2.1))))) hregs30
  have hm35_30 : s35.mem = s30.mem := hm35.trans (hm34.trans (hm33.trans (hm32.trans hm31)))
  obtain ⟨s36, r36, hpc36, hreg36, hmem36, _, hbr_36⟩ := run_bi_copy elay.bestRem_ok elay.rem0_ok.toRead
    (Or.inr (Or.inl (le_of_eq hord_e.2.2.2.1))) (by decide) (by decide) hpc35 hx1_35
    (by rw [hr35 .x10 (by decide), hr34 .x10 (by decide), hr33 .x10 (by decide), hx10_32, rdW_of_mem_eq hm31,
            hmem30_23 _ (hlt_eb 104 (by decide)) (hnot_r0 _ (heb_lt_rem 104 (by decide))), hmem23_s _ (hlt_eb 104 (by decide)) (hdisj_eb_scr 104 (by decide)), hptrs.hpbr])
    (by rw [hr35 .x11 (by decide), hr34 .x11 (by decide), hx11_33, rdW_of_mem_eq (hm32.trans hm31),
            hmem30_23 _ (hlt_eb 112 (by decide)) (hnot_r0 _ (heb_lt_rem 112 (by decide))), hmem23_s _ (hlt_eb 112 (by decide)) (hdisj_eb_scr 112 (by decide)), hptrs.hpr0])
    ((hr35 .x12 (by decide)).trans hx12_34)
  have hbr_36' : getS s36 elay.bestRemAddr FP_L_W = fpRem0 Da := by rw [hbr_36, getS_of_mem_eq hm35_30, hrem0_30]
  have hregs36 := fpRegs_of_leaf_init hreg36 hregs35
  have hmem36_30 : MemExcept s30 s36 (fun addr => InRange addr elay.bestRemAddr (elay.bestRemAddr + 8 * FP_L_W)) :=
    (MemExcept.of_mem_eq hm35_30 _).trans (MemExcept.of_memOnlyIn_range hmem36)
  -- 2170..2177: bi_copy(remAddr q, rem0Addr, L_W)
  obtain ⟨s37, r37, hpc37, hm37, hx5_37, hr37⟩ := step_ld_ex (idx := 2170) (addr := elay.sb + 240) (by decide) hpc36 dec_2170
    (by rw [hregs36.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_37v : s37.getReg .x5 = BitVec.ofNat 64 elay.eb := by
    rw [hx5_37, hmem36_30 _ hlt_s240 (hnot_br _ hs240_lt_rem), hmem30_23 _ hlt_s240 (hnot_r0 _ hs240_lt_rem),
        hmem23_s _ hlt_s240 hdisj_s240_scr, hptrs.heb]
  obtain ⟨s38, r38, hpc38, hm38, hx6_38, hr38⟩ := step_ld_ex (idx := 2171) (addr := elay.eb + 48) (by decide) hpc37 dec_2171
    (by rw [hx5_37v, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) he6.1 he6.2.1 he6.2.2 (by decide)
  obtain ⟨s39, r39, hpc39, hm39, hx6_39, hr39⟩ := step_mul_nat_ex (idx := 2172) (by decide) hpc38 dec_2172
    (by rw [hx6_38, rdW_of_mem_eq hm37, hmem36_30 _ (hlt_eb 48 (by decide)) (hnot_br _ (heb_lt_rem 48 (by decide))),
            hmem30_23 _ (hlt_eb 48 (by decide)) (hnot_r0 _ (heb_lt_rem 48 (by decide))), hmem23_s _ (hlt_eb 48 (by decide)) (hdisj_eb_scr 48 (by decide)), hptrs.hq])
    ((hr38 .x18 (by decide)).trans ((hr37 .x18 (by decide)).trans hregs36.hx18)) (by decide)
  obtain ⟨s40, r40, hpc40, hm40, hx10_40, hr40⟩ := step_ld_ex (idx := 2173) (addr := elay.eb + 96) (by decide) hpc39 dec_2173
    (by rw [(hr39 .x5 (by decide)).trans ((hr38 .x5 (by decide)).trans hx5_37v), show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)]) he12.1 he12.2.1 he12.2.2 (by decide)
  obtain ⟨s41, r41, hpc41, hm41, hx10_41, hr41⟩ := step_add_nat_ex (idx := 2174) (by decide) hpc40 dec_2174
    (by rw [hx10_40, rdW_of_mem_eq (hm39.trans (hm38.trans hm37)), hmem36_30 _ (hlt_eb 96 (by decide)) (hnot_br _ (heb_lt_rem 96 (by decide))),
            hmem30_23 _ (hlt_eb 96 (by decide)) (hnot_r0 _ (heb_lt_rem 96 (by decide))), hmem23_s _ (hlt_eb 96 (by decide)) (hdisj_eb_scr 96 (by decide)), hptrs.hprem])
    ((hr40 .x6 (by decide)).trans hx6_39) (by decide)
  obtain ⟨s42, r42, hpc42, hm42, hx11_42, hr42⟩ := step_ld_ex (idx := 2175) (addr := elay.eb + 112) (by decide) hpc41 dec_2175
    (by rw [(hr41 .x5 (by decide)).trans ((hr40 .x5 (by decide)).trans ((hr39 .x5 (by decide)).trans ((hr38 .x5 (by decide)).trans hx5_37v))),
            show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)]) he14.1 he14.2.1 he14.2.2 (by decide)
  obtain ⟨s43, r43, hpc43, hm43, hx12_43, hr43⟩ := step_addi_nat_ex (idx := 2176) (rd := .x12) (off := 0) (by decide) hpc42 dec_2176
    ((hr42 .x9 (by decide)).trans ((hr41 .x9 (by decide)).trans ((hr40 .x9 (by decide)).trans ((hr39 .x9 (by decide)).trans ((hr38 .x9 (by decide)).trans ((hr37 .x9 (by decide)).trans hregs36.hx9)))))) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx12_43
  obtain ⟨s44, r44, hpc44, hm44, hx1_44, hr44⟩ := step_jal_ex (idx := 2177) (target := lbl_bi_copy) (rd := .x1) (by decide) hpc43 dec_2177
    (pc_jal_bwd (idx := 2177) (off := 2088840) (target := 99) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm44_36 : s44.mem = s36.mem := hm44.trans (hm43.trans (hm42.trans (hm41.trans (hm40.trans (hm39.trans (hm38.trans hm37))))))
  have hregs44 : FPRegs elay.toFPLayout s44 := FPRegs.of_sregs (fun r hmem => by
    have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr44 r hne.1).trans ((hr43 r hne.2.2.2.2.2).trans ((hr42 r hne.2.2.2.2.1).trans ((hr41 r hne.2.2.2.1).trans
      ((hr40 r hne.2.2.2.1).trans ((hr39 r hne.2.2.1).trans ((hr38 r hne.2.2.1).trans (hr37 r hne.2.1)))))))) hregs36
  obtain ⟨s45, r45, hpc45, hreg45, hmem45, _, hremq_45⟩ := run_bi_copy (elay.remAddr_ok hq_le) elay.rem0_ok.toRead
    (Or.inr (Or.inl (le_trans hord_e.2.2.1 (Nat.le_trans (Nat.le_add_right _ _) (le_of_eq hord_e.2.2.2.1))))) (by decide) (by decide) hpc44 hx1_44
    (by rw [hr44 .x10 (by decide), hr43 .x10 (by decide), hr42 .x10 (by decide), hx10_41]; rfl)
    (by rw [hr44 .x11 (by decide), hr43 .x11 (by decide), hx11_42, rdW_of_mem_eq (hm41.trans (hm40.trans (hm39.trans (hm38.trans hm37)))),
            hmem36_30 _ (hlt_eb 112 (by decide)) (hnot_br _ (heb_lt_rem 112 (by decide))),
            hmem30_23 _ (hlt_eb 112 (by decide)) (hnot_r0 _ (heb_lt_rem 112 (by decide))),
            hmem23_s _ (hlt_eb 112 (by decide)) (hdisj_eb_scr 112 (by decide)), hptrs.hpr0])
    ((hr44 .x12 (by decide)).trans hx12_43)
  have hrem0_36 : getS s36 elay.rem0Addr FP_L_W = fpRem0 Da :=
    (hmem36_30.getS_eq elay.rem0_ok.lt_pow64 fun w hw h => by unfold InRange at h; exact Nat.not_lt.mpr (le_trans (le_of_eq hord_e.2.2.2.1.symm) (Nat.le_add_right _ _)) h.2).trans hrem0_30
  have hremq_45' : getS s45 (elay.remAddr (b - a)) FP_L_W = fpRem0 Da := by rw [hremq_45, getS_of_mem_eq hm44_36, hrem0_36]
  have hregs45 := fpRegs_of_leaf_init hreg45 hregs44
  have hmem45_36 : MemExcept s36 s45 (fun addr => InRange addr (elay.remAddr (b - a)) (elay.remAddr (b - a) + 8 * FP_L_W)) :=
    (MemExcept.of_mem_eq hm44_36 _).trans (MemExcept.of_memOnlyIn_range hmem45)
  -- 2178..2181: cur_r := q - 1
  obtain ⟨s46, r46, hpc46, hm46, hx5_46, hr46⟩ := step_ld_ex (idx := 2178) (addr := elay.sb + 240) (by decide) hpc45 dec_2178
    (by rw [hregs45.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_46v : s46.getReg .x5 = BitVec.ofNat 64 elay.eb := by
    rw [hx5_46, hmem45_36 _ hlt_s240 (hnot_rq _ hs240_lt_rem),
        hmem36_30 _ hlt_s240 (hnot_br _ hs240_lt_rem), hmem30_23 _ hlt_s240 (hnot_r0 _ hs240_lt_rem),
        hmem23_s _ hlt_s240 hdisj_s240_scr, hptrs.heb]
  obtain ⟨s47, r47, hpc47, hm47, hx6_47, hr47⟩ := step_ld_ex (idx := 2179) (addr := elay.eb + 48) (by decide) hpc46 dec_2179
    (by rw [hx5_46v, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) he6.1 he6.2.1 he6.2.2 (by decide)
  obtain ⟨s48, r48, hpc48, hm48, hx6_48, hr48⟩ := step_addi_neg1_ex (idx := 2180) (by decide) hpc47 dec_2180
    (by rw [hx6_47, rdW_of_mem_eq hm46, hmem45_36 _ (hlt_eb 48 (by decide)) (hnot_rq _ (heb_lt_rem 48 (by decide))),
            hmem36_30 _ (hlt_eb 48 (by decide)) (hnot_br _ (heb_lt_rem 48 (by decide))),
            hmem30_23 _ (hlt_eb 48 (by decide)) (hnot_r0 _ (heb_lt_rem 48 (by decide))),
            hmem23_s _ (hlt_eb 48 (by decide)) (hdisj_eb_scr 48 (by decide)), hptrs.hq])
    hq_pos (lt_of_le_of_lt hq_le (by decide)) (by decide)
  obtain ⟨s49, r49, hpc49, hwr49, hfr49, hr49⟩ := step_sd_ex (idx := 2181) (addr := elay.eb + 24) (by decide) hpc48 dec_2181
    (by rw [(hr48 .x5 (by decide)).trans ((hr47 .x5 (by decide)).trans hx5_46v), show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he3w.1 he3w.2.1 he3w.2.2
  have hregs49 : FPRegs elay.toFPLayout s49 := FPRegs.of_sregs (fun r hmem => by
    have hne : r ≠ .x5 ∧ r ≠ .x6 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr49 r).trans ((hr48 r hne.2).trans ((hr47 r hne.2).trans (hr46 r hne.1)))) hregs45
  have hmem49_45 : MemExcept s45 s49 (fun addr => addr = elay.eb + 24) := fun addr ha hne => by
    rw [hfr49 addr ha hne, rdW_of_mem_eq (hm48.trans (hm47.trans hm46))]
  have hmem_tot : MemExcept s s49 (fun addr => EnumScratchMod elay addr ∨ addr = elay.eb + 24 ∨
      InRange addr (elay.remAddr (b - a)) (elay.remAddr (b - a) + 8 * FP_L_W) ∨
      InRange addr elay.bestRemAddr elay.sjBase) :=
    (((hmem23_s.mono fun _ h => Or.inl h).trans
      (hmem30_23.mono fun _ h => Or.inr (Or.inr (Or.inr (by unfold InRange at h ⊢; omega))))).trans
      ((hmem36_30.mono fun _ h => Or.inr (Or.inr (Or.inr (by unfold InRange at h ⊢; omega)))).trans
        (hmem45_36.mono fun _ h => Or.inr (Or.inr (Or.inl h))))).trans
      (hmem49_45.mono fun _ h => Or.inr (Or.inl h))
  have hr_p1 := (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo r4
  have hr_p2 := (((((((((GuardedRunsLe.of_exact r5).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo
    (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
    (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo r13)
  have hr_p3 := (((((r14.thenDo (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo
    (GuardedRunsLe.of_exact r17)).thenDo r18).thenDo
    ((((r19.thenDo (GuardedRunsLe.of_exact r20)).thenDo r21).thenDo (GuardedRunsLe.of_exact r22)).thenDo r23))
  have hr_p4 := (((((((GuardedRunsLe.of_exact r24).thenDo (GuardedRunsLe.of_exact r25)).thenDo r26).thenDo r27).thenDo
    (GuardedRunsLe.of_exact r28)).thenDo (GuardedRunsLe.of_exact r29)).thenDo r30).thenDo
    ((((((GuardedRunsLe.of_exact r31).thenDo (GuardedRunsLe.of_exact r32)).thenDo (GuardedRunsLe.of_exact r33)).thenDo
      (GuardedRunsLe.of_exact r34)).thenDo (GuardedRunsLe.of_exact r35)).thenDo r36)
  have hr_p5 := (((((((((GuardedRunsLe.of_exact r37).thenDo (GuardedRunsLe.of_exact r38)).thenDo (GuardedRunsLe.of_exact r39)).thenDo
    (GuardedRunsLe.of_exact r40)).thenDo (GuardedRunsLe.of_exact r41)).thenDo (GuardedRunsLe.of_exact r42)).thenDo
    (GuardedRunsLe.of_exact r43)).thenDo (GuardedRunsLe.of_exact r44)).thenDo r45).thenDo
    ((((GuardedRunsLe.of_exact r46).thenDo (GuardedRunsLe.of_exact r47)).thenDo (GuardedRunsLe.of_exact r48)).thenDo (GuardedRunsLe.of_exact r49))
  refine ⟨s49, ((((hr_p1.thenDo hr_p2).thenDo hr_p3).thenDo hr_p4).thenDo hr_p5).mono (by omega) (by omega),
    hpc49, hregs49, hmem_tot, ?_, ?_, ?_, by rw [hwr49, hx6_48]⟩
  · rw [hmem49_45.getS_eq elay.rem0_ok.lt_pow64 (fun w hw h => by omega),
        hmem45_36.getS_eq elay.rem0_ok.lt_pow64 (fun w hw h => by unfold InRange EnumLayout.remAddr at h; omega), hrem0_36]
  · rw [hmem49_45.getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by omega),
        hmem45_36.getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by unfold InRange EnumLayout.remAddr at h; omega), hbr_36']
  · rw [hmem49_45.getS_eq (elay.remAddr_ok hq_le).lt_pow64 (fun w hw h => by simp [EnumLayout.remAddr] at h; omega), hremq_45']

/-- Full verified `fp_enum_block128` initialization (`PC 2085..2181 → 2182`, `≤ cyEn128Init (b - a)` cycles)! -/
theorem run_en128_init {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b ret : Nat} {Da : Int} {s : State}
    (hq_pos : 0 < b - a) (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q)
    (hDa_pos : 0 < Da) (hDa_mul : 1001 * Da < 2 ^ (64 * FP_L_W - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_enum_block128))
    (hregs : FPRegs elay.toFPLayout s)
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 b)
    (htone : getS s (elay.slot 20) FP_L_W = 1)
    (hDa_mem : getS s (elay.dAddr a) FP_L_W = Da) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyEn128Init (b - a)) (cyEn128Init (b - a)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_fresh) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (EnumAllMod elay) ∧
      EnumPtrs elay a b sf ∧
      rdW sf (elay.eb + 0) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      rdW sf (elay.eb + 24) = BitVec.ofNat 64 (b - a - 1) ∧
      getS sf elay.rem0Addr FP_L_W = fpRem0 Da ∧
      getS sf elay.bestRemAddr FP_L_W = fpRem0 Da ∧
      getS sf (elay.remAddr (b - a)) FP_L_W = fpRem0 Da ∧
      (∀ t < b - a, getS sf (elay.bestXAddr t) 2 = if t = 0 then 1 else 0) ∧
      rdW sf (elay.nzAddr (b - a - 1)) = BitVec.ofNat 64 0 := by
  have hDa_mul' : 1001 * Da < fpBoundWInit := hDa_mul
  clear hDa_mul
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hge_d : elay.dAddr a + 8 * FP_L_W ≤ elay.eb := by
    have h1 : a * (8 * FP_L_W) + 8 * FP_L_W ≤ k * (8 * FP_L_W) := by
      have := Nat.mul_le_mul_right (8 * FP_L_W) (show a + 1 ≤ k by omega)
      rwa [Nat.add_mul, Nat.one_mul] at this
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dAddr]; omega
  have hord : elay.sb + 256 ≤ elay.eb ∧ elay.eb + 128 = elay.xBase ∧ elay.xBase ≤ elay.bestXBase ∧ elay.bestXBase + 16 * FP_MAX_Q = elay.hiBase ∧
      elay.hiBase ≤ elay.nzBase ∧ elay.nzBase + 8 * FP_MAX_Q = elay.remBase ∧
      elay.remBase + (b - a) * (8 * FP_L_W) + 8 * FP_L_W ≤ elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr ∧ elay.rem0Addr + 8 * FP_L_W = elay.sjBase ∧
      elay.sjBase ≤ elay.enumEnd := by
    refine ⟨?_, rfl, ?_, rfl, ?_, rfl, ?_, rfl, rfl, ?_⟩
    · simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
        FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega
    · simp only [EnumLayout.bestXBase]; omega
    · simp only [EnumLayout.nzBase]; omega
    · simp only [EnumLayout.bestRemAddr]; have := Nat.mul_le_mul_right (8 * FP_L_W) hq_le; rw [Nat.add_mul, Nat.one_mul]; omega
    · simp only [EnumLayout.enumEnd]; omega
  obtain ⟨s1, r1, hpc1, hregs1, hmem1, hptrs1, hra1, hx5_1, hx6_1⟩ := run_en128_init_hdr elay hq_pos hab hpc hregs hra hx10 hx11
  obtain ⟨s2, r2, hpc2, hregs2, hmem2, hbx2, hnz2⟩ := run_en128_init_arrs elay hq_pos hq_le hpc1 hregs1 hptrs1 hx5_1 hx6_1
  have hmem2_all : MemExcept s1 s2 (fun addr => InRange addr elay.xBase elay.remBase) := hmem2
  have hmem12_all : MemExcept s s2 (EnumAllMod elay) :=
    (hmem1.mono fun addr h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (by unfold InRange at h ⊢; omega)))).trans
      (hmem2.mono fun addr h => Or.inr (Or.inr (by unfold InRange at h ⊢; omega)))
  have hlt_eb := elay.ehdr_ok.lt_pow64
  have hlt_sb := elay.hdr_ok.lt_pow64
  have hptrs_of : ∀ {sA sB : State} {P : Nat → Prop}, EnumPtrs elay a b sA → MemExcept sA sB P →
      ¬ P (elay.sb + 240) → (∀ off < 128, off ≠ 24 → ¬ P (elay.eb + off)) → EnumPtrs elay a b sB := by
    intro sA sB P hp hm hs hnot
    exact {
      heb := (hm _ (by omega) hs).trans hp.heb
      ha := (hm _ (by omega) (hnot 8 (by decide) (by decide))).trans hp.ha
      hq := (hm _ (by omega) (hnot 48 (by decide) (by decide))).trans hp.hq
      hpx := (hm _ (by omega) (hnot 64 (by decide) (by decide))).trans hp.hpx
      hpbx := (hm _ (by omega) (hnot 72 (by decide) (by decide))).trans hp.hpbx
      hphi := (hm _ (by omega) (hnot 80 (by decide) (by decide))).trans hp.hphi
      hpnz := (hm _ (by omega) (hnot 88 (by decide) (by decide))).trans hp.hpnz
      hprem := (hm _ (by omega) (hnot 96 (by decide) (by decide))).trans hp.hprem
      hpbr := (hm _ (by omega) (hnot 104 (by decide) (by decide))).trans hp.hpbr
      hpr0 := (hm _ (by omega) (hnot 112 (by decide) (by decide))).trans hp.hpr0
      hpsj := (hm _ (by omega) (hnot 120 (by decide) (by decide))).trans hp.hpsj }
  have hptrs2 : EnumPtrs elay a b s2 :=
    hptrs_of hptrs1 hmem2 (fun h => by unfold InRange at h; omega) (fun off hoff _ h => by unfold InRange at h; omega)
  have hdisj_all_t20 : ∀ w < FP_L_W, ¬ EnumAllMod elay (elay.slot 20 + 8 * w) := fun w hw h => by
    unfold EnumAllMod EnumScratchMod InRange at h
    simp only [FPLayout.tb, FPLayout.slot] at h hge_eb
    rcases h with (h|h|h|h)|h|h <;> omega
  have hdisj_all_da : ∀ w < FP_L_W, ¬ EnumAllMod elay (elay.dAddr a + 8 * w) := fun w hw h => by
    unfold EnumAllMod EnumScratchMod InRange at h
    have hge_d0 : elay.slot 20 + 8 * FP_L_W ≤ elay.dAddr a := by
      simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
    simp only [FPLayout.tb, FPLayout.slot] at h hge_eb hge_d hge_d0
    rcases h with (h|h|h|h)|h|h <;> omega
  have htone2 : getS s2 (elay.slot 20) FP_L_W = 1 :=
    (hmem12_all.getS_eq (elay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64 hdisj_all_t20).trans htone
  have hDa2 : getS s2 (elay.dAddr a) FP_L_W = Da :=
    (hmem12_all.getS_eq (elay.dAddr_ok (j := a) (by omega)).lt_pow64 hdisj_all_da).trans hDa_mem
  obtain ⟨s3, r3, hpc3, hregs3, hmem3, hrem0_3, hbr_3, hremq_3, hcur3⟩ :=
    run_en128_init_rem0 elay hq_pos hab hq_le hDa_pos hDa_mul' hpc2 hregs2 hptrs2 htone2 hDa2
  have hdisj_3_eb : ∀ off < 128, off ≠ 24 → ¬ (EnumScratchMod elay (elay.eb + off) ∨ elay.eb + off = elay.eb + 24 ∨
      InRange (elay.eb + off) (elay.remAddr (b - a)) (elay.remAddr (b - a) + 8 * FP_L_W) ∨
      InRange (elay.eb + off) elay.bestRemAddr elay.sjBase) := fun off hoff hne h => by
    unfold EnumScratchMod InRange at h
    simp only [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb
    rcases h with (h|h|h|h)|h|h|h <;> omega
  have hdisj_3_s240 : ¬ (EnumScratchMod elay (elay.sb + 240) ∨ elay.sb + 240 = elay.eb + 24 ∨
      InRange (elay.sb + 240) (elay.remAddr (b - a)) (elay.remAddr (b - a) + 8 * FP_L_W) ∨
      InRange (elay.sb + 240) elay.bestRemAddr elay.sjBase) := fun h => by
    unfold EnumScratchMod InRange at h
    simp only [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb
    rcases h with (h|h|h|h)|h|h|h <;> omega
  have hptrs3 : EnumPtrs elay a b s3 := hptrs_of hptrs2 hmem3 hdisj_3_s240 hdisj_3_eb
  have hmem3_all : MemExcept s2 s3 (EnumAllMod elay) := hmem3.mono fun addr h => by
    rcases h with h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · unfold InRange at h; simp only [EnumLayout.remAddr] at h; exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · unfold InRange at h; exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  have hdisj_3_arr : ∀ addr, elay.xBase ≤ addr → addr < elay.remBase →
      ¬ (EnumScratchMod elay addr ∨ addr = elay.eb + 24 ∨
        InRange addr (elay.remAddr (b - a)) (elay.remAddr (b - a) + 8 * FP_L_W) ∨
        InRange addr elay.bestRemAddr elay.sjBase) := fun addr h1 h2 h => by
    unfold EnumScratchMod InRange at h
    simp only [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb
    rcases h with (h|h|h|h)|h|h|h <;> omega
  have hq_mul : (b - a) * (3 + 8 * 2) ≤ FP_MAX_Q * (3 + 8 * 2) := Nat.mul_le_mul_right _ hq_le
  refine ⟨s3, ((r1.thenDo r2).thenDo r3).mono (by unfold cyEn128Init; omega) (by unfold cyEn128Init; omega),
    hpc3, hregs3, hmem12_all.trans hmem3_all, hptrs3, ?_, hcur3, hrem0_3, hbr_3, hremq_3, ?_, ?_⟩
  · rw [hmem3 (elay.eb + 0) (by omega) (hdisj_3_eb 0 (by decide) (by decide)),
        hmem2 (elay.eb + 0) (by omega) (fun h => by unfold InRange at h; omega), hra1]
  · intro t ht
    have hok := elay.bestXAddr_ok (r := t) (by omega)
    rw [hmem3.getS_eq hok.lt_pow64 (fun w hw => hdisj_3_arr _ (by simp [EnumLayout.bestXAddr]; omega)
          (by simp [EnumLayout.bestXAddr]; omega)), hbx2 t ht]
  · rw [hmem3 (elay.nzAddr (b - a - 1)) (by have := elay.nzArr_ok.lt_pow64; simp only [EnumLayout.nzAddr]; omega)
          (hdisj_3_arr _ (by simp [EnumLayout.nzAddr]; omega) (by simp [EnumLayout.nzAddr]; omega)), hnz2 (b - a - 1) (by omega)]

end HermiteSVP.Gen

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

namespace HermiteSVP.Gen.Compact

open HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Exact cycle budget for `fp_enum_block128` initialization (`2085..2181 → 2182`). -/
def cyEn128Init (q : Nat) : Nat :=
  180 + 30 * q + (3 + 6 * (2 * FP_L_W)) + (4 + 15 * FP_L_W) +
  (5 + 6 * FP_L_W) + (175 + 170 * FP_L_W + 128 * FP_L_W * (76 + 40 * FP_L_W)) +
  (4 + 15 * FP_L_W) + 2 * (3 + 8 * FP_L_W)

private theorem fpRegs_of_leaf_init {regions : MemoryRegions} {k inL outL : Nat}
    {lay : FPLayout regions k inL outL} {s s' : State}
    (h : ∀ r, IsNotLeafTemp r → s'.getReg r = s.getReg r) (hr : FPRegs lay s) :
    FPRegs lay s' :=
  FPRegs.of_sregs (fun r hmem => h r (by
    rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hr

private theorem fpRegs_of_cs_init {regions : MemoryRegions} {k inL outL : Nat}
    {lay : FPLayout regions k inL outL} {s s' : State}
    (h : ∀ r, IsCalleeSaved r → r ≠ .x1 → s'.getReg r = s.getReg r) (hr : FPRegs lay s) :
    FPRegs lay s' :=
  FPRegs.of_sregs (fun r hmem => h r
    (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [IsCalleeSaved])
    (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hr

private theorem cdivMod_to_enumScratch128 {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a : Nat}
    (h : CdivMod (elay.slot 4) FP_L_W elay.sb elay.tb a) : EnumScratchMod elay a := by
  unfold CdivMod SdivHdr InRange at h
  unfold EnumScratchMod InRange
  simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢
  rcases h with h|h|(h|h|h)|h|h|h
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))

/-- Part 1 (`2085..2114`): computes `eb`, saves `sb+240`, `eb+0=ra`, `eb+8=a`, `eb+48=q`, `eb+40=0`, and `EnumPtrs`. -/
private theorem run_en128_init_hdr {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b ret : Nat} {s : State}
    (hq_pos : 0 < b - a) (hab : b ≤ k)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_enum_block128))
    (hregs : FPRegs elay.toFPLayout s)
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 b) :
    ∃ sf : State, GuardedRunsLe regions s sf 35 35 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 2115) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (fun addr => addr = elay.sb + 240 ∨ InRange addr elay.eb (elay.eb + 128)) ∧
      EnumPtrs elay a b sf ∧
      rdW sf (elay.eb + 0) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      sf.getReg .x5 = BitVec.ofNat 64 elay.eb ∧
      sf.getReg .x6 = BitVec.ofNat 64 (b - a) := by
  have hkN := elay.hkN; have hN_lt : FP_N < 2 ^ 20 := by decide
  have hlt_h := elay.ehdr_ok.lt_pow64
  have hlt_s := elay.hdr_ok.lt_pow64
  have hge_eb : elay.sb + 240 < elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega
  have hlt_eb : ∀ off < 128, elay.eb + off < 2 ^ 64 := fun off hoff => by omega
  have hne_eb : ∀ a b : Nat, a ≠ b → elay.eb + a ≠ elay.eb + b := fun a b h heq => h (Nat.add_left_cancel heq)
  have hlt_s240 : elay.sb + 240 < 2 ^ 64 := by omega
  have hne_s_e : ∀ off : Nat, elay.sb + 240 ≠ elay.eb + off := fun off => by omega
  have hs240 := elay.hdr_ok.word (show 30 < 32 by decide)
  have he0 := elay.ehdr_ok.word (show 0 < 16 by decide)
  have he1 := elay.ehdr_ok.word (show 1 < 16 by decide)
  have he5 := elay.ehdr_ok.word (show 5 < 16 by decide)
  have he6 := elay.ehdr_ok.word (show 6 < 16 by decide)
  have he8 := elay.ehdr_ok.word (show 8 < 16 by decide)
  have he9 := elay.ehdr_ok.word (show 9 < 16 by decide)
  have he10 := elay.ehdr_ok.word (show 10 < 16 by decide)
  have he11 := elay.ehdr_ok.word (show 11 < 16 by decide)
  have he12 := elay.ehdr_ok.word (show 12 < 16 by decide)
  have he13 := elay.ehdr_ok.word (show 13 < 16 by decide)
  have he14 := elay.ehdr_ok.word (show 14 < 16 by decide)
  have he15 := elay.ehdr_ok.word (show 15 < 16 by decide)
  -- 2085..2090: eb = muBase + (k*(k-1)/2)*520
  obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_addi_neg1_ex (idx := 2085) (by decide) hpc dec_2085 hregs.hx8 (by omega) (by omega) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_mul_nat_ex (idx := 2086) (by decide) hpc1 dec_2086 ((hr1 .x8 (by decide)).trans hregs.hx8) hx6_1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_srli1_nat_ex (idx := 2087) (by decide) hpc2 dec_2087 hx6_2 (by
    have h1 : k * (k - 1) ≤ FP_N * FP_N := Nat.mul_le_mul hkN (le_trans (Nat.sub_le k 1) hkN)
    have h2 : FP_N * FP_N < 2 ^ 40 := by decide
    exact lt_of_le_of_lt h1 (lt_trans h2 (by decide))) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ := step_li_nat_ex (idx := 2088) (rd := .x5) (rd_nat := 8 * FP_L_MU) (by decide) hpc3 dec_2088 (by decide) (by decide) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_mul_nat_ex (idx := 2089) (by decide) hpc4 dec_2089 ((hr4 .x6 (by decide)).trans hx6_3) hx5_4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ := step_add_nat_ex (idx := 2090) (by decide) hpc5 dec_2090
    ((hr5 .x26 (by decide)).trans ((hr4 .x26 (by decide)).trans ((hr3 .x26 (by decide)).trans
      ((hr2 .x26 (by decide)).trans ((hr1 .x26 (by decide)).trans hregs.hx26))))) hx6_5 (by decide)
  have hx5_6v : s6.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_6
  have hm6_s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
  have hkeep6 : ∀ r, r ≠ .x5 → r ≠ .x6 → s6.getReg r = s.getReg r := fun r h5 h6 =>
    (hr6 r h5).trans ((hr5 r h6).trans ((hr4 r h5).trans ((hr3 r h6).trans ((hr2 r h6).trans (hr1 r h6)))))
  have hregs6 : FPRegs elay.toFPLayout s6 := FPRegs.of_sregs (fun r hmem =>
    hkeep6 r (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
             (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs
  -- 2091..2096: store eb, ra, a, q, 0
  obtain ⟨s7, r7, hpc7, hwr7, hfr7, hr7⟩ := step_sd_ex (idx := 2091) (addr := elay.sb + 240) (by decide) hpc6 dec_2091
    (by rw [hregs6.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2
  obtain ⟨s8, r8, hpc8, hwr8, hfr8, hr8⟩ := step_sd_ex (idx := 2092) (addr := elay.eb + 0) (by decide) hpc7 dec_2092
    (by rw [(hr7 .x5).trans hx5_6v, sext12_zero, BitVec.add_zero]; rfl) he0.1 he0.2.1 he0.2.2
  obtain ⟨s9, r9, hpc9, hwr9, hfr9, hr9⟩ := step_sd_ex (idx := 2093) (addr := elay.eb + 8) (by decide) hpc8 dec_2093
    (by rw [(hr8 .x5).trans ((hr7 .x5).trans hx5_6v), show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) he1.1 he1.2.1 he1.2.2
  obtain ⟨s10, r10, hpc10, hm10, hx6_10, hr10⟩ := step_sub_nat_ex (idx := 2094) (by decide) hpc9 dec_2094
    ((hr9 .x11).trans ((hr8 .x11).trans ((hr7 .x11).trans ((hkeep6 .x11 (by decide) (by decide)).trans hx11))))
    ((hr9 .x10).trans ((hr8 .x10).trans ((hr7 .x10).trans ((hkeep6 .x10 (by decide) (by decide)).trans hx10))))
    (by omega) (by omega) (by decide)
  have hx5_10 : s10.getReg .x5 = BitVec.ofNat 64 elay.eb :=
    (hr10 .x5 (by decide)).trans ((hr9 .x5).trans ((hr8 .x5).trans ((hr7 .x5).trans hx5_6v)))
  obtain ⟨s11, r11, hpc11, hwr11, hfr11, hr11⟩ := step_sd_ex (idx := 2095) (addr := elay.eb + 48) (by decide) hpc10 dec_2095
    (by rw [hx5_10, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) he6.1 he6.2.1 he6.2.2
  obtain ⟨s12, r12, hpc12, hwr12, hfr12, hr12⟩ := step_sd_ex (idx := 2096) (addr := elay.eb + 40) (by decide) hpc11 dec_2096
    (by rw [(hr11 .x5).trans hx5_10, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) he5.1 he5.2.1 he5.2.2
  have hx5_12 : s12.getReg .x5 = BitVec.ofNat 64 elay.eb := (hr12 .x5).trans ((hr11 .x5).trans hx5_10)
  have hx6_12 : s12.getReg .x6 = BitVec.ofNat 64 (b - a) := (hr12 .x6).trans ((hr11 .x6).trans hx6_10)
  have hregs12 : FPRegs elay.toFPLayout s12 := FPRegs.of_sregs (fun r hmem =>
    (hr12 r).trans ((hr11 r).trans ((hr10 r (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
      ((hr9 r).trans ((hr8 r).trans (hr7 r)))))) hregs6
  -- 2097..2114: 8 array pointers into eb+64..120
  obtain ⟨s13, r13, hpc13, hm13, hx7_13, hr13⟩ := step_addi_nat_ex (idx := 2097) (rd := .x7) (off := 128) (by decide) hpc12 dec_2097 hx5_12 (by decide) (by decide) (by decide)
  obtain ⟨s14, r14, hpc14, hwr14, hfr14, hr14⟩ := step_sd_ex (idx := 2098) (addr := elay.eb + 64) (by decide) hpc13 dec_2098
    (by rw [(hr13 .x5 (by decide)).trans hx5_12, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]) he8.1 he8.2.1 he8.2.2
  obtain ⟨s15, r15, hpc15, hm15, hx7_15, hr15⟩ := step_addi_nat_ex (idx := 2099) (rd := .x7) (off := 16 * FP_MAX_Q) (by decide) hpc14 dec_2099
    ((hr14 .x7).trans hx7_13) (by decide) (by decide) (by decide)
  obtain ⟨s16, r16, hpc16, hwr16, hfr16, hr16⟩ := step_sd_ex (idx := 2100) (addr := elay.eb + 72) (by decide) hpc15 dec_2100
    (by rw [(hr15 .x5 (by decide)).trans ((hr14 .x5).trans ((hr13 .x5 (by decide)).trans hx5_12)),
            show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)]) he9.1 he9.2.1 he9.2.2
  obtain ⟨s17, r17, hpc17, hm17, hx7_17, hr17⟩ := step_addi_nat_ex (idx := 2101) (rd := .x7) (off := 16 * FP_MAX_Q) (by decide) hpc16 dec_2101
    ((hr16 .x7).trans hx7_15) (by decide) (by decide) (by decide)
  obtain ⟨s18, r18, hpc18, hwr18, hfr18, hr18⟩ := step_sd_ex (idx := 2102) (addr := elay.eb + 80) (by decide) hpc17 dec_2102
    (by rw [(hr17 .x5 (by decide)).trans ((hr16 .x5).trans ((hr15 .x5 (by decide)).trans ((hr14 .x5).trans ((hr13 .x5 (by decide)).trans hx5_12)))),
            show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)]) he10.1 he10.2.1 he10.2.2
  obtain ⟨s19, r19, hpc19, hm19, hx7_19, hr19⟩ := step_addi_nat_ex (idx := 2103) (rd := .x7) (off := 16 * FP_MAX_Q) (by decide) hpc18 dec_2103
    ((hr18 .x7).trans hx7_17) (by decide) (by decide) (by decide)
  obtain ⟨s20, r20, hpc20, hwr20, hfr20, hr20⟩ := step_sd_ex (idx := 2104) (addr := elay.eb + 88) (by decide) hpc19 dec_2104
    (by rw [(hr19 .x5 (by decide)).trans ((hr18 .x5).trans ((hr17 .x5 (by decide)).trans ((hr16 .x5).trans ((hr15 .x5 (by decide)).trans ((hr14 .x5).trans ((hr13 .x5 (by decide)).trans hx5_12)))))),
            show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)]) he11.1 he11.2.1 he11.2.2
  obtain ⟨s21, r21, hpc21, hm21, hx7_21, hr21⟩ := step_addi_nat_ex (idx := 2105) (rd := .x7) (off := 8 * FP_MAX_Q) (by decide) hpc20 dec_2105
    ((hr20 .x7).trans hx7_19) (by decide) (by decide) (by decide)
  obtain ⟨s22, r22, hpc22, hwr22, hfr22, hr22⟩ := step_sd_ex (idx := 2106) (addr := elay.eb + 96) (by decide) hpc21 dec_2106
    (by rw [(hr21 .x5 (by decide)).trans ((hr20 .x5).trans ((hr19 .x5 (by decide)).trans ((hr18 .x5).trans ((hr17 .x5 (by decide)).trans ((hr16 .x5).trans ((hr15 .x5 (by decide)).trans ((hr14 .x5).trans ((hr13 .x5 (by decide)).trans hx5_12)))))))),
            show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)]) he12.1 he12.2.1 he12.2.2
  have hkeep22 : ∀ r, r ≠ .x7 → s22.getReg r = s12.getReg r := fun r h7 =>
    (hr22 r).trans ((hr21 r h7).trans ((hr20 r).trans ((hr19 r h7).trans ((hr18 r).trans ((hr17 r h7).trans
      ((hr16 r).trans ((hr15 r h7).trans ((hr14 r).trans (hr13 r h7)))))))))
  obtain ⟨s23, r23, hpc23, hm23, hx28_23, hr23⟩ := step_li_nat_ex (idx := 2107) (rd := .x28) (rd_nat := FP_MAX_Q + 1) (by decide) hpc22 dec_2107 (by decide) (by decide) (by decide)
  obtain ⟨s24, r24, hpc24, hm24, hx28_24, hr24⟩ := step_mul_nat_ex (idx := 2108) (by decide) hpc23 dec_2108 hx28_23
    ((hr23 .x18 (by decide)).trans ((hkeep22 .x18 (by decide)).trans hregs12.hx18)) (by decide)
  obtain ⟨s25, r25, hpc25, hm25, hx7_25, hr25⟩ := step_add_nat_ex (idx := 2109) (by decide) hpc24 dec_2109
    ((hr24 .x7 (by decide)).trans ((hr23 .x7 (by decide)).trans ((hr22 .x7).trans hx7_21))) hx28_24 (by decide)
  obtain ⟨s26, r26, hpc26, hwr26, hfr26, hr26⟩ := step_sd_ex (idx := 2110) (addr := elay.eb + 104) (by decide) hpc25 dec_2110
    (by rw [(hr25 .x5 (by decide)).trans ((hr24 .x5 (by decide)).trans ((hr23 .x5 (by decide)).trans ((hkeep22 .x5 (by decide)).trans hx5_12))),
            show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)]) he13.1 he13.2.1 he13.2.2
  have hx18_26 : s26.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) :=
    (hr26 .x18).trans ((hr25 .x18 (by decide)).trans ((hr24 .x18 (by decide)).trans ((hr23 .x18 (by decide)).trans ((hkeep22 .x18 (by decide)).trans hregs12.hx18))))
  obtain ⟨s27, r27, hpc27, hm27, hx7_27, hr27⟩ := step_add_nat_ex (idx := 2111) (by decide) hpc26 dec_2111 ((hr26 .x7).trans hx7_25) hx18_26 (by decide)
  obtain ⟨s28, r28, hpc28, hwr28, hfr28, hr28⟩ := step_sd_ex (idx := 2112) (addr := elay.eb + 112) (by decide) hpc27 dec_2112
    (by rw [(hr27 .x5 (by decide)).trans ((hr26 .x5).trans ((hr25 .x5 (by decide)).trans ((hr24 .x5 (by decide)).trans ((hr23 .x5 (by decide)).trans ((hkeep22 .x5 (by decide)).trans hx5_12))))),
            show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)]) he14.1 he14.2.1 he14.2.2
  obtain ⟨s29, r29, hpc29, hm29, hx7_29, hr29⟩ := step_add_nat_ex (idx := 2113) (by decide) hpc28 dec_2113 ((hr28 .x7).trans hx7_27) ((hr28 .x18).trans ((hr27 .x18 (by decide)).trans hx18_26)) (by decide)
  obtain ⟨s30, r30, hpc30, hwr30, hfr30, hr30⟩ := step_sd_ex (idx := 2114) (addr := elay.eb + 120) (by decide) hpc29 dec_2114
    (by rw [(hr29 .x5 (by decide)).trans ((hr28 .x5).trans ((hr27 .x5 (by decide)).trans ((hr26 .x5).trans ((hr25 .x5 (by decide)).trans ((hr24 .x5 (by decide)).trans ((hr23 .x5 (by decide)).trans ((hkeep22 .x5 (by decide)).trans hx5_12))))))),
            show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)]) he15.1 he15.2.1 he15.2.2
  have hkeep30 : ∀ r, r ≠ .x7 → r ≠ .x28 → s30.getReg r = s12.getReg r := fun r h7 h28 =>
    (hr30 r).trans ((hr29 r h7).trans ((hr28 r).trans ((hr27 r h7).trans ((hr26 r).trans ((hr25 r h7).trans
      ((hr24 r h28).trans ((hr23 r h28).trans (hkeep22 r h7))))))))
  have hregs30 : FPRegs elay.toFPLayout s30 := FPRegs.of_sregs (fun r hmem =>
    hkeep30 r (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
              (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs12
  have hmem30_s : MemExcept s s30 (fun addr => addr = elay.sb + 240 ∨ InRange addr elay.eb (elay.eb + 128)) := fun addr ha hnot => by
    have hne_s : addr ≠ elay.sb + 240 := fun h => hnot (Or.inl h)
    have hne_e : ∀ off < 128, addr ≠ elay.eb + off := fun off hoff heq => hnot (Or.inr ⟨by omega, by omega⟩)
    rw [hfr30 addr ha (hne_e 120 (by decide)), rdW_of_mem_eq hm29, hfr28 addr ha (hne_e 112 (by decide)), rdW_of_mem_eq hm27,
        hfr26 addr ha (hne_e 104 (by decide)), rdW_of_mem_eq (hm25.trans (hm24.trans hm23)),
        hfr22 addr ha (hne_e 96 (by decide)), rdW_of_mem_eq hm21, hfr20 addr ha (hne_e 88 (by decide)), rdW_of_mem_eq hm19,
        hfr18 addr ha (hne_e 80 (by decide)), rdW_of_mem_eq hm17, hfr16 addr ha (hne_e 72 (by decide)), rdW_of_mem_eq hm15,
        hfr14 addr ha (hne_e 64 (by decide)), rdW_of_mem_eq hm13, hfr12 addr ha (hne_e 40 (by decide)),
        hfr11 addr ha (hne_e 48 (by decide)), rdW_of_mem_eq hm10, hfr9 addr ha (hne_e 8 (by decide)),
        hfr8 addr ha (hne_e 0 (by decide)), hfr7 addr ha hne_s, rdW_of_mem_eq hm6_s]
  have hfr_tail : ∀ addr, addr < 2 ^ 64 → (∀ off ∈ ([64, 72, 80, 88, 96, 104, 112, 120] : List Nat), addr ≠ elay.eb + off) →
      rdW s30 addr = rdW s12 addr := fun addr ha hne => by
    rw [hfr30 addr ha (hne 120 (by decide)), rdW_of_mem_eq hm29, hfr28 addr ha (hne 112 (by decide)), rdW_of_mem_eq hm27,
        hfr26 addr ha (hne 104 (by decide)), rdW_of_mem_eq (hm25.trans (hm24.trans hm23)),
        hfr22 addr ha (hne 96 (by decide)), rdW_of_mem_eq hm21, hfr20 addr ha (hne 88 (by decide)), rdW_of_mem_eq hm19,
        hfr18 addr ha (hne 80 (by decide)), rdW_of_mem_eq hm17, hfr16 addr ha (hne 72 (by decide)), rdW_of_mem_eq hm15,
        hfr14 addr ha (hne 64 (by decide)), rdW_of_mem_eq hm13]
  have hne_lt64 : ∀ a < 64, ∀ off ∈ ([64, 72, 80, 88, 96, 104, 112, 120] : List Nat), elay.eb + a ≠ elay.eb + off := by
    intro a ha off hoff
    have hge64 : 64 ≤ off := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact hne_eb a off (Nat.ne_of_lt (Nat.lt_of_lt_of_le ha hge64))
  have hptrs30 : EnumPtrs elay a b s30 := {
    heb := by
      rw [hfr_tail _ hlt_s240 (fun off _ => hne_s_e off),
          hfr12 _ hlt_s240 (hne_s_e 40), hfr11 _ hlt_s240 (hne_s_e 48), rdW_of_mem_eq hm10,
          hfr9 _ hlt_s240 (hne_s_e 8), hfr8 _ hlt_s240 (hne_s_e 0), hwr7, hx5_6v]
    ha := by
      rw [hfr_tail _ (hlt_eb 8 (by decide)) (hne_lt64 8 (by decide)),
          hfr12 _ (hlt_eb 8 (by decide)) (hne_eb 8 40 (by decide)),
          hfr11 _ (hlt_eb 8 (by decide)) (hne_eb 8 48 (by decide)), rdW_of_mem_eq hm10, hwr9,
          hr8 .x10, hr7 .x10, hkeep6 .x10 (by decide) (by decide), hx10]
    hq := by
      rw [hfr_tail _ (hlt_eb 48 (by decide)) (hne_lt64 48 (by decide)),
          hfr12 _ (hlt_eb 48 (by decide)) (hne_eb 48 40 (by decide)), hwr11, hx6_10]
    hpx := by
      rw [hfr30 _ (hlt_eb 64 (by decide)) (hne_eb 64 120 (by decide)), rdW_of_mem_eq hm29,
          hfr28 _ (hlt_eb 64 (by decide)) (hne_eb 64 112 (by decide)), rdW_of_mem_eq hm27,
          hfr26 _ (hlt_eb 64 (by decide)) (hne_eb 64 104 (by decide)), rdW_of_mem_eq (hm25.trans (hm24.trans hm23)),
          hfr22 _ (hlt_eb 64 (by decide)) (hne_eb 64 96 (by decide)), rdW_of_mem_eq hm21,
          hfr20 _ (hlt_eb 64 (by decide)) (hne_eb 64 88 (by decide)), rdW_of_mem_eq hm19,
          hfr18 _ (hlt_eb 64 (by decide)) (hne_eb 64 80 (by decide)), rdW_of_mem_eq hm17,
          hfr16 _ (hlt_eb 64 (by decide)) (hne_eb 64 72 (by decide)), rdW_of_mem_eq hm15, hwr14, hx7_13]; rfl
    hpbx := by
      rw [hfr30 _ (hlt_eb 72 (by decide)) (hne_eb 72 120 (by decide)), rdW_of_mem_eq hm29,
          hfr28 _ (hlt_eb 72 (by decide)) (hne_eb 72 112 (by decide)), rdW_of_mem_eq hm27,
          hfr26 _ (hlt_eb 72 (by decide)) (hne_eb 72 104 (by decide)), rdW_of_mem_eq (hm25.trans (hm24.trans hm23)),
          hfr22 _ (hlt_eb 72 (by decide)) (hne_eb 72 96 (by decide)), rdW_of_mem_eq hm21,
          hfr20 _ (hlt_eb 72 (by decide)) (hne_eb 72 88 (by decide)), rdW_of_mem_eq hm19,
          hfr18 _ (hlt_eb 72 (by decide)) (hne_eb 72 80 (by decide)), rdW_of_mem_eq hm17, hwr16, hx7_15]; rfl
    hphi := by
      rw [hfr30 _ (hlt_eb 80 (by decide)) (hne_eb 80 120 (by decide)), rdW_of_mem_eq hm29,
          hfr28 _ (hlt_eb 80 (by decide)) (hne_eb 80 112 (by decide)), rdW_of_mem_eq hm27,
          hfr26 _ (hlt_eb 80 (by decide)) (hne_eb 80 104 (by decide)), rdW_of_mem_eq (hm25.trans (hm24.trans hm23)),
          hfr22 _ (hlt_eb 80 (by decide)) (hne_eb 80 96 (by decide)), rdW_of_mem_eq hm21,
          hfr20 _ (hlt_eb 80 (by decide)) (hne_eb 80 88 (by decide)), rdW_of_mem_eq hm19, hwr18, hx7_17]; rfl
    hpnz := by
      rw [hfr30 _ (hlt_eb 88 (by decide)) (hne_eb 88 120 (by decide)), rdW_of_mem_eq hm29,
          hfr28 _ (hlt_eb 88 (by decide)) (hne_eb 88 112 (by decide)), rdW_of_mem_eq hm27,
          hfr26 _ (hlt_eb 88 (by decide)) (hne_eb 88 104 (by decide)), rdW_of_mem_eq (hm25.trans (hm24.trans hm23)),
          hfr22 _ (hlt_eb 88 (by decide)) (hne_eb 88 96 (by decide)), rdW_of_mem_eq hm21, hwr20, hx7_19]; rfl
    hprem := by
      rw [hfr30 _ (hlt_eb 96 (by decide)) (hne_eb 96 120 (by decide)), rdW_of_mem_eq hm29,
          hfr28 _ (hlt_eb 96 (by decide)) (hne_eb 96 112 (by decide)), rdW_of_mem_eq hm27,
          hfr26 _ (hlt_eb 96 (by decide)) (hne_eb 96 104 (by decide)), rdW_of_mem_eq (hm25.trans (hm24.trans hm23)), hwr22, hx7_21]; rfl
    hpbr := by
      rw [hfr30 _ (hlt_eb 104 (by decide)) (hne_eb 104 120 (by decide)), rdW_of_mem_eq hm29,
          hfr28 _ (hlt_eb 104 (by decide)) (hne_eb 104 112 (by decide)), rdW_of_mem_eq hm27, hwr26, hx7_25]; rfl
    hpr0 := by
      rw [hfr30 _ (hlt_eb 112 (by decide)) (hne_eb 112 120 (by decide)), rdW_of_mem_eq hm29, hwr28, hx7_27]; rfl
    hpsj := by rw [hwr30, hx7_29]; rfl
  }
  have hra30 : rdW s30 (elay.eb + 0) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hfr_tail _ (hlt_eb 0 (by decide)) (hne_lt64 0 (by decide)),
        hfr12 _ (hlt_eb 0 (by decide)) (hne_eb 0 40 (by decide)),
        hfr11 _ (hlt_eb 0 (by decide)) (hne_eb 0 48 (by decide)), rdW_of_mem_eq hm10,
        hfr9 _ (hlt_eb 0 (by decide)) (hne_eb 0 8 (by decide)), hwr8, hr7 .x1, hkeep6 .x1 (by decide) (by decide), hra]
  have ha1 := ((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
    (((GuardedRunsLe.of_exact r7).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9))
  have ha2 := ((((((GuardedRunsLe.of_exact r10).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo
    (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo
    ((((GuardedRunsLe.of_exact r16).thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19))
  have ha3 := ((((((GuardedRunsLe.of_exact r20).thenDo (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo
    (GuardedRunsLe.of_exact r23)).thenDo (GuardedRunsLe.of_exact r24)).thenDo (GuardedRunsLe.of_exact r25)).thenDo
    (((((GuardedRunsLe.of_exact r26).thenDo (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo
      (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30))
  exact ⟨s30, ((ha1.thenDo ha2).thenDo ha3).mono (by omega) (by omega), hpc30, hregs30, hmem30_s, hptrs30, hra30,
    (hkeep30 .x5 (by decide) (by decide)).trans hx5_12, (hkeep30 .x6 (by decide) (by decide)).trans hx6_12⟩

/-- Part 2 (`2115..2129 → 2130`): zeroes `xArr[2*q]`, `bestX[2*q]`, sets `bestX[0] := 1`, zeroes `nzArr[q]`. -/
private theorem run_en128_init_arrs {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b : Nat} {s : State}
    (hq_pos : 0 < b - a) (hq_le : b - a ≤ FP_MAX_Q)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2115))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 elay.eb)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 (b - a)) :
    ∃ sf : State, GuardedRunsLe regions s sf (30 + 30 * (b - a)) (30 + 30 * (b - a)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 2130) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (fun addr => InRange addr elay.xBase elay.remBase) ∧
      (∀ t < b - a, getS sf (elay.bestXAddr t) 2 = if t = 0 then 1 else 0) ∧
      (∀ t < b - a, rdW sf (elay.nzAddr t) = BitVec.ofNat 64 0) := by
  have hq_lt60 : 2 * (b - a) < 2 ^ 60 := by
    have : FP_MAX_Q < 2 ^ 20 := by decide
    omega
  have hlt_h := elay.ehdr_ok.lt_pow64
  have hlt_s := elay.hdr_ok.lt_pow64
  have hord : elay.sb + 256 ≤ elay.eb ∧ elay.eb + 128 = elay.xBase ∧ elay.xBase + 16 * FP_MAX_Q = elay.bestXBase ∧
      elay.bestXBase + 16 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 16 * FP_MAX_Q = elay.nzBase ∧
      elay.nzBase + 8 * FP_MAX_Q = elay.remBase := by
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega
  have hlt_eb : ∀ off < 128, elay.eb + off < 2 ^ 64 := fun off hoff => by omega
  have hlt_s240 : elay.sb + 240 < 2 ^ 64 := by omega
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he6 := elay.ehdr_ok.toRead.word (show 6 < 16 by decide)
  have he8 := elay.ehdr_ok.toRead.word (show 8 < 16 by decide)
  have he9 := elay.ehdr_ok.toRead.word (show 9 < 16 by decide)
  have he11 := elay.ehdr_ok.toRead.word (show 11 < 16 by decide)
  have hbx0w := elay.bestXArr_ok.word (show 0 < 2 * FP_MAX_Q by decide)
  have hx_ok : BufOk regions elay.xBase (2 * (b - a)) true := elay.xArr_ok.sub (off := 0) (n := 2 * (b - a)) (by omega)
  have hbx_ok : BufOk regions elay.bestXBase (2 * (b - a)) true := elay.bestXArr_ok.sub (off := 0) (n := 2 * (b - a)) (by omega)
  have hnz_ok : BufOk regions elay.nzBase (b - a) true := elay.nzArr_ok.sub (off := 0) (n := b - a) (by omega)
  -- 2115..2117: bi_zero(xBase, 2*q)
  obtain ⟨s1, r1, hpc1, hm1, hx10_1, hr1⟩ := step_ld_ex (idx := 2115) (addr := elay.eb + 64) (by decide) hpc dec_2115
    (by rw [hx5, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]) he8.1 he8.2.1 he8.2.2 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx11_2, hr2⟩ := step_slli1_nat_ex (idx := 2116) (by decide) hpc1 dec_2116
    ((hr1 .x6 (by decide)).trans hx6) (by omega) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx1_3, hr3⟩ := step_jal_ex (idx := 2117) (target := lbl_bi_zero) (rd := .x1) (by decide) hpc2 dec_2117
    (pc_jal_bwd (idx := 2117) (off := 2089048) (target := 91) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hregs3 : FPRegs elay.toFPLayout s3 := FPRegs.of_sregs (fun r hmem => by
    have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr3 r hne.1).trans ((hr2 r hne.2.2).trans (hr1 r hne.2.1))) hregs
  obtain ⟨s4, r4, hpc4, hreg4, hmem4, _⟩ := run_bi_zero hx_ok hq_lt60 (by omega) hpc3 hx1_3
    (by rw [hr3 .x10 (by decide), hr2 .x10 (by decide), hx10_1, hptrs.hpx]) ((hr3 .x11 (by decide)).trans hx11_2)
  have hregs4 := fpRegs_of_leaf_init hreg4 hregs3
  have hmem4_s : MemExcept s s4 (fun addr => InRange addr elay.xBase (elay.xBase + 8 * (2 * (b - a)))) :=
    (MemExcept.of_mem_eq (hm3.trans (hm2.trans hm1)) _).trans (MemExcept.of_memOnlyIn_range hmem4)
  -- 2118..2122: bi_zero(bestXBase, 2*q)
  obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_ld_ex (idx := 2118) (addr := elay.sb + 240) (by decide) hpc4 dec_2118
    (by rw [hregs4.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_5v : s5.getReg .x5 = BitVec.ofNat 64 elay.eb := by
    rw [hx5_5, hmem4_s _ (by omega) (by unfold InRange; omega), hptrs.heb]
  obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ := step_ld_ex (idx := 2119) (addr := elay.eb + 72) (by decide) hpc5 dec_2119
    (by rw [hx5_5v, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)]) he9.1 he9.2.1 he9.2.2 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ := step_ld_ex (idx := 2120) (addr := elay.eb + 48) (by decide) hpc6 dec_2120
    (by rw [(hr6 .x5 (by decide)).trans hx5_5v, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) he6.1 he6.2.1 he6.2.2 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx11_8, hr8⟩ := step_slli1_nat_ex (idx := 2121) (by decide) hpc7 dec_2121
    (by rw [hx6_7, rdW_of_mem_eq (hm6.trans hm5), hmem4_s _ (by omega) (by unfold InRange; omega), hptrs.hq]) (by omega) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx1_9, hr9⟩ := step_jal_ex (idx := 2122) (target := lbl_bi_zero) (rd := .x1) (by decide) hpc8 dec_2122
    (pc_jal_bwd (idx := 2122) (off := 2089028) (target := 91) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hregs9 : FPRegs elay.toFPLayout s9 := FPRegs.of_sregs (fun r hmem => by
    have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 := by
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr9 r hne.1).trans ((hr8 r hne.2.2.2.2).trans ((hr7 r hne.2.2.1).trans ((hr6 r hne.2.2.2.1).trans (hr5 r hne.2.1))))) hregs4
  obtain ⟨s10, r10, hpc10, hreg10, hmem10, hbx_z⟩ := run_bi_zero hbx_ok hq_lt60 (by omega) hpc9 hx1_9
    (by rw [hr9 .x10 (by decide), hr8 .x10 (by decide), hr7 .x10 (by decide), hx10_6, rdW_of_mem_eq hm5,
            hmem4_s _ (by omega) (by unfold InRange; omega), hptrs.hpbx]) ((hr9 .x11 (by decide)).trans hx11_8)
  have hregs10 := fpRegs_of_leaf_init hreg10 hregs9
  have hmem10_4 : MemExcept s4 s10 (fun addr => InRange addr elay.bestXBase (elay.bestXBase + 8 * (2 * (b - a)))) :=
    (MemExcept.of_mem_eq (hm9.trans (hm8.trans (hm7.trans (hm6.trans hm5)))) _).trans (MemExcept.of_memOnlyIn_range hmem10)
  have hmem10_s : MemExcept s s10 (fun addr => InRange addr elay.xBase elay.hiBase) :=
    (hmem4_s.mono fun _ h => by unfold InRange at h ⊢; omega).trans (hmem10_4.mono fun _ h => by unfold InRange at h ⊢; omega)
  -- 2123..2129: bestX[0] := 1; bi_zero(nzBase, q)
  obtain ⟨s11, r11, hpc11, hm11, hx5_11, hr11⟩ := step_ld_ex (idx := 2123) (addr := elay.sb + 240) (by decide) hpc10 dec_2123
    (by rw [hregs10.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_11v : s11.getReg .x5 = BitVec.ofNat 64 elay.eb := by
    rw [hx5_11, hmem10_s _ (by omega) (by unfold InRange; omega), hptrs.heb]
  obtain ⟨s12, r12, hpc12, hm12, hx7_12, hr12⟩ := step_ld_ex (idx := 2124) (addr := elay.eb + 72) (by decide) hpc11 dec_2124
    (by rw [hx5_11v, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)]) he9.1 he9.2.1 he9.2.2 (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx28_13, hr13⟩ := step_li_nat_ex (idx := 2125) (rd := .x28) (rd_nat := 1) (by decide) hpc12 dec_2125 (by decide) (by decide) (by decide)
  obtain ⟨s14, r14, hpc14, hwr14, hfr14, hr14⟩ := step_sd_ex (idx := 2126) (addr := elay.bestXBase) (by decide) hpc13 dec_2126
    (by rw [hr13 .x7 (by decide), hx7_12, rdW_of_mem_eq hm11, hmem10_s _ (by omega) (by unfold InRange; omega), hptrs.hpbx, sext12_zero, BitVec.add_zero])
    hbx0w.1 hbx0w.2.1 hbx0w.2.2
  have hx5_14 : s14.getReg .x5 = BitVec.ofNat 64 elay.eb :=
    (hr14 .x5).trans ((hr13 .x5 (by decide)).trans ((hr12 .x5 (by decide)).trans hx5_11v))
  have hmem14_10 : MemExcept s10 s14 (fun addr => addr = elay.bestXBase) := fun addr ha hne => by
    rw [hfr14 addr ha hne, rdW_of_mem_eq (hm13.trans (hm12.trans hm11))]
  obtain ⟨s15, r15, hpc15, hm15, hx10_15, hr15⟩ := step_ld_ex (idx := 2127) (addr := elay.eb + 88) (by decide) hpc14 dec_2127
    (by rw [hx5_14, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)]) he11.1 he11.2.1 he11.2.2 (by decide)
  obtain ⟨s16, r16, hpc16, hm16, hx11_16, hr16⟩ := step_ld_ex (idx := 2128) (addr := elay.eb + 48) (by decide) hpc15 dec_2128
    (by rw [(hr15 .x5 (by decide)).trans hx5_14, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) he6.1 he6.2.1 he6.2.2 (by decide)
  obtain ⟨s17, r17, hpc17, hm17, hx1_17, hr17⟩ := step_jal_ex (idx := 2129) (target := lbl_bi_zero) (rd := .x1) (by decide) hpc16 dec_2129
    (pc_jal_bwd (idx := 2129) (off := 2089000) (target := 91) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hregs17 : FPRegs elay.toFPLayout s17 := FPRegs.of_sregs (fun r hmem => by
    have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x28 := by
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr17 r hne.1).trans ((hr16 r hne.2.2.2.2.1).trans ((hr15 r hne.2.2.2.1).trans ((hr14 r).trans
      ((hr13 r hne.2.2.2.2.2).trans ((hr12 r hne.2.2.1).trans (hr11 r hne.2.1))))))) hregs10
  obtain ⟨s18, r18, hpc18, hreg18, hmem18, hnz_z⟩ := run_bi_zero hnz_ok (by omega) (by omega) hpc17 hx1_17
    (by rw [hr17 .x10 (by decide), hr16 .x10 (by decide), hx10_15, hmem14_10 _ (by omega) (by omega),
            hmem10_s _ (by omega) (by unfold InRange; omega), hptrs.hpnz])
    (by rw [hr17 .x11 (by decide), hx11_16, rdW_of_mem_eq hm15, hmem14_10 _ (by omega) (by omega),
            hmem10_s _ (by omega) (by unfold InRange; omega), hptrs.hq])
  have hmem18_14 : MemExcept s14 s18 (fun addr => InRange addr elay.nzBase (elay.nzBase + 8 * (b - a))) :=
    (MemExcept.of_mem_eq (hm17.trans (hm16.trans hm15)) _).trans (MemExcept.of_memOnlyIn_range hmem18)
  have hmem18_s : MemExcept s s18 (fun addr => InRange addr elay.xBase elay.remBase) :=
    ((hmem10_s.mono fun _ h => by unfold InRange at h ⊢; omega).trans
      (hmem14_10.mono fun a ha => by subst ha; unfold InRange; omega)).trans
      (hmem18_14.mono fun _ h => by unfold InRange at h ⊢; omega)
  have hbx_rd : ∀ w < 2 * (b - a), rdW s10 (elay.bestXBase + 8 * w) = 0#64 := fun w hw => by
    have h0 : getU s10 elay.bestXBase (2 * (b - a)) = getU s10 elay.bestXBase (2 * (b - a)) := rfl
    have h1 := getU_eq_zero_iff (s := s10) (ptr := elay.bestXBase) (L := 2 * (b - a))
    have h2 : ∀ j < 2 * (b - a), (rdW s10 (elay.bestXBase + 8 * j)).toNat = 0 := by
      have hzero : ∀ L p, getU s10 p L = 0 → ∀ j < L, (rdW s10 (p + 8 * j)).toNat = 0 := by
        intro L; induction L with
        | zero => intro p _ j hj; omega
        | succ m ihm =>
          intro p hU j hj
          have hsp := getU_split s10 p 1 m
          rw [show 1 + m = m + 1 by omega] at hsp
          have hu1 : getU s10 p 1 = (rdW s10 p).toNat := by simp [getU]
          rw [hu1, hU] at hsp
          have h0_0 : (rdW s10 p).toNat = 0 := Nat.eq_zero_of_add_eq_zero_right hsp.symm
          have hm_0 : getU s10 (p + 8) m = 0 :=
            (Nat.mul_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_left hsp.symm)).resolve_left (by decide)
          cases j with
          | zero => simpa using h0_0
          | succ j' => simpa [show p + 8 + 8 * j' = p + 8 * (j' + 1) by ring] using ihm (p + 8) hm_0 j' (by omega)
      exact hzero (2 * (b - a)) elay.bestXBase hbx_z
    exact BitVec.eq_of_toNat_eq (by simpa using h2 w hw)
  have hnz_rd : ∀ t < b - a, rdW s18 (elay.nzAddr t) = BitVec.ofNat 64 0 := fun t ht => by
    have hzero : ∀ L p, getU s18 p L = 0 → ∀ j < L, (rdW s18 (p + 8 * j)).toNat = 0 := by
      intro L; induction L with
      | zero => intro p _ j hj; omega
      | succ m ihm =>
        intro p hU j hj
        have hsp := getU_split s18 p 1 m
        rw [show 1 + m = m + 1 by omega] at hsp
        have hu1 : getU s18 p 1 = (rdW s18 p).toNat := by simp [getU]
        rw [hu1, hU] at hsp
        have h0_0 : (rdW s18 p).toNat = 0 := Nat.eq_zero_of_add_eq_zero_right hsp.symm
        have hm_0 : getU s18 (p + 8) m = 0 :=
          (Nat.mul_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_left hsp.symm)).resolve_left (by decide)
        cases j with
        | zero => simpa using h0_0
        | succ j' => simpa [show p + 8 + 8 * j' = p + 8 * (j' + 1) by ring] using ihm (p + 8) hm_0 j' (by omega)
    exact BitVec.eq_of_toNat_eq (by simpa [EnumLayout.nzAddr] using hzero (b - a) elay.nzBase hnz_z t ht)
  have hbx_final : ∀ t < b - a, getS s18 (elay.bestXAddr t) 2 = if t = 0 then 1 else 0 := fun t ht => by
    have hlt_b := (elay.bestXAddr_ok (r := t) (by omega)).lt_pow64
    have h1 : rdW s18 (elay.bestXAddr t) = rdW s14 (elay.bestXAddr t) :=
      hmem18_14 _ (by omega) (by unfold InRange EnumLayout.bestXAddr; omega)
    have h2 : rdW s18 (elay.bestXAddr t + 8) = rdW s14 (elay.bestXAddr t + 8) :=
      hmem18_14 _ (by omega) (by unfold InRange EnumLayout.bestXAddr; omega)
    rw [getS2_eq_hi_lo, h1, h2]
    by_cases ht0 : t = 0
    · subst ht0
      have hw0 : rdW s14 (elay.bestXAddr 0) = BitVec.ofNat 64 1 := by
        simp only [EnumLayout.bestXAddr, mul_zero, add_zero]; rw [hwr14, hx28_13]
      have hw1 : rdW s14 (elay.bestXAddr 0 + 8) = 0#64 := by
        rw [hmem14_10 _ (by omega) (by simp [EnumLayout.bestXAddr])]
        simpa [EnumLayout.bestXAddr] using hbx_rd 1 (by omega)
      rw [hw0, hw1]; decide
    · have hw0 : rdW s14 (elay.bestXAddr t) = 0#64 := by
        rw [hmem14_10 _ (by omega) (by simp [EnumLayout.bestXAddr]; omega)]
        simpa [EnumLayout.bestXAddr, show 16 * t = 8 * (2 * t) by ring] using hbx_rd (2 * t) (by omega)
      have hw1 : rdW s14 (elay.bestXAddr t + 8) = 0#64 := by
        rw [hmem14_10 _ (by omega) (by simp [EnumLayout.bestXAddr]; omega)]
        simpa [EnumLayout.bestXAddr, show elay.bestXBase + 16 * t + 8 = elay.bestXBase + 8 * (2 * t + 1) by ring] using hbx_rd (2 * t + 1) (by omega)
      rw [hw0, hw1, ite_eq_right_iff.mpr (fun h => absurd h ht0)]; decide
  have hr_a := (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo r4
  have hr_b := (((((GuardedRunsLe.of_exact r5).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo
    (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo r10
  have hr_c := (((((((GuardedRunsLe.of_exact r11).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo
    (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo
    (GuardedRunsLe.of_exact r17)).thenDo r18
  exact ⟨s18, ((hr_a.thenDo hr_b).thenDo hr_c).mono (by omega) (by omega), hpc18, fpRegs_of_leaf_init hreg18 hregs17,
    hmem18_s, hbx_final, hnz_rd⟩

/-- Opaque-to-`omega` alias for `2 ^ (64 * FP_L_W - 1)` so `omega` never expands a 6015-bit literal. -/
private def fpBoundWInit : Int := 2 ^ (64 * FP_L_W - 1)

private theorem fpBoundWInit_pos : (0 : Int) < fpBoundWInit := by
  unfold fpBoundWInit; positivity

private theorem fpBoundWInit_eq : fpBoundWInit = 2 ^ (64 * FP_L_W - 1) := rfl

private theorem div1000_unique {a g : Int} (hlo : 1000 * g ≤ a) (hhi : a < 1000 * (g + 1)) :
    g = a / 1000 := by
  have hm := Int.mul_ediv_add_emod a 1000
  have hnn : (0 : Int) ≤ a % 1000 := Int.emod_nonneg a (by decide)
  have hlt : a % 1000 < 1000 := Int.emod_lt_of_pos a (by decide)
  have h1 : g - a / 1000 ≤ 0 := by
    by_contra h; push Not at h
    have : (1 : Int) ≤ g - a / 1000 := h
    linarith only [this, hlo, hm, hlt]
  have h2 : a / 1000 - g ≤ 0 := by
    by_contra h; push Not at h
    have : (1 : Int) ≤ a / 1000 - g := h
    linarith only [this, hhi, hm, hnn]
  linarith only [h1, h2]

private theorem div1000_bounds {Da : Int} (hpos : 0 < Da) (hmul : 1001 * Da < fpBoundWInit) :
    0 ≤ (1001 * Da) / 1000 ∧ (1001 * Da) / 1000 + 1 < fpBoundWInit := by
  have hnn : (0 : Int) ≤ (1001 * Da) / 1000 := Int.ediv_nonneg (by linarith only [hpos]) (by norm_num)
  have hm := Int.mul_ediv_add_emod (1001 * Da) 1000
  have hrm : (0 : Int) ≤ (1001 * Da) % 1000 := Int.emod_nonneg (1001 * Da) (by decide)
  refine ⟨hnn, ?_⟩
  linarith only [hpos, hmul, hm, hrm, hnn]

private theorem neg_pow_add_one_lt {Da B : Int} (hDa : 0 < Da) (hB : 0 < B) :
    -B + 1 < 1001 * Da := by linarith

/-- Part 3 (`2130..2181 → 2182`): computes `rem0 = bestRem = rem[q] = fpRem0 (D a)` and sets `cur_r = q - 1`. -/
private theorem run_en128_init_rem0 {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b : Nat} {Da : Int} {s : State}
    (hq_pos : 0 < b - a) (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q)
    (hDa_pos : 0 < Da) (hDa_mul : 1001 * Da < fpBoundWInit)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2130))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (htone : getS s (elay.slot 20) FP_L_W = 1)
    (hDa_mem : getS s (elay.dAddr a) FP_L_W = Da) :
    ∃ sf : State, GuardedRunsLe regions s sf
        (110 + (3 + 6 * (2 * FP_L_W)) + (4 + 15 * FP_L_W) + (5 + 6 * FP_L_W) +
          (175 + 170 * FP_L_W + 128 * FP_L_W * (76 + 40 * FP_L_W)) + (4 + 15 * FP_L_W) + 2 * (3 + 8 * FP_L_W))
        (110 + (3 + 6 * (2 * FP_L_W)) + (4 + 15 * FP_L_W) + (5 + 6 * FP_L_W) +
          (175 + 170 * FP_L_W + 128 * FP_L_W * (76 + 40 * FP_L_W)) + (4 + 15 * FP_L_W) + 2 * (3 + 8 * FP_L_W)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_fresh) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (fun addr => EnumScratchMod elay addr ∨ addr = elay.eb + 24 ∨
        InRange addr (elay.remAddr (b - a)) (elay.remAddr (b - a) + 8 * FP_L_W) ∨
        InRange addr elay.bestRemAddr elay.sjBase) ∧
      getS sf elay.rem0Addr FP_L_W = fpRem0 Da ∧
      getS sf elay.bestRemAddr FP_L_W = fpRem0 Da ∧
      getS sf (elay.remAddr (b - a)) FP_L_W = fpRem0 Da ∧
      rdW sf (elay.eb + 24) = BitVec.ofNat 64 (b - a - 1) := by
  have hlt_h := elay.ehdr_ok.lt_pow64
  have hlt_s := elay.hdr_ok.lt_pow64
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hge_d : elay.slot 20 + 8 * FP_L_W ≤ elay.dAddr a := by
    simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hlt_eb : ∀ off < 128, elay.eb + off < 2 ^ 64 := fun off hoff => by omega
  have hlt_s240 : elay.sb + 240 < 2 ^ 64 := by omega
  have hord_e : elay.sb + 256 ≤ elay.eb ∧ elay.eb + 128 ≤ elay.remBase ∧
      elay.remBase + (b - a) * (8 * FP_L_W) + 8 * FP_L_W ≤ elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr ∧ elay.rem0Addr + 8 * FP_L_W = elay.sjBase := by
    refine ⟨?_, ?_, ?_, rfl, rfl⟩
    · simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
        FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega
    · simp only [EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega
    · simp only [EnumLayout.bestRemAddr]
      have := Nat.mul_le_mul_right (8 * FP_L_W) hq_le
      rw [Nat.add_mul, Nat.one_mul]; omega
  have hs240_lt_rem : elay.sb + 240 < elay.remBase := by omega
  have heb_lt_rem : ∀ off < 128, elay.eb + off < elay.remBase := fun off hoff => by omega
  have hnot_r0 : ∀ addr, addr < elay.remBase → ¬ InRange addr elay.rem0Addr (elay.rem0Addr + 8 * FP_L_W) := fun addr h h2 => by
    unfold InRange at h2; omega
  have hnot_br : ∀ addr, addr < elay.remBase → ¬ InRange addr elay.bestRemAddr (elay.bestRemAddr + 8 * FP_L_W) := fun addr h h2 => by
    unfold InRange at h2; omega
  have hnot_rq : ∀ addr, addr < elay.remBase → ¬ InRange addr (elay.remAddr (b - a)) (elay.remAddr (b - a) + 8 * FP_L_W) := fun addr h h2 => by
    unfold InRange EnumLayout.remAddr at h2; omega
  have hdisj_eb_scr : ∀ off < 128, ¬ EnumScratchMod elay (elay.eb + off) := fun off hoff h => by
    unfold EnumScratchMod InRange at h; simp only [FPLayout.slot, FPLayout.tb] at h hge_eb; rcases h with h|h|h|h <;> omega
  have hdisj_s240_scr : ¬ EnumScratchMod elay (elay.sb + 240) := fun h => by
    unfold EnumScratchMod InRange at h; simp only [FPLayout.slot, FPLayout.tb] at h; rcases h with h|h|h|h <;> omega
  have hda_ok := elay.dAddr_ok (j := a) (by omega)
  have hs0_2 := elay.slot_ok (idx := 0) (w := 2) (by decide)
  have hs0_1 : BufOk regions (elay.slot 0) FP_L_W true := by simpa using elay.slot_ok (idx := 0) (w := 1) (by decide)
  have hs4_2 := elay.slot_ok (idx := 4) (w := 2) (by decide)
  have hs4_1 : BufOk regions (elay.slot 4) FP_L_W true := by simpa using elay.slot_ok (idx := 4) (w := 1) (by decide)
  have hs6_ok : BufOk regions (elay.tb + 6 * (8 * FP_L_W)) (FP_L_W + 1) true :=
    (elay.slot_ok (idx := 6) (w := 2) (by decide)).sub (off := 0) (n := FP_L_W + 1) (by decide)
  have hs11_ok : BufOk regions (elay.tb + 11 * (8 * FP_L_W)) (2 * FP_L_W) true :=
    elay.slot_ok (idx := 11) (w := 2) (by decide)
  have hs15_1 : BufOk regions (elay.slot 15) FP_L_W true := by simpa using elay.slot_ok (idx := 15) (w := 1) (by decide)
  have hs20_1 : BufOk regions (elay.slot 20) FP_L_W true := by simpa using elay.slot_ok (idx := 20) (w := 1) (by decide)
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he1 := elay.ehdr_ok.toRead.word (show 1 < 16 by decide)
  have he3w := elay.ehdr_ok.word (show 3 < 16 by decide)
  have he6 := elay.ehdr_ok.toRead.word (show 6 < 16 by decide)
  have he12 := elay.ehdr_ok.toRead.word (show 12 < 16 by decide)
  have he13 := elay.ehdr_ok.toRead.word (show 13 < 16 by decide)
  have he14 := elay.ehdr_ok.toRead.word (show 14 < 16 by decide)
  -- 2130..2132: bi_zero(slot 0, 2*L_W)
  obtain ⟨s1, r1, hpc1, hm1, hx10_1, hr1⟩ := step_addi_nat_ex (idx := 2130) (rd := .x10) (off := 0) (by decide) hpc dec_2130 hregs.hx22 (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx10_1
  obtain ⟨s2, r2, hpc2, hm2, hx11_2, hr2⟩ := step_slli1_nat_ex (idx := 2131) (by decide) hpc1 dec_2131 ((hr1 .x9 (by decide)).trans hregs.hx9) (by decide) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx1_3, hr3⟩ := step_jal_ex (idx := 2132) (target := lbl_bi_zero) (rd := .x1) (by decide) hpc2 dec_2132
    (pc_jal_bwd (idx := 2132) (off := 2088988) (target := 91) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hregs3 : FPRegs elay.toFPLayout s3 := FPRegs.of_sregs (fun r hmem => by
    have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr3 r hne.1).trans ((hr2 r hne.2.2).trans (hr1 r hne.2.1))) hregs
  obtain ⟨s4, r4, hpc4, hreg4, hmem4, hz0_4⟩ := run_bi_zero hs0_2 (by decide) (by decide) hpc3 hx1_3
    (by rw [hr3 .x10 (by decide), hr2 .x10 (by decide), hx10_1]; rfl) ((hr3 .x11 (by decide)).trans hx11_2)
  have hregs4 := fpRegs_of_leaf_init hreg4 hregs3
  have hmem4_s : MemExcept s s4 (EnumScratchMod elay) :=
    (MemExcept.of_mem_eq (hm3.trans (hm2.trans hm1)) _).trans ((MemExcept.of_memOnlyIn_range hmem4).mono fun addr h =>
      Or.inr (Or.inr (Or.inr (by unfold InRange at h ⊢; simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega))))
  -- 2133..2140: bi_mul_small(slot 0, dAddr a, 1001, L_W)
  obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_ld_ex (idx := 2133) (addr := elay.sb + 240) (by decide) hpc4 dec_2133
    (by rw [hregs4.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ := step_ld_ex (idx := 2134) (addr := elay.eb + 8) (by decide) hpc5 dec_2134
    (by rw [hx5_5, hmem4_s _ (by omega) hdisj_s240_scr, hptrs.heb, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) he1.1 he1.2.1 he1.2.2 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ := step_mul_nat_ex (idx := 2135) (by decide) hpc6 dec_2135
    (by rw [hx6_6, rdW_of_mem_eq hm5, hmem4_s _ (by omega) (hdisj_eb_scr 8 (by decide)), hptrs.ha])
    ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans hregs4.hx18)) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx11_8, hr8⟩ := step_add_nat_ex (idx := 2136) (by decide) hpc7 dec_2136
    ((hr7 .x23 (by decide)).trans ((hr6 .x23 (by decide)).trans ((hr5 .x23 (by decide)).trans hregs4.hx23))) hx6_7 (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx10_9, hr9⟩ := step_addi_nat_ex (idx := 2137) (rd := .x10) (off := 0) (by decide) hpc8 dec_2137
    ((hr8 .x22 (by decide)).trans ((hr7 .x22 (by decide)).trans ((hr6 .x22 (by decide)).trans ((hr5 .x22 (by decide)).trans hregs4.hx22)))) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx10_9
  obtain ⟨s10, r10, hpc10, hm10, hx12_10, hr10⟩ := step_li_nat_ex (idx := 2138) (rd := .x12) (rd_nat := 1001) (by decide) hpc9 dec_2138 (by decide) (by decide) (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx13_11, hr11⟩ := step_addi_nat_ex (idx := 2139) (rd := .x13) (off := 0) (by decide) hpc10 dec_2139
    ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans hregs4.hx9)))))) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx13_11
  obtain ⟨s12, r12, hpc12, hm12, hx1_12, hr12⟩ := step_jal_ex (idx := 2140) (target := lbl_bi_mul_small) (rd := .x1) (by decide) hpc11 dec_2140
    (pc_jal_bwd (idx := 2140) (off := 2091620) (target := 757) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm12_4 : s12.mem = s4.mem := hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans hm5))))))
  have hregs12 : FPRegs elay.toFPLayout s12 := FPRegs.of_sregs (fun r hmem => by
    have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr12 r hne.1).trans ((hr11 r hne.2.2.2.2.2.2).trans ((hr10 r hne.2.2.2.2.2.1).trans ((hr9 r hne.2.2.2.1).trans
      ((hr8 r hne.2.2.2.2.1).trans ((hr7 r hne.2.2.1).trans ((hr6 r hne.2.2.1).trans (hr5 r hne.2.1)))))))) hregs4
  obtain ⟨s13, r13, hpc13, hreg13, hmem13, hmul13⟩ := run_bi_mul_small hs0_1 hda_ok.toRead
    (Or.inr (Or.inl (by simp only [FPLayout.slot] at hge_d ⊢; omega))) (by decide) (by omega) hpc12 hx1_12
    (by rw [hr12 .x10 (by decide), hr11 .x10 (by decide), hr10 .x10 (by decide), hx10_9]; rfl)
    (by rw [hr12 .x11 (by decide), hr11 .x11 (by decide), hr10 .x11 (by decide), hr9 .x11 (by decide), hx11_8]; rfl)
    ((hr12 .x12 (by decide)).trans ((hr11 .x12 (by decide)).trans hx12_10)) ((hr12 .x13 (by decide)).trans hx13_11)
  have hDa_12 : getS s12 (elay.dAddr a) FP_L_W = Da := by
    rw [getS_of_mem_eq hm12_4, hmem4_s.getS_eq hda_ok.lt_pow64 (fun w hw h => by
      unfold EnumScratchMod InRange at h; simp only [FPLayout.slot, FPLayout.tb] at h hge_d; rcases h with h|h|h|h <;> omega), hDa_mem]
  have hs0_13_2W : getS s13 (elay.slot 0) (2 * FP_L_W) = 1001 * Da := by
    have hsp := getU_split s13 (elay.slot 0) FP_L_W FP_L_W
    rw [show FP_L_W + FP_L_W = 2 * FP_L_W by omega] at hsp
    have hhi0 : getU s13 (elay.slot 0 + 8 * FP_L_W) FP_L_W = 0 := by
      have hsp4 := getU_split s4 (elay.slot 0) FP_L_W FP_L_W
      rw [show FP_L_W + FP_L_W = 2 * FP_L_W by omega, hz0_4] at hsp4
      have hhi4 : getU s4 (elay.slot 0 + 8 * FP_L_W) FP_L_W = 0 := by
        have hmul0 : 2 ^ (64 * FP_L_W) * getU s4 (elay.slot 0 + 8 * FP_L_W) FP_L_W = 0 :=
          Nat.eq_zero_of_add_eq_zero_left hsp4.symm
        exact (Nat.mul_eq_zero.mp hmul0).resolve_left (by positivity)
      have heq : getU s13 (elay.slot 0 + 8 * FP_L_W) FP_L_W = getU s4 (elay.slot 0 + 8 * FP_L_W) FP_L_W :=
        getU_congr fun j hj => by
          rw [hmem13 _ (by have := hs0_2.lt_pow64; omega) (Or.inr (by omega)), rdW_of_mem_eq hm12_4]
      rw [heq, hhi4]
    have hlo_eq : getS s13 (elay.slot 0) FP_L_W = 1001 * Da := by
      have hm_int : ((BitVec.ofNat 64 1001).toNat : Int) = 1001 := by decide
      have hbw_pos := fpBoundWInit_pos
      have hcomm : Da * 1001 = 1001 * Da := by ring
      have h1 := getS_mul_small_eq (s := s12) (s' := s13) (dst := elay.slot 0) (pa := elay.dAddr a) (L := FP_L_W) (m := BitVec.ofNat 64 1001)
        (by decide) hmul13
        (by rw [hDa_12, hm_int, ← fpBoundWInit_eq]; linarith only [hcomm, hDa_pos, hbw_pos])
        (by rw [hDa_12, hm_int, ← fpBoundWInit_eq]; linarith only [hcomm, hDa_mul])
      rw [h1, hDa_12, hm_int]; ring
    have hlo_U : (getU s13 (elay.slot 0) FP_L_W : Int) = 1001 * Da := by
      unfold getS at hlo_eq; dsimp only at hlo_eq
      split_ifs at hlo_eq with h
      · exact hlo_eq
      · have hltI : (getU s13 (elay.slot 0) FP_L_W : Int) < (2 : Int) ^ (64 * FP_L_W) :=
          by exact_mod_cast getU_lt_pow64 s13 (elay.slot 0) FP_L_W
        push_cast at hlo_eq; linarith only [hlo_eq, hltI, hDa_pos]
    have hU2 : (getU s13 (elay.slot 0) (2 * FP_L_W) : Int) = 1001 * Da := by
      rw [hsp, hhi0, mul_zero, add_zero]; exact hlo_U
    unfold getS; dsimp only
    have hlt2 : getU s13 (elay.slot 0) (2 * FP_L_W) < 2 ^ (64 * (2 * FP_L_W) - 1) := by
      have hle : fpBoundWInit ≤ (2 : Int) ^ (64 * (2 * FP_L_W) - 1) := by
        rw [fpBoundWInit_eq]; exact pow_le_pow_right₀ (by norm_num) (by decide)
      have hltI : (getU s13 (elay.slot 0) (2 * FP_L_W) : Int) < (2 : Int) ^ (64 * (2 * FP_L_W) - 1) := by
        linarith only [hU2, hDa_mul, hle]
      exact_mod_cast hltI
    rw [ite_eq_left hlt2]; exact hU2
  have hregs13 := fpRegs_of_leaf_init hreg13 hregs12
  have hmem13_s : MemExcept s s13 (EnumScratchMod elay) :=
    (hmem4_s.trans (MemExcept.of_mem_eq hm12_4 _)).trans ((MemExcept.of_memOnlyIn_range hmem13).mono fun addr h =>
      Or.inr (Or.inr (Or.inr (by unfold InRange at h ⊢; simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega))))
  -- 2141..2154: bi_set_i64(slot 15, 1000, L_W); bi_fdiv_pos(slot 4, slot 0, slot 15)
  obtain ⟨s14, r14, hpc14, hm14, hx10_14, hr14⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2141) (slot := 15) (rd := .x10)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc13 hregs13.hx18 hregs13.hx22 dec_2141 dec_2142 dec_2143
  obtain ⟨s15, r15, hpc15, hm15, hx11_15, hr15⟩ := step_li_nat_ex (idx := 2144) (rd := .x11) (rd_nat := 1000) (by decide) hpc14 dec_2144 (by decide) (by decide) (by decide)
  obtain ⟨s16, r16, hpc16, hm16, hx12_16, hr16⟩ := step_addi_nat_ex (idx := 2145) (rd := .x12) (off := 0) (by decide) hpc15 dec_2145
    ((hr15 .x9 (by decide)).trans ((hr14 .x9 (by decide)).trans hregs13.hx9)) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx12_16
  obtain ⟨s17, r17, hpc17, hm17, hx1_17, hr17⟩ := step_jal_ex (idx := 2146) (target := lbl_bi_set_i64) (rd := .x1) (by decide) hpc16 dec_2146
    (pc_jal_bwd (idx := 2146) (off := 2089004) (target := 109) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hregs17 : FPRegs elay.toFPLayout s17 := FPRegs.of_sregs (fun r hmem => by
    have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr17 r hne.1).trans ((hr16 r hne.2.2.2).trans ((hr15 r hne.2.2.1).trans (hr14 r hne.2.1)))) hregs13
  obtain ⟨s18, r18, hpc18, hreg18, hmem18, hs15_18⟩ := run_bi_set_i64 hs15_1 (by decide) (by decide) (by omega) hpc17 hx1_17
    ((hr17 .x10 (by decide)).trans ((hr16 .x10 (by decide)).trans ((hr15 .x10 (by decide)).trans hx10_14)))
    ((hr17 .x11 (by decide)).trans ((hr16 .x11 (by decide)).trans hx11_15)) ((hr17 .x12 (by decide)).trans hx12_16)
  have hregs18 := fpRegs_of_leaf_init hreg18 hregs17
  have hmem18_13 : MemExcept s13 s18 (fun addr => InRange addr (elay.slot 15) (elay.slot 15 + 8 * FP_L_W)) :=
    (MemExcept.of_mem_eq (hm17.trans (hm16.trans (hm15.trans hm14))) _).trans (MemExcept.of_memOnlyIn_range hmem18)
  obtain ⟨s19, r19, hpc19, hm19, hx10_19, hr19⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2147) (slot := 4) (rd := .x10)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc18 hregs18.hx18 hregs18.hx22 dec_2147 dec_2148 dec_2149
  obtain ⟨s20, r20, hpc20, hm20, hx11_20, hr20⟩ := step_addi_nat_ex (idx := 2150) (rd := .x11) (off := 0) (by decide) hpc19 dec_2150
    ((hr19 .x22 (by decide)).trans hregs18.hx22) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx11_20
  obtain ⟨s21, r21, hpc21, hm21, hx12_21, hr21⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2151) (slot := 15) (rd := .x12)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc20
    ((hr20 .x18 (by decide)).trans ((hr19 .x18 (by decide)).trans hregs18.hx18))
    ((hr20 .x22 (by decide)).trans ((hr19 .x22 (by decide)).trans hregs18.hx22)) dec_2151 dec_2152 dec_2153
  obtain ⟨s22, r22, hpc22, hm22, hx1_22, hr22⟩ := step_jal_ex (idx := 2154) (target := lbl_bi_fdiv_pos) (rd := .x1) (by decide) hpc21 dec_2154
    (pc_jal_bwd (idx := 2154) (off := 2090580) (target := 511) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm22_18 : s22.mem = s18.mem := hm22.trans (hm21.trans (hm20.trans hm19))
  have hregs22 : FPRegs elay.toFPLayout s22 := FPRegs.of_sregs (fun r hmem => by
    have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr22 r hne.1).trans ((hr21 r hne.2.2.2).trans ((hr20 r hne.2.2.1).trans (hr19 r hne.2.1)))) hregs18
  have hs0_22 : getS s22 (elay.slot 0) (2 * FP_L_W) = 1001 * Da := by
    rw [getS_of_mem_eq hm22_18, hmem18_13.getS_eq hs0_2.lt_pow64 (fun w hw h => by
      unfold InRange at h; simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at h hw; omega), hs0_13_2W]
  have hs15_22 : getS s22 (elay.slot 15) FP_L_W = 1000 := by
    rw [getS_of_mem_eq hm22_18, hs15_18]; decide
  obtain ⟨s23, r23, hpc23, hreg23, hmem23, hlo23, hhi23⟩ := run_bi_fdiv_pos hs4_2 hs0_2.toRead hs15_1.toRead hs6_ok hs11_ok elay.hdr_ok
    (by decide) (by decide) (by decide)
    (Or.inl (by simp [FPLayout.slot, FP_L_W])) (Or.inr (by simp [FPLayout.slot, FP_L_W])) (Or.inl (by simp [FPLayout.slot, FP_L_W]))
    (Or.inr (by simp [FPLayout.slot, FP_L_W])) (Or.inl (by simp [FPLayout.slot, FP_L_W]))
    (Or.inr (by simp [FPLayout.slot, FP_L_W])) (Or.inr (by simp [FP_L_W])) (Or.inr (by simp [FPLayout.slot, FP_L_W])) (Or.inl (by simp [FPLayout.slot, FP_L_W]))
    (Or.inr (by simp [FPLayout.slot, FPLayout.tb])) (Or.inr (by simp [FPLayout.tb])) (Or.inr (by simp [FPLayout.slot, FPLayout.tb]))
    (Or.inr (by simp [FPLayout.slot, FPLayout.tb])) (Or.inr (by simp [FPLayout.tb]))
    (by rw [hs15_22]; decide) (by rw [hs0_22]; exact neg_pow_add_one_lt hDa_pos (by positivity))
    hpc22 hx1_22 ((hr22 .x10 (by decide)).trans ((hr21 .x10 (by decide)).trans ((hr20 .x10 (by decide)).trans hx10_19)))
    (by rw [hr22 .x11 (by decide), hr21 .x11 (by decide), hx11_20]; rfl)
    ((hr22 .x12 (by decide)).trans hx12_21) hregs22.hx9 hregs22.hx18 hregs22.hx21 hregs22.hx22
  have hq_23_2W : getS s23 (elay.slot 4) (2 * FP_L_W) = (1001 * Da) / 1000 := by
    rw [hs0_22, hs15_22] at hlo23 hhi23
    exact div1000_unique hlo23 hhi23
  have hdiv_b := div1000_bounds hDa_pos hDa_mul
  have hbw_pos := fpBoundWInit_pos
  have hq_23_W : getS s23 (elay.slot 4) FP_L_W = (1001 * Da) / 1000 := by
    have := getS_trunc_eq (s := s23) (s' := s23) (dst := elay.slot 4) (src := elay.slot 4)
      (Ls := 2 * FP_L_W) (Ld := FP_L_W) (by decide) (by decide) (fun _ _ => rfl)
      (by rw [hq_23_2W, ← fpBoundWInit_eq]; linarith only [hdiv_b.1, hbw_pos])
      (by rw [hq_23_2W, ← fpBoundWInit_eq]; linarith only [hdiv_b.2])
    rwa [hq_23_2W] at this
  have hregs23 := fpRegs_of_cs_init (fun r hr _ => hreg23 r hr) hregs22
  have hmem23_s : MemExcept s s23 (EnumScratchMod elay) :=
    ((hmem13_s.trans (hmem18_13.mono fun addr h => Or.inr (Or.inr (Or.inr (by unfold InRange at h ⊢; simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega))))).trans
      (MemExcept.of_mem_eq hm22_18 _)).trans (hmem23.mono fun _ h => cdivMod_to_enumScratch128 elay h)
  -- 2155..2164: bi_add(rem0Addr, slot 4, T_ONE, L_W)
  obtain ⟨s24, r24, hpc24, hm24, hx5_24, hr24⟩ := step_ld_ex (idx := 2155) (addr := elay.sb + 240) (by decide) hpc23 dec_2155
    (by rw [hregs23.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  obtain ⟨s25, r25, hpc25, hm25, hx10_25, hr25⟩ := step_ld_ex (idx := 2156) (addr := elay.eb + 112) (by decide) hpc24 dec_2156
    (by rw [hx5_24, hmem23_s _ hlt_s240 hdisj_s240_scr, hptrs.heb, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)]) he14.1 he14.2.1 he14.2.2 (by decide)
  obtain ⟨s26, r26, hpc26, hm26, hx11_26, hr26⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2157) (slot := 4) (rd := .x11)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc25
    ((hr25 .x18 (by decide)).trans ((hr24 .x18 (by decide)).trans hregs23.hx18))
    ((hr25 .x22 (by decide)).trans ((hr24 .x22 (by decide)).trans hregs23.hx22)) dec_2157 dec_2158 dec_2159
  obtain ⟨s27, r27, hpc27, hm27, hx12_27, hr27⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2160) (slot := 20) (rd := .x12)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc26
    ((hr26 .x18 (by decide)).trans ((hr25 .x18 (by decide)).trans ((hr24 .x18 (by decide)).trans hregs23.hx18)))
    ((hr26 .x22 (by decide)).trans ((hr25 .x22 (by decide)).trans ((hr24 .x22 (by decide)).trans hregs23.hx22))) dec_2160 dec_2161 dec_2162
  obtain ⟨s28, r28, hpc28, hm28, hx13_28, hr28⟩ := step_addi_nat_ex (idx := 2163) (rd := .x13) (off := 0) (by decide) hpc27 dec_2163
    ((hr27 .x9 (by decide)).trans ((hr26 .x9 (by decide)).trans ((hr25 .x9 (by decide)).trans ((hr24 .x9 (by decide)).trans hregs23.hx9)))) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx13_28
  obtain ⟨s29, r29, hpc29, hm29, hx1_29, hr29⟩ := step_jal_ex (idx := 2164) (target := lbl_bi_add) (rd := .x1) (by decide) hpc28 dec_2164
    (pc_jal_bwd (idx := 2164) (off := 2089028) (target := 133) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm29_23 : s29.mem = s23.mem := hm29.trans (hm28.trans (hm27.trans (hm26.trans (hm25.trans hm24))))
  have hregs29 : FPRegs elay.toFPLayout s29 := FPRegs.of_sregs (fun r hmem => by
    have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr29 r hne.1).trans ((hr28 r hne.2.2.2.2.2).trans ((hr27 r hne.2.2.2.2.1).trans
      ((hr26 r hne.2.2.2.1).trans ((hr25 r hne.2.2.1).trans (hr24 r hne.2.1)))))) hregs23
  have hr0_ge : elay.eb ≤ elay.rem0Addr := by
    simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega
  obtain ⟨s30, r30, hpc30, hreg30, hmem30, hadd30⟩ := run_bi_add elay.rem0_ok hs4_1.toRead hs20_1.toRead
    (Or.inr (Or.inr (by simp only [FPLayout.slot] at hge_eb ⊢; omega))) (Or.inr (Or.inr (by omega)))
    (by decide) (by omega) hpc29 hx1_29
    (by rw [hr29 .x10 (by decide), hr28 .x10 (by decide), hr27 .x10 (by decide), hr26 .x10 (by decide), hx10_25, rdW_of_mem_eq hm24,
            hmem23_s _ (hlt_eb 112 (by decide)) (hdisj_eb_scr 112 (by decide)), hptrs.hpr0])
    ((hr29 .x11 (by decide)).trans ((hr28 .x11 (by decide)).trans ((hr27 .x11 (by decide)).trans hx11_26)))
    ((hr29 .x12 (by decide)).trans ((hr28 .x12 (by decide)).trans hx12_27)) ((hr29 .x13 (by decide)).trans hx13_28)
  have htone_29 : getS s29 (elay.slot 20) FP_L_W = 1 := by
    rw [getS_of_mem_eq hm29_23, hmem23_s.getS_eq hs20_1.lt_pow64 (fun w hw h => by
      unfold EnumScratchMod InRange at h; simp only [FPLayout.slot, FPLayout.tb] at h; rcases h with h|h|h|h <;> omega), htone]
  have hrem0_30 : getS s30 elay.rem0Addr FP_L_W = fpRem0 Da := by
    have hq29 : getS s29 (elay.slot 4) FP_L_W = (1001 * Da) / 1000 := by rw [getS_of_mem_eq hm29_23, hq_23_W]
    rw [getS_add_of_bi_add (by decide) hadd30
        (by rw [hq29, htone_29, ← fpBoundWInit_eq]; linarith only [hdiv_b.1, hbw_pos])
        (by rw [hq29, htone_29, ← fpBoundWInit_eq]; linarith only [hdiv_b.2]), hq29, htone_29]; rfl
  have hregs30 := fpRegs_of_leaf_init hreg30 hregs29
  have hmem30_23 : MemExcept s23 s30 (fun addr => InRange addr elay.rem0Addr (elay.rem0Addr + 8 * FP_L_W)) :=
    (MemExcept.of_mem_eq hm29_23 _).trans (MemExcept.of_memOnlyIn_range hmem30)
  -- 2165..2169: bi_copy(bestRemAddr, rem0Addr, L_W)
  obtain ⟨s31, r31, hpc31, hm31, hx5_31, hr31⟩ := step_ld_ex (idx := 2165) (addr := elay.sb + 240) (by decide) hpc30 dec_2165
    (by rw [hregs30.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_31v : s31.getReg .x5 = BitVec.ofNat 64 elay.eb := by
    rw [hx5_31, hmem30_23 _ hlt_s240 (hnot_r0 _ hs240_lt_rem), hmem23_s _ hlt_s240 hdisj_s240_scr, hptrs.heb]
  obtain ⟨s32, r32, hpc32, hm32, hx10_32, hr32⟩ := step_ld_ex (idx := 2166) (addr := elay.eb + 104) (by decide) hpc31 dec_2166
    (by rw [hx5_31v, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)]) he13.1 he13.2.1 he13.2.2 (by decide)
  obtain ⟨s33, r33, hpc33, hm33, hx11_33, hr33⟩ := step_ld_ex (idx := 2167) (addr := elay.eb + 112) (by decide) hpc32 dec_2167
    (by rw [(hr32 .x5 (by decide)).trans hx5_31v, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)]) he14.1 he14.2.1 he14.2.2 (by decide)
  obtain ⟨s34, r34, hpc34, hm34, hx12_34, hr34⟩ := step_addi_nat_ex (idx := 2168) (rd := .x12) (off := 0) (by decide) hpc33 dec_2168
    ((hr33 .x9 (by decide)).trans ((hr32 .x9 (by decide)).trans ((hr31 .x9 (by decide)).trans hregs30.hx9))) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx12_34
  obtain ⟨s35, r35, hpc35, hm35, hx1_35, hr35⟩ := step_jal_ex (idx := 2169) (target := lbl_bi_copy) (rd := .x1) (by decide) hpc34 dec_2169
    (pc_jal_bwd (idx := 2169) (off := 2088872) (target := 99) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hregs35 : FPRegs elay.toFPLayout s35 := FPRegs.of_sregs (fun r hmem => by
    have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr35 r hne.1).trans ((hr34 r hne.2.2.2.2).trans ((hr33 r hne.2.2.2.1).trans ((hr32 r hne.2.2.1).trans (hr31 r hne.2.1))))) hregs30
  have hm35_30 : s35.mem = s30.mem := hm35.trans (hm34.trans (hm33.trans (hm32.trans hm31)))
  obtain ⟨s36, r36, hpc36, hreg36, hmem36, _, hbr_36⟩ := run_bi_copy elay.bestRem_ok elay.rem0_ok.toRead
    (Or.inr (Or.inl (le_of_eq hord_e.2.2.2.1))) (by decide) (by decide) hpc35 hx1_35
    (by rw [hr35 .x10 (by decide), hr34 .x10 (by decide), hr33 .x10 (by decide), hx10_32, rdW_of_mem_eq hm31,
            hmem30_23 _ (hlt_eb 104 (by decide)) (hnot_r0 _ (heb_lt_rem 104 (by decide))), hmem23_s _ (hlt_eb 104 (by decide)) (hdisj_eb_scr 104 (by decide)), hptrs.hpbr])
    (by rw [hr35 .x11 (by decide), hr34 .x11 (by decide), hx11_33, rdW_of_mem_eq (hm32.trans hm31),
            hmem30_23 _ (hlt_eb 112 (by decide)) (hnot_r0 _ (heb_lt_rem 112 (by decide))), hmem23_s _ (hlt_eb 112 (by decide)) (hdisj_eb_scr 112 (by decide)), hptrs.hpr0])
    ((hr35 .x12 (by decide)).trans hx12_34)
  have hbr_36' : getS s36 elay.bestRemAddr FP_L_W = fpRem0 Da := by rw [hbr_36, getS_of_mem_eq hm35_30, hrem0_30]
  have hregs36 := fpRegs_of_leaf_init hreg36 hregs35
  have hmem36_30 : MemExcept s30 s36 (fun addr => InRange addr elay.bestRemAddr (elay.bestRemAddr + 8 * FP_L_W)) :=
    (MemExcept.of_mem_eq hm35_30 _).trans (MemExcept.of_memOnlyIn_range hmem36)
  -- 2170..2177: bi_copy(remAddr q, rem0Addr, L_W)
  obtain ⟨s37, r37, hpc37, hm37, hx5_37, hr37⟩ := step_ld_ex (idx := 2170) (addr := elay.sb + 240) (by decide) hpc36 dec_2170
    (by rw [hregs36.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_37v : s37.getReg .x5 = BitVec.ofNat 64 elay.eb := by
    rw [hx5_37, hmem36_30 _ hlt_s240 (hnot_br _ hs240_lt_rem), hmem30_23 _ hlt_s240 (hnot_r0 _ hs240_lt_rem),
        hmem23_s _ hlt_s240 hdisj_s240_scr, hptrs.heb]
  obtain ⟨s38, r38, hpc38, hm38, hx6_38, hr38⟩ := step_ld_ex (idx := 2171) (addr := elay.eb + 48) (by decide) hpc37 dec_2171
    (by rw [hx5_37v, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) he6.1 he6.2.1 he6.2.2 (by decide)
  obtain ⟨s39, r39, hpc39, hm39, hx6_39, hr39⟩ := step_mul_nat_ex (idx := 2172) (by decide) hpc38 dec_2172
    (by rw [hx6_38, rdW_of_mem_eq hm37, hmem36_30 _ (hlt_eb 48 (by decide)) (hnot_br _ (heb_lt_rem 48 (by decide))),
            hmem30_23 _ (hlt_eb 48 (by decide)) (hnot_r0 _ (heb_lt_rem 48 (by decide))), hmem23_s _ (hlt_eb 48 (by decide)) (hdisj_eb_scr 48 (by decide)), hptrs.hq])
    ((hr38 .x18 (by decide)).trans ((hr37 .x18 (by decide)).trans hregs36.hx18)) (by decide)
  obtain ⟨s40, r40, hpc40, hm40, hx10_40, hr40⟩ := step_ld_ex (idx := 2173) (addr := elay.eb + 96) (by decide) hpc39 dec_2173
    (by rw [(hr39 .x5 (by decide)).trans ((hr38 .x5 (by decide)).trans hx5_37v), show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)]) he12.1 he12.2.1 he12.2.2 (by decide)
  obtain ⟨s41, r41, hpc41, hm41, hx10_41, hr41⟩ := step_add_nat_ex (idx := 2174) (by decide) hpc40 dec_2174
    (by rw [hx10_40, rdW_of_mem_eq (hm39.trans (hm38.trans hm37)), hmem36_30 _ (hlt_eb 96 (by decide)) (hnot_br _ (heb_lt_rem 96 (by decide))),
            hmem30_23 _ (hlt_eb 96 (by decide)) (hnot_r0 _ (heb_lt_rem 96 (by decide))), hmem23_s _ (hlt_eb 96 (by decide)) (hdisj_eb_scr 96 (by decide)), hptrs.hprem])
    ((hr40 .x6 (by decide)).trans hx6_39) (by decide)
  obtain ⟨s42, r42, hpc42, hm42, hx11_42, hr42⟩ := step_ld_ex (idx := 2175) (addr := elay.eb + 112) (by decide) hpc41 dec_2175
    (by rw [(hr41 .x5 (by decide)).trans ((hr40 .x5 (by decide)).trans ((hr39 .x5 (by decide)).trans ((hr38 .x5 (by decide)).trans hx5_37v))),
            show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)]) he14.1 he14.2.1 he14.2.2 (by decide)
  obtain ⟨s43, r43, hpc43, hm43, hx12_43, hr43⟩ := step_addi_nat_ex (idx := 2176) (rd := .x12) (off := 0) (by decide) hpc42 dec_2176
    ((hr42 .x9 (by decide)).trans ((hr41 .x9 (by decide)).trans ((hr40 .x9 (by decide)).trans ((hr39 .x9 (by decide)).trans ((hr38 .x9 (by decide)).trans ((hr37 .x9 (by decide)).trans hregs36.hx9)))))) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx12_43
  obtain ⟨s44, r44, hpc44, hm44, hx1_44, hr44⟩ := step_jal_ex (idx := 2177) (target := lbl_bi_copy) (rd := .x1) (by decide) hpc43 dec_2177
    (pc_jal_bwd (idx := 2177) (off := 2088840) (target := 99) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm44_36 : s44.mem = s36.mem := hm44.trans (hm43.trans (hm42.trans (hm41.trans (hm40.trans (hm39.trans (hm38.trans hm37))))))
  have hregs44 : FPRegs elay.toFPLayout s44 := FPRegs.of_sregs (fun r hmem => by
    have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr44 r hne.1).trans ((hr43 r hne.2.2.2.2.2).trans ((hr42 r hne.2.2.2.2.1).trans ((hr41 r hne.2.2.2.1).trans
      ((hr40 r hne.2.2.2.1).trans ((hr39 r hne.2.2.1).trans ((hr38 r hne.2.2.1).trans (hr37 r hne.2.1)))))))) hregs36
  obtain ⟨s45, r45, hpc45, hreg45, hmem45, _, hremq_45⟩ := run_bi_copy (elay.remAddr_ok hq_le) elay.rem0_ok.toRead
    (Or.inr (Or.inl (le_trans hord_e.2.2.1 (Nat.le_trans (Nat.le_add_right _ _) (le_of_eq hord_e.2.2.2.1))))) (by decide) (by decide) hpc44 hx1_44
    (by rw [hr44 .x10 (by decide), hr43 .x10 (by decide), hr42 .x10 (by decide), hx10_41]; rfl)
    (by rw [hr44 .x11 (by decide), hr43 .x11 (by decide), hx11_42, rdW_of_mem_eq (hm41.trans (hm40.trans (hm39.trans (hm38.trans hm37)))),
            hmem36_30 _ (hlt_eb 112 (by decide)) (hnot_br _ (heb_lt_rem 112 (by decide))),
            hmem30_23 _ (hlt_eb 112 (by decide)) (hnot_r0 _ (heb_lt_rem 112 (by decide))),
            hmem23_s _ (hlt_eb 112 (by decide)) (hdisj_eb_scr 112 (by decide)), hptrs.hpr0])
    ((hr44 .x12 (by decide)).trans hx12_43)
  have hrem0_36 : getS s36 elay.rem0Addr FP_L_W = fpRem0 Da :=
    (hmem36_30.getS_eq elay.rem0_ok.lt_pow64 fun w hw h => by unfold InRange at h; exact Nat.not_lt.mpr (le_trans (le_of_eq hord_e.2.2.2.1.symm) (Nat.le_add_right _ _)) h.2).trans hrem0_30
  have hremq_45' : getS s45 (elay.remAddr (b - a)) FP_L_W = fpRem0 Da := by rw [hremq_45, getS_of_mem_eq hm44_36, hrem0_36]
  have hregs45 := fpRegs_of_leaf_init hreg45 hregs44
  have hmem45_36 : MemExcept s36 s45 (fun addr => InRange addr (elay.remAddr (b - a)) (elay.remAddr (b - a) + 8 * FP_L_W)) :=
    (MemExcept.of_mem_eq hm44_36 _).trans (MemExcept.of_memOnlyIn_range hmem45)
  -- 2178..2181: cur_r := q - 1
  obtain ⟨s46, r46, hpc46, hm46, hx5_46, hr46⟩ := step_ld_ex (idx := 2178) (addr := elay.sb + 240) (by decide) hpc45 dec_2178
    (by rw [hregs45.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_46v : s46.getReg .x5 = BitVec.ofNat 64 elay.eb := by
    rw [hx5_46, hmem45_36 _ hlt_s240 (hnot_rq _ hs240_lt_rem),
        hmem36_30 _ hlt_s240 (hnot_br _ hs240_lt_rem), hmem30_23 _ hlt_s240 (hnot_r0 _ hs240_lt_rem),
        hmem23_s _ hlt_s240 hdisj_s240_scr, hptrs.heb]
  obtain ⟨s47, r47, hpc47, hm47, hx6_47, hr47⟩ := step_ld_ex (idx := 2179) (addr := elay.eb + 48) (by decide) hpc46 dec_2179
    (by rw [hx5_46v, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) he6.1 he6.2.1 he6.2.2 (by decide)
  obtain ⟨s48, r48, hpc48, hm48, hx6_48, hr48⟩ := step_addi_neg1_ex (idx := 2180) (by decide) hpc47 dec_2180
    (by rw [hx6_47, rdW_of_mem_eq hm46, hmem45_36 _ (hlt_eb 48 (by decide)) (hnot_rq _ (heb_lt_rem 48 (by decide))),
            hmem36_30 _ (hlt_eb 48 (by decide)) (hnot_br _ (heb_lt_rem 48 (by decide))),
            hmem30_23 _ (hlt_eb 48 (by decide)) (hnot_r0 _ (heb_lt_rem 48 (by decide))),
            hmem23_s _ (hlt_eb 48 (by decide)) (hdisj_eb_scr 48 (by decide)), hptrs.hq])
    hq_pos (lt_of_le_of_lt hq_le (by decide)) (by decide)
  obtain ⟨s49, r49, hpc49, hwr49, hfr49, hr49⟩ := step_sd_ex (idx := 2181) (addr := elay.eb + 24) (by decide) hpc48 dec_2181
    (by rw [(hr48 .x5 (by decide)).trans ((hr47 .x5 (by decide)).trans hx5_46v), show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he3w.1 he3w.2.1 he3w.2.2
  have hregs49 : FPRegs elay.toFPLayout s49 := FPRegs.of_sregs (fun r hmem => by
    have hne : r ≠ .x5 ∧ r ≠ .x6 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr49 r).trans ((hr48 r hne.2).trans ((hr47 r hne.2).trans (hr46 r hne.1)))) hregs45
  have hmem49_45 : MemExcept s45 s49 (fun addr => addr = elay.eb + 24) := fun addr ha hne => by
    rw [hfr49 addr ha hne, rdW_of_mem_eq (hm48.trans (hm47.trans hm46))]
  have hmem_tot : MemExcept s s49 (fun addr => EnumScratchMod elay addr ∨ addr = elay.eb + 24 ∨
      InRange addr (elay.remAddr (b - a)) (elay.remAddr (b - a) + 8 * FP_L_W) ∨
      InRange addr elay.bestRemAddr elay.sjBase) :=
    (((hmem23_s.mono fun _ h => Or.inl h).trans
      (hmem30_23.mono fun _ h => Or.inr (Or.inr (Or.inr (by unfold InRange at h ⊢; omega))))).trans
      ((hmem36_30.mono fun _ h => Or.inr (Or.inr (Or.inr (by unfold InRange at h ⊢; omega)))).trans
        (hmem45_36.mono fun _ h => Or.inr (Or.inr (Or.inl h))))).trans
      (hmem49_45.mono fun _ h => Or.inr (Or.inl h))
  have hr_p1 := (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo r4
  have hr_p2 := (((((((((GuardedRunsLe.of_exact r5).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo
    (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
    (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo r13)
  have hr_p3 := (((((r14.thenDo (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo
    (GuardedRunsLe.of_exact r17)).thenDo r18).thenDo
    ((((r19.thenDo (GuardedRunsLe.of_exact r20)).thenDo r21).thenDo (GuardedRunsLe.of_exact r22)).thenDo r23))
  have hr_p4 := (((((((GuardedRunsLe.of_exact r24).thenDo (GuardedRunsLe.of_exact r25)).thenDo r26).thenDo r27).thenDo
    (GuardedRunsLe.of_exact r28)).thenDo (GuardedRunsLe.of_exact r29)).thenDo r30).thenDo
    ((((((GuardedRunsLe.of_exact r31).thenDo (GuardedRunsLe.of_exact r32)).thenDo (GuardedRunsLe.of_exact r33)).thenDo
      (GuardedRunsLe.of_exact r34)).thenDo (GuardedRunsLe.of_exact r35)).thenDo r36)
  have hr_p5 := (((((((((GuardedRunsLe.of_exact r37).thenDo (GuardedRunsLe.of_exact r38)).thenDo (GuardedRunsLe.of_exact r39)).thenDo
    (GuardedRunsLe.of_exact r40)).thenDo (GuardedRunsLe.of_exact r41)).thenDo (GuardedRunsLe.of_exact r42)).thenDo
    (GuardedRunsLe.of_exact r43)).thenDo (GuardedRunsLe.of_exact r44)).thenDo r45).thenDo
    ((((GuardedRunsLe.of_exact r46).thenDo (GuardedRunsLe.of_exact r47)).thenDo (GuardedRunsLe.of_exact r48)).thenDo (GuardedRunsLe.of_exact r49))
  refine ⟨s49, ((((hr_p1.thenDo hr_p2).thenDo hr_p3).thenDo hr_p4).thenDo hr_p5).mono (by omega) (by omega),
    hpc49, hregs49, hmem_tot, ?_, ?_, ?_, by rw [hwr49, hx6_48]⟩
  · rw [hmem49_45.getS_eq elay.rem0_ok.lt_pow64 (fun w hw h => by omega),
        hmem45_36.getS_eq elay.rem0_ok.lt_pow64 (fun w hw h => by unfold InRange EnumLayout.remAddr at h; omega), hrem0_36]
  · rw [hmem49_45.getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by omega),
        hmem45_36.getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by unfold InRange EnumLayout.remAddr at h; omega), hbr_36']
  · rw [hmem49_45.getS_eq (elay.remAddr_ok hq_le).lt_pow64 (fun w hw h => by simp [EnumLayout.remAddr] at h; omega), hremq_45']

/-- Full verified `fp_enum_block128` initialization (`PC 2085..2181 → 2182`, `≤ cyEn128Init (b - a)` cycles)! -/
theorem run_en128_init {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b ret : Nat} {Da : Int} {s : State}
    (hq_pos : 0 < b - a) (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q)
    (hDa_pos : 0 < Da) (hDa_mul : 1001 * Da < 2 ^ (64 * FP_L_W - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_enum_block128))
    (hregs : FPRegs elay.toFPLayout s)
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 b)
    (htone : getS s (elay.slot 20) FP_L_W = 1)
    (hDa_mem : getS s (elay.dAddr a) FP_L_W = Da) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyEn128Init (b - a)) (cyEn128Init (b - a)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_fresh) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (EnumAllMod elay) ∧
      EnumPtrs elay a b sf ∧
      rdW sf (elay.eb + 0) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      rdW sf (elay.eb + 24) = BitVec.ofNat 64 (b - a - 1) ∧
      getS sf elay.rem0Addr FP_L_W = fpRem0 Da ∧
      getS sf elay.bestRemAddr FP_L_W = fpRem0 Da ∧
      getS sf (elay.remAddr (b - a)) FP_L_W = fpRem0 Da ∧
      (∀ t < b - a, getS sf (elay.bestXAddr t) 2 = if t = 0 then 1 else 0) ∧
      rdW sf (elay.nzAddr (b - a - 1)) = BitVec.ofNat 64 0 := by
  have hDa_mul' : 1001 * Da < fpBoundWInit := hDa_mul
  clear hDa_mul
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hge_d : elay.dAddr a + 8 * FP_L_W ≤ elay.eb := by
    have h1 : a * (8 * FP_L_W) + 8 * FP_L_W ≤ k * (8 * FP_L_W) := by
      have := Nat.mul_le_mul_right (8 * FP_L_W) (show a + 1 ≤ k by omega)
      rwa [Nat.add_mul, Nat.one_mul] at this
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dAddr]; omega
  have hord : elay.sb + 256 ≤ elay.eb ∧ elay.eb + 128 = elay.xBase ∧ elay.xBase ≤ elay.bestXBase ∧ elay.bestXBase + 16 * FP_MAX_Q = elay.hiBase ∧
      elay.hiBase ≤ elay.nzBase ∧ elay.nzBase + 8 * FP_MAX_Q = elay.remBase ∧
      elay.remBase + (b - a) * (8 * FP_L_W) + 8 * FP_L_W ≤ elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr ∧ elay.rem0Addr + 8 * FP_L_W = elay.sjBase ∧
      elay.sjBase ≤ elay.enumEnd := by
    refine ⟨?_, rfl, ?_, rfl, ?_, rfl, ?_, rfl, rfl, ?_⟩
    · simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
        FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega
    · simp only [EnumLayout.bestXBase]; omega
    · simp only [EnumLayout.nzBase]; omega
    · simp only [EnumLayout.bestRemAddr]; have := Nat.mul_le_mul_right (8 * FP_L_W) hq_le; rw [Nat.add_mul, Nat.one_mul]; omega
    · simp only [EnumLayout.enumEnd]; omega
  obtain ⟨s1, r1, hpc1, hregs1, hmem1, hptrs1, hra1, hx5_1, hx6_1⟩ := run_en128_init_hdr elay hq_pos hab hpc hregs hra hx10 hx11
  obtain ⟨s2, r2, hpc2, hregs2, hmem2, hbx2, hnz2⟩ := run_en128_init_arrs elay hq_pos hq_le hpc1 hregs1 hptrs1 hx5_1 hx6_1
  have hmem2_all : MemExcept s1 s2 (fun addr => InRange addr elay.xBase elay.remBase) := hmem2
  have hmem12_all : MemExcept s s2 (EnumAllMod elay) :=
    (hmem1.mono fun addr h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (by unfold InRange at h ⊢; omega)))).trans
      (hmem2.mono fun addr h => Or.inr (Or.inr (by unfold InRange at h ⊢; omega)))
  have hlt_eb := elay.ehdr_ok.lt_pow64
  have hlt_sb := elay.hdr_ok.lt_pow64
  have hptrs_of : ∀ {sA sB : State} {P : Nat → Prop}, EnumPtrs elay a b sA → MemExcept sA sB P →
      ¬ P (elay.sb + 240) → (∀ off < 128, off ≠ 24 → ¬ P (elay.eb + off)) → EnumPtrs elay a b sB := by
    intro sA sB P hp hm hs hnot
    exact {
      heb := (hm _ (by omega) hs).trans hp.heb
      ha := (hm _ (by omega) (hnot 8 (by decide) (by decide))).trans hp.ha
      hq := (hm _ (by omega) (hnot 48 (by decide) (by decide))).trans hp.hq
      hpx := (hm _ (by omega) (hnot 64 (by decide) (by decide))).trans hp.hpx
      hpbx := (hm _ (by omega) (hnot 72 (by decide) (by decide))).trans hp.hpbx
      hphi := (hm _ (by omega) (hnot 80 (by decide) (by decide))).trans hp.hphi
      hpnz := (hm _ (by omega) (hnot 88 (by decide) (by decide))).trans hp.hpnz
      hprem := (hm _ (by omega) (hnot 96 (by decide) (by decide))).trans hp.hprem
      hpbr := (hm _ (by omega) (hnot 104 (by decide) (by decide))).trans hp.hpbr
      hpr0 := (hm _ (by omega) (hnot 112 (by decide) (by decide))).trans hp.hpr0
      hpsj := (hm _ (by omega) (hnot 120 (by decide) (by decide))).trans hp.hpsj }
  have hptrs2 : EnumPtrs elay a b s2 :=
    hptrs_of hptrs1 hmem2 (fun h => by unfold InRange at h; omega) (fun off hoff _ h => by unfold InRange at h; omega)
  have hdisj_all_t20 : ∀ w < FP_L_W, ¬ EnumAllMod elay (elay.slot 20 + 8 * w) := fun w hw h => by
    unfold EnumAllMod EnumScratchMod InRange at h
    simp only [FPLayout.tb, FPLayout.slot] at h hge_eb
    rcases h with (h|h|h|h)|h|h <;> omega
  have hdisj_all_da : ∀ w < FP_L_W, ¬ EnumAllMod elay (elay.dAddr a + 8 * w) := fun w hw h => by
    unfold EnumAllMod EnumScratchMod InRange at h
    have hge_d0 : elay.slot 20 + 8 * FP_L_W ≤ elay.dAddr a := by
      simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
    simp only [FPLayout.tb, FPLayout.slot] at h hge_eb hge_d hge_d0
    rcases h with (h|h|h|h)|h|h <;> omega
  have htone2 : getS s2 (elay.slot 20) FP_L_W = 1 :=
    (hmem12_all.getS_eq (elay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64 hdisj_all_t20).trans htone
  have hDa2 : getS s2 (elay.dAddr a) FP_L_W = Da :=
    (hmem12_all.getS_eq (elay.dAddr_ok (j := a) (by omega)).lt_pow64 hdisj_all_da).trans hDa_mem
  obtain ⟨s3, r3, hpc3, hregs3, hmem3, hrem0_3, hbr_3, hremq_3, hcur3⟩ :=
    run_en128_init_rem0 elay hq_pos hab hq_le hDa_pos hDa_mul' hpc2 hregs2 hptrs2 htone2 hDa2
  have hdisj_3_eb : ∀ off < 128, off ≠ 24 → ¬ (EnumScratchMod elay (elay.eb + off) ∨ elay.eb + off = elay.eb + 24 ∨
      InRange (elay.eb + off) (elay.remAddr (b - a)) (elay.remAddr (b - a) + 8 * FP_L_W) ∨
      InRange (elay.eb + off) elay.bestRemAddr elay.sjBase) := fun off hoff hne h => by
    unfold EnumScratchMod InRange at h
    simp only [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb
    rcases h with (h|h|h|h)|h|h|h <;> omega
  have hdisj_3_s240 : ¬ (EnumScratchMod elay (elay.sb + 240) ∨ elay.sb + 240 = elay.eb + 24 ∨
      InRange (elay.sb + 240) (elay.remAddr (b - a)) (elay.remAddr (b - a) + 8 * FP_L_W) ∨
      InRange (elay.sb + 240) elay.bestRemAddr elay.sjBase) := fun h => by
    unfold EnumScratchMod InRange at h
    simp only [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb
    rcases h with (h|h|h|h)|h|h|h <;> omega
  have hptrs3 : EnumPtrs elay a b s3 := hptrs_of hptrs2 hmem3 hdisj_3_s240 hdisj_3_eb
  have hmem3_all : MemExcept s2 s3 (EnumAllMod elay) := hmem3.mono fun addr h => by
    rcases h with h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · unfold InRange at h; simp only [EnumLayout.remAddr] at h; exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · unfold InRange at h; exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  have hdisj_3_arr : ∀ addr, elay.xBase ≤ addr → addr < elay.remBase →
      ¬ (EnumScratchMod elay addr ∨ addr = elay.eb + 24 ∨
        InRange addr (elay.remAddr (b - a)) (elay.remAddr (b - a) + 8 * FP_L_W) ∨
        InRange addr elay.bestRemAddr elay.sjBase) := fun addr h1 h2 h => by
    unfold EnumScratchMod InRange at h
    simp only [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb
    rcases h with (h|h|h|h)|h|h|h <;> omega
  have hq_mul : (b - a) * (3 + 8 * 2) ≤ FP_MAX_Q * (3 + 8 * 2) := Nat.mul_le_mul_right _ hq_le
  refine ⟨s3, ((r1.thenDo r2).thenDo r3).mono (by unfold cyEn128Init; omega) (by unfold cyEn128Init; omega),
    hpc3, hregs3, hmem12_all.trans hmem3_all, hptrs3, ?_, hcur3, hrem0_3, hbr_3, hremq_3, ?_, ?_⟩
  · rw [hmem3 (elay.eb + 0) (by omega) (hdisj_3_eb 0 (by decide) (by decide)),
        hmem2 (elay.eb + 0) (by omega) (fun h => by unfold InRange at h; omega), hra1]
  · intro t ht
    have hok := elay.bestXAddr_ok (r := t) (by omega)
    rw [hmem3.getS_eq hok.lt_pow64 (fun w hw => hdisj_3_arr _ (by simp [EnumLayout.bestXAddr]; omega)
          (by simp [EnumLayout.bestXAddr]; omega)), hbx2 t ht]
  · rw [hmem3 (elay.nzAddr (b - a - 1)) (by have := elay.nzArr_ok.lt_pow64; simp only [EnumLayout.nzAddr]; omega)
          (hdisj_3_arr _ (by simp [EnumLayout.nzAddr]; omega) (by simp [EnumLayout.nzAddr]; omega)), hnz2 (b - a - 1) (by omega)]

end HermiteSVP.Gen.Compact
