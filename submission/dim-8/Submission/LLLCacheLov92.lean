import Submission.LLLCacheBase92

namespace HermiteSVP.Gen.Strong
open HermiteSVP.Gen
open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

theorem lll_lov_part2 {regions : MemoryRegions} {bBase mBase k L sb tb i : Nat}
    {B : Fin k → Fin k → Int}
    (hb : BufOk regions bBase (k * k) true)
    (hm : BufOk regions mBase (k * (k + 1) / 2 * L) true)
    (h_ta : BufOk regions tb (2 * L) true)
    (h_tb : BufOk regions (tb + 2 * (8 * L)) (2 * L) true)
    (h_sa : BufOk regions (tb + 9 * (8 * L)) L true)
    (h_sb : BufOk regions (tb + 10 * (8 * L)) L true)
    (h_tone : BufOk regions (tb + 30 * (8 * L)) L false)
    (h_llld : BufOk regions (tb + 36 * (8 * L)) (2 * L) true)
    (h_lllr : BufOk regions (tb + 38 * (8 * L)) (2 * L) true)
    (hhdr : HdrOk regions sb)
    (hL6 : L = 6) (hi1 : 1 ≤ i) (hik : i < k) (hk8 : k ≤ 8)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 45 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 256 ≤ bBase)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 45 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 256 ≤ mBase)
    (htb_hdr : tb + 45 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    {t4 : State}
    (hpct4 : t4.pc = BitVec.ofNat 64 (4096 + 4 * 1133))
    (hx9 : t4.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : t4.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx21 : t4.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : t4.getReg .x22 = BitVec.ofNat 64 tb)
    (hx24 : t4.getReg .x24 = BitVec.ofNat 64 mBase)
    (hx26 : t4.getReg .x26 = BitVec.ofNat 64 100)
    (h64_t4 : rdW t4 (sb + 64) = BitVec.ofNat 64 i)
    (htone_t4 : getS t4 (tb + 30 * (8 * L)) L = 1)
    (hB_t4 : readB t4 bBase k = B)
    (hdet : (Matrix.of B).det ≠ 0)
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 39)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ 3 * (2 : ℚ) ^ 39)
    (hM_t4 : ∀ r c, r < k → c ≤ r → getS t4 (triAddr mBase L r c) L = minorB (gramMat B) c r c)
    (hLLLD_t4 : getS t4 (tb + 36 * (8 * L)) (2 * L) = (100 : Int) * (bD (gramMat B) (i + 1) * bD (gramMat B) (i - 1)))
    (hLLLR1 : getS t4 (tb + 38 * (8 * L)) (2 * L) = (92 : Int) * (bD (gramMat B) i * bD (gramMat B) i)) :
    let G := gramMat B
    let lhsV : Int := (100 : Int) * (bD G (i + 1) * bD G (i - 1))
    let rhsV : Int := (92 : Int) * bD G i ^ 2 - (100 : Int) * minorB G (i - 1) i (i - 1) ^ 2
    ∃ cmp : State,
      GuardedRunsLe regions t4 cmp (cLov2 L) (cLov2 L) ∧
      cmp.pc = BitVec.ofNat 64 (4096 + 4 * 1169) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → cmp.getReg r = t4.getReg r) ∧
      MemExcept t4 cmp (LLLMod bBase mBase k L sb tb) ∧
      cmp.getReg .x10 = (if lhsV < rhsV then BitVec.ofInt 64 (-1) else if rhsV < lhsV then 1#64 else 0#64) ∧
      rdW cmp (sb + 64) = BitVec.ofNat 64 i ∧
      getS cmp (tb + 30 * (8 * L)) L = 1 ∧
      readB cmp bBase k = B ∧
      (∀ r c, r < k → c ≤ r → getS cmp (triAddr mBase L r c) L = minorB (gramMat B) c r c) := by
  let G := gramMat B
  have hh_lt := hhdr.lt_pow64; have hb_lt := hb.lt_pow64; have hm_lt := hm.lt_pow64
  have htb_lt : tb + 40 * (8 * L) ≤ 2 ^ 64 := by have := h_lllr.lt_pow64; omega
  have ht30 := h_tone.lt_pow64
  have hllld_lt := h_llld.lt_pow64
  have hlllr_lt := h_lllr.lt_pow64
  have h64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hLpos : 0 < L := by omega
  have hbnds := lll_lov_bounds B hdet hk8 hi1 hik hgs hrows
  obtain ⟨u1, ru1, hpcu1, hmu1, hx5_u1, hru1⟩ := step_ld_ex (regions := regions) (s := t4) (idx := 1133) (addr := sb + 64) (by omega) hpct4 dec_1133 (by rw [hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
  obtain ⟨u2, ru2, hpcu2, hmu2, hx6_u2, hru2⟩ := step_alu_ex (regions := regions) (s := u1) (idx := 1134) (rd := .x6) (val := BitVec.ofNat 64 (i - 1)) (by omega) hpcu1 dec_1134 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_u1, h64_t4, bv64_add_4095_eq hi1 (by omega)]) (by decide)
  obtain ⟨u3, ru3, hpcu3, hmu3, hx28_u3, hru3⟩ := step_alu_ex (regions := regions) (s := u2) (idx := 1135) (rd := .x28) (val := BitVec.ofNat 64 i + 1#64) (by omega) hpcu2 dec_1135 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru2 .x5 (by decide)).trans (hx5_u1.trans h64_t4), sext12_one]) (by decide)
  obtain ⟨u4, ru4, hpcu4, hmu4, hx28_u4, hru4⟩ := step_alu_ex (regions := regions) (s := u3) (idx := 1136) (rd := .x28) (val := BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) (by omega) hpcu3 dec_1136 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru3 .x5 (by decide)).trans ((hru2 .x5 (by decide)).trans (hx5_u1.trans h64_t4)), hx28_u3]) (by decide)
  obtain ⟨u5, ru5, hpcu5, hmu5, hx28_u5, hru5⟩ := step_alu_ex (regions := regions) (s := u4) (idx := 1137) (rd := .x28) (val := (BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) >>> (1 : BitVec 6).toNat) (by omega) hpcu4 dec_1137 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_u4]) (by decide)
  obtain ⟨u6, ru6, hpcu6, hmu6, hx28_u6, hru6⟩ := step_alu_ex (regions := regions) (s := u5) (idx := 1138) (rd := .x28) (val := (BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) >>> (1 : BitVec 6).toNat + BitVec.ofNat 64 (i - 1)) (by omega) hpcu5 dec_1138 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_u5, (hru5 .x6 (by decide)).trans ((hru4 .x6 (by decide)).trans ((hru3 .x6 (by decide)).trans hx6_u2))]) (by decide)
  obtain ⟨u7, ru7, hpcu7, hmu7, hx28_u7, hru7⟩ := step_alu_ex (regions := regions) (s := u6) (idx := 1139) (rd := .x28) (val := BitVec.ofNat 64 (triIdx i (i - 1) * (8 * L))) (by omega) hpcu6 dec_1139 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_u6, (hru6 .x18 (by decide)).trans ((hru5 .x18 (by decide)).trans ((hru4 .x18 (by decide)).trans ((hru3 .x18 (by decide)).trans ((hru2 .x18 (by decide)).trans ((hru1 .x18 (by decide)).trans hx18))))), bv64_triIdx_mul8L (by omega) (by omega) (by omega)]) (by decide)
  obtain ⟨u8, ru8, hpcu8, hmu8, hx11_u8, hru8⟩ := step_alu_ex (regions := regions) (s := u7) (idx := 1140) (rd := .x11) (val := BitVec.ofNat 64 (triAddr mBase L i (i - 1))) (by omega) hpcu7 dec_1140 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru7 .x24 (by decide)).trans ((hru6 .x24 (by decide)).trans ((hru5 .x24 (by decide)).trans ((hru4 .x24 (by decide)).trans ((hru3 .x24 (by decide)).trans ((hru2 .x24 (by decide)).trans ((hru1 .x24 (by decide)).trans hx24)))))), hx28_u7, bv64_add]; rfl) (by decide)
  obtain ⟨u9, ru9, hpcu9, hmu9, hx10_u9, hru9⟩ := step_alu_ex (regions := regions) (s := u8) (idx := 1141) (rd := .x10) (val := BitVec.ofNat 64 tb) (by omega) hpcu8 dec_1141 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru8 .x22 (by decide)).trans ((hru7 .x22 (by decide)).trans ((hru6 .x22 (by decide)).trans ((hru5 .x22 (by decide)).trans ((hru4 .x22 (by decide)).trans ((hru3 .x22 (by decide)).trans ((hru2 .x22 (by decide)).trans ((hru1 .x22 (by decide)).trans hx22))))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨u10, ru10, hpcu10, hmu10, hx12_u10, hru10⟩ := step_alu_ex (regions := regions) (s := u9) (idx := 1142) (rd := .x12) (val := BitVec.ofNat 64 (triAddr mBase L i (i - 1))) (by omega) hpcu9 dec_1142 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru9 .x11 (by decide)).trans hx11_u8, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨u11, ru11, hpcu11, hmu11, hx13_u11, hru11⟩ := step_alu_ex (regions := regions) (s := u10) (idx := 1143) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcu10 dec_1143 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru10 .x9 (by decide)).trans ((hru9 .x9 (by decide)).trans ((hru8 .x9 (by decide)).trans ((hru7 .x9 (by decide)).trans ((hru6 .x9 (by decide)).trans ((hru5 .x9 (by decide)).trans ((hru4 .x9 (by decide)).trans ((hru3 .x9 (by decide)).trans ((hru2 .x9 (by decide)).trans ((hru1 .x9 (by decide)).trans hx9))))))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨u12, ru12, hpcu12, hmu12, hx1_u12, hru12⟩ := step_jal_ex (regions := regions) (s := u11) (idx := 1144) (target := lbl_bi_mul_s) (by omega) hpcu11 dec_1144 (pc_jal_bwd (off := 2093652) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_s])) (by decide)
  have hmu12_t4 : u12.mem = t4.mem := hmu12.trans (hmu11.trans (hmu10.trans (hmu9.trans (hmu8.trans (hmu7.trans (hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1))))))))))
  have hcs_u12 : ∀ r, IsCalleeSaved r → r ≠ .x1 → u12.getReg r = t4.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x28 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hru12 r h1).trans ((hru11 r hn.2.2.2.2.2.1).trans ((hru10 r hn.2.2.2.2.1).trans ((hru9 r hn.2.2.1).trans ((hru8 r hn.2.2.2.1).trans ((hru7 r hn.2.2.2.2.2.2).trans ((hru6 r hn.2.2.2.2.2.2).trans ((hru5 r hn.2.2.2.2.2.2).trans ((hru4 r hn.2.2.2.2.2.2).trans ((hru3 r hn.2.2.2.2.2.2).trans ((hru2 r hn.2.1).trans (hru1 r hn.1)))))))))))
  obtain ⟨t5, rt5, hpct5, hregt5, hmemt5, hSt5⟩ :=
    run_bi_mul_s h_ta (triAddr_buf hm hik (by omega : i - 1 ≤ i)).toRead (triAddr_buf hm hik (by omega : i - 1 ≤ i)).toRead h_sa h_sb hhdr hLpos (by omega) (by omega)
      (Or.inl (by omega))
      (triAddr_disj_slot hm_tb hik (by omega : i - 1 ≤ i) (slot := 9) (w := 8) (by decide)).symm
      (triAddr_disj_slot hm_tb hik (by omega : i - 1 ≤ i) (slot := 10) (w := 8) (by decide)).symm
      (triAddr_disj_slot hm_tb hik (by omega : i - 1 ≤ i) (slot := 9) (w := 8) (by decide)).symm
      (htb_hdr.elim (fun h => Or.inl (by simp only [hL6] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by simp only [hL6] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by simp only [hL6] at h ⊢; omega)) Or.inr)
      (triAddr_disj_hdr hm_hdr hik (by omega : i - 1 ≤ i))
      (triAddr_disj_hdr hm_hdr hik (by omega : i - 1 ≤ i))
      hpcu12 hx1_u12
      ((hru12 .x10 (by decide)).trans ((hru11 .x10 (by decide)).trans ((hru10 .x10 (by decide)).trans hx10_u9)))
      ((hru12 .x11 (by decide)).trans ((hru11 .x11 (by decide)).trans ((hru10 .x11 (by decide)).trans ((hru9 .x11 (by decide)).trans hx11_u8))))
      ((hru12 .x12 (by decide)).trans ((hru11 .x12 (by decide)).trans hx12_u10))
      ((hru12 .x13 (by decide)).trans hx13_u11)
      ((hcs_u12 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
      ((hcs_u12 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
      ((hcs_u12 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
  have hTA2 : getS t5 tb (2 * L) = minorB G (i - 1) i (i - 1) * minorB G (i - 1) i (i - 1) := by
    rw [hSt5, show getS u12 (triAddr mBase L i (i - 1)) L = getS t4 (triAddr mBase L i (i - 1)) L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmu12_t4],
        hM_t4 i (i - 1) hik (by omega)]
  have hcs_t5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t5.getReg r = t4.getReg r := fun r hr h1 =>
    (hregt5 r hr).trans (hcs_u12 r hr h1)
  -- 1145..1151: T_B := T_A * 100
  obtain ⟨v1, rv1, hpcv1, hmv1, hx10_v1, hrv1⟩ := step_alu_ex (regions := regions) (s := t5) (idx := 1145) (rd := .x10) (val := 2#64) (by omega) hpct5 dec_1145 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨v2, rv2, hpcv2, hmv2, hx10_v2, hrv2⟩ := step_alu_ex (regions := regions) (s := v1) (idx := 1146) (rd := .x10) (val := BitVec.ofNat 64 (2 * (8 * L))) (by omega) hpcv1 dec_1146 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_v1, (hrv1 .x18 (by decide)).trans ((hcs_t5 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18), show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨v3, rv3, hpcv3, hmv3, hx10_v3, hrv3⟩ := step_alu_ex (regions := regions) (s := v2) (idx := 1147) (rd := .x10) (val := BitVec.ofNat 64 (tb + 2 * (8 * L))) (by omega) hpcv2 dec_1147 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrv2 .x22 (by decide)).trans ((hrv1 .x22 (by decide)).trans ((hcs_t5 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_v2, bv64_add]) (by decide)
  obtain ⟨v4, rv4, hpcv4, hmv4, hx11_v4, hrv4⟩ := step_alu_ex (regions := regions) (s := v3) (idx := 1148) (rd := .x11) (val := BitVec.ofNat 64 tb) (by omega) hpcv3 dec_1148 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrv3 .x22 (by decide)).trans ((hrv2 .x22 (by decide)).trans ((hrv1 .x22 (by decide)).trans ((hcs_t5 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨v5, rv5, hpcv5, hmv5, hx12_v5, hrv5⟩ := step_alu_ex (regions := regions) (s := v4) (idx := 1149) (rd := .x12) (val := BitVec.ofNat 64 100) (by omega) hpcv4 dec_1149 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrv4 .x26 (by decide)).trans ((hrv3 .x26 (by decide)).trans ((hrv2 .x26 (by decide)).trans ((hrv1 .x26 (by decide)).trans ((hcs_t5 .x26 (by simp [IsCalleeSaved]) (by decide)).trans hx26)))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨v6, rv6, hpcv6, hmv6, hx13_v6, hrv6⟩ := step_alu_ex (regions := regions) (s := v5) (idx := 1150) (rd := .x13) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpcv5 dec_1150 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrv5 .x9 (by decide)).trans ((hrv4 .x9 (by decide)).trans ((hrv3 .x9 (by decide)).trans ((hrv2 .x9 (by decide)).trans ((hrv1 .x9 (by decide)).trans ((hcs_t5 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))))), bv64_slli1 (by omega)]) (by decide)
  obtain ⟨v7, rv7, hpcv7, hmv7, hx1_v7, hrv7⟩ := step_jal_ex (regions := regions) (s := v6) (idx := 1151) (target := lbl_bi_mul_small) (by omega) hpcv6 dec_1151 (pc_jal_bwd (off := 2095576) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_small])) (by decide)
  have hmv7_t5 : v7.mem = t5.mem := hmv7.trans (hmv6.trans (hmv5.trans (hmv4.trans (hmv3.trans (hmv2.trans hmv1)))))
  obtain ⟨t6, rt6, hpct6, hregt6, hmemt6, hUt6⟩ :=
    run_bi_mul_small h_tb h_ta.toRead (Or.inr (Or.inr (by omega))) (by omega) (by omega) hpcv7 hx1_v7
      ((hrv7 .x10 (by decide)).trans ((hrv6 .x10 (by decide)).trans ((hrv5 .x10 (by decide)).trans ((hrv4 .x10 (by decide)).trans hx10_v3))))
      ((hrv7 .x11 (by decide)).trans ((hrv6 .x11 (by decide)).trans ((hrv5 .x11 (by decide)).trans hx11_v4)))
      ((hrv7 .x12 (by decide)).trans ((hrv6 .x12 (by decide)).trans hx12_v5))
      ((hrv7 .x13 (by decide)).trans hx13_v6)
  have hTB2 : getS t6 (tb + 2 * (8 * L)) (2 * L) = (100 : Int) * (minorB G (i - 1) i (i - 1) * minorB G (i - 1) i (i - 1)) := by
    have h64 : 64 * (2 * L) - 1 = 767 := by omega
    have hmul := getS_mul_small_eq (by omega : 0 < 2 * L) hUt6
      (by rw [h64, show getS v7 tb (2 * L) = _ from (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmv7_t5]).trans hTA2, bv64_toNat_eq (by decide : 100 < 2 ^ 64), mul_comm, Nat.cast_ofNat]; have := abs_lt.mp hbnds.2.2.2.2.2.1; dsimp only [G]; linarith)
      (by rw [h64, show getS v7 tb (2 * L) = _ from (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmv7_t5]).trans hTA2, bv64_toNat_eq (by decide : 100 < 2 ^ 64), mul_comm, Nat.cast_ofNat]; have := abs_lt.mp hbnds.2.2.2.2.2.1; dsimp only [G]; linarith)
    rw [hmul, show getS v7 tb (2 * L) = _ from (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmv7_t5]).trans hTA2, bv64_toNat_eq (by decide : 100 < 2 ^ 64)]; ring
  have hcs_t6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t6.getReg r = t4.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregt6 r hn.1).trans ((hrv7 r h1).trans ((hrv6 r hn.2.2.2.2).trans ((hrv5 r hn.2.2.2.1).trans ((hrv4 r hn.2.2.1).trans ((hrv3 r hn.2.1).trans ((hrv2 r hn.2.1).trans ((hrv1 r hn.2.1).trans (hcs_t5 r hr h1))))))))
  -- 1152..1160: T_LLLR := T_LLLR - T_B
  have hLLLR_t6 : getS t6 (tb + 38 * (8 * L)) (2 * L) = (92 : Int) * (bD G i * bD G i) := by
    rw [show getS t6 (tb + 38 * (8 * L)) (2 * L) = getS t4 (tb + 38 * (8 * L)) (2 * L) from getS_congr fun l hl => by
      let a := tb + 38 * (8 * L) + 8 * l
      change rdW t6 a = rdW t4 a
      rw [hmemt6.rdW_eq (by omega) (Or.inr (by omega)),
          show rdW v7 a = rdW t5 a by simp [rdW, MachineState.getMem, hmv7_t5],
          hmemt5 a (by omega) (by rintro (h' | h' | h') <;> simp only [InRange, MulsHdr] at h' <;> rcases htb_hdr with h | h <;> omega),
          show rdW u12 a = rdW t4 a by simp [rdW, MachineState.getMem, hmu12_t4]], hLLLR1]
  have hLLLD_t6 : getS t6 (tb + 36 * (8 * L)) (2 * L) = (100 : Int) * (bD G (i + 1) * bD G (i - 1)) := by
    rw [show getS t6 (tb + 36 * (8 * L)) (2 * L) = getS t4 (tb + 36 * (8 * L)) (2 * L) from getS_congr fun l hl => by
      let a := tb + 36 * (8 * L) + 8 * l
      change rdW t6 a = rdW t4 a
      rw [hmemt6.rdW_eq (by omega) (Or.inr (by omega)),
          show rdW v7 a = rdW t5 a by simp [rdW, MachineState.getMem, hmv7_t5],
          hmemt5 a (by omega) (by rintro (h' | h' | h') <;> simp only [InRange, MulsHdr] at h' <;> rcases htb_hdr with h | h <;> omega),
          show rdW u12 a = rdW t4 a by simp [rdW, MachineState.getMem, hmu12_t4]], hLLLD_t4]
  obtain ⟨w1, rw1, hpcw1, hmw1, hx10_w1, hrw1⟩ := step_alu_ex (regions := regions) (s := t6) (idx := 1152) (rd := .x10) (val := 38#64) (by omega) hpct6 dec_1152 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨w2, rw2, hpcw2, hmw2, hx10_w2, hrw2⟩ := step_alu_ex (regions := regions) (s := w1) (idx := 1153) (rd := .x10) (val := BitVec.ofNat 64 (38 * (8 * L))) (by omega) hpcw1 dec_1153 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_w1, (hrw1 .x18 (by decide)).trans ((hcs_t6 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18), show (38#64 : BitVec 64) = BitVec.ofNat 64 38 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨w3, rw3, hpcw3, hmw3, hx10_w3, hrw3⟩ := step_alu_ex (regions := regions) (s := w2) (idx := 1154) (rd := .x10) (val := BitVec.ofNat 64 (tb + 38 * (8 * L))) (by omega) hpcw2 dec_1154 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrw2 .x22 (by decide)).trans ((hrw1 .x22 (by decide)).trans ((hcs_t6 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_w2, bv64_add]) (by decide)
  obtain ⟨w4, rw4, hpcw4, hmw4, hx11_w4, hrw4⟩ := step_alu_ex (regions := regions) (s := w3) (idx := 1155) (rd := .x11) (val := BitVec.ofNat 64 (tb + 38 * (8 * L))) (by omega) hpcw3 dec_1155 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_w3, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨w5, rw5, hpcw5, hmw5, hx12_w5, hrw5⟩ := step_alu_ex (regions := regions) (s := w4) (idx := 1156) (rd := .x12) (val := 2#64) (by omega) hpcw4 dec_1156 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨w6, rw6, hpcw6, hmw6, hx12_w6, hrw6⟩ := step_alu_ex (regions := regions) (s := w5) (idx := 1157) (rd := .x12) (val := BitVec.ofNat 64 (2 * (8 * L))) (by omega) hpcw5 dec_1157 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_w5, (hrw5 .x18 (by decide)).trans ((hrw4 .x18 (by decide)).trans ((hrw3 .x18 (by decide)).trans ((hrw2 .x18 (by decide)).trans ((hrw1 .x18 (by decide)).trans ((hcs_t6 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18))))), show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨w7, rw7, hpcw7, hmw7, hx12_w7, hrw7⟩ := step_alu_ex (regions := regions) (s := w6) (idx := 1158) (rd := .x12) (val := BitVec.ofNat 64 (tb + 2 * (8 * L))) (by omega) hpcw6 dec_1158 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrw6 .x22 (by decide)).trans ((hrw5 .x22 (by decide)).trans ((hrw4 .x22 (by decide)).trans ((hrw3 .x22 (by decide)).trans ((hrw2 .x22 (by decide)).trans ((hrw1 .x22 (by decide)).trans ((hcs_t6 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)))))), hx12_w6, bv64_add]) (by decide)
  obtain ⟨w8, rw8, hpcw8, hmw8, hx13_w8, hrw8⟩ := step_alu_ex (regions := regions) (s := w7) (idx := 1159) (rd := .x13) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpcw7 dec_1159 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrw7 .x9 (by decide)).trans ((hrw6 .x9 (by decide)).trans ((hrw5 .x9 (by decide)).trans ((hrw4 .x9 (by decide)).trans ((hrw3 .x9 (by decide)).trans ((hrw2 .x9 (by decide)).trans ((hrw1 .x9 (by decide)).trans ((hcs_t6 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))))))), bv64_slli1 (by omega)]) (by decide)
  obtain ⟨w9, rw9, hpcw9, hmw9, hx1_w9, hrw9⟩ := step_jal_ex (regions := regions) (s := w8) (idx := 1160) (target := lbl_bi_sub) (by omega) hpcw8 dec_1160 (pc_jal_bwd (off := 2093116) (by decide) (by decide) (by omega) (by simp [lbl_bi_sub])) (by decide)
  have hmw9_t6 : w9.mem = t6.mem := hmw9.trans (hmw8.trans (hmw7.trans (hmw6.trans (hmw5.trans (hmw4.trans (hmw3.trans (hmw2.trans hmw1)))))))
  obtain ⟨t7, rt7, hpct7, hregt7, hmemt7, hUsub⟩ :=
    run_bi_sub h_lllr h_lllr.toRead h_tb.toRead (Or.inl rfl) (Or.inr (Or.inr (by omega))) (by omega) (by omega) hpcw9 hx1_w9
      ((hrw9 .x10 (by decide)).trans ((hrw8 .x10 (by decide)).trans ((hrw7 .x10 (by decide)).trans ((hrw6 .x10 (by decide)).trans ((hrw5 .x10 (by decide)).trans ((hrw4 .x10 (by decide)).trans hx10_w3))))))
      ((hrw9 .x11 (by decide)).trans ((hrw8 .x11 (by decide)).trans ((hrw7 .x11 (by decide)).trans ((hrw6 .x11 (by decide)).trans ((hrw5 .x11 (by decide)).trans hx11_w4)))))
      ((hrw9 .x12 (by decide)).trans ((hrw8 .x12 (by decide)).trans hx12_w7))
      ((hrw9 .x13 (by decide)).trans hx13_w8)
  have hLLLR2 : getS t7 (tb + 38 * (8 * L)) (2 * L) = (92 : Int) * bD G i ^ 2 - (100 : Int) * minorB G (i - 1) i (i - 1) ^ 2 := by
    have ha : getS w9 (tb + 38 * (8 * L)) (2 * L) = (92 : Int) * (bD G i * bD G i) := by
      rw [show getS w9 (tb + 38 * (8 * L)) (2 * L) = getS t6 (tb + 38 * (8 * L)) (2 * L) from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmw9_t6], hLLLR_t6]
    have hb' : getS w9 (tb + 2 * (8 * L)) (2 * L) = (100 : Int) * (minorB G (i - 1) i (i - 1) * minorB G (i - 1) i (i - 1)) := by
      rw [show getS w9 (tb + 2 * (8 * L)) (2 * L) = getS t6 (tb + 2 * (8 * L)) (2 * L) from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmw9_t6], hTB2]
    have h64 : 64 * (2 * L) - 1 = 767 := by omega
    have hres := getS_sub_of_mod (by omega : 0 < 2 * L) hUsub
      (by rw [h64, ha, hb']; have := abs_lt.mp hbnds.2.2.2.2.2.2; linarith)
      (by rw [h64, ha, hb']; have := abs_lt.mp hbnds.2.2.2.2.2.2; linarith)
    rw [hres, ha, hb']; ring
  have hcs_t7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t7.getReg r = t4.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregt7 r hn.1).trans ((hrw9 r h1).trans ((hrw8 r hn.2.2.2.2).trans ((hrw7 r hn.2.2.2.1).trans ((hrw6 r hn.2.2.2.1).trans ((hrw5 r hn.2.2.2.1).trans ((hrw4 r hn.2.2.1).trans ((hrw3 r hn.2.1).trans ((hrw2 r hn.2.1).trans ((hrw1 r hn.2.1).trans (hcs_t6 r hr h1))))))))))
  -- 1161..1168: bi_cmp_s(T_LLLD, T_LLLR, 2*L)
  obtain ⟨c1, rc1, hpcc1, hmc1, hx10_c1, hrc1⟩ := step_alu_ex (regions := regions) (s := t7) (idx := 1161) (rd := .x10) (val := 36#64) (by omega) hpct7 dec_1161 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx10_c2, hrc2⟩ := step_alu_ex (regions := regions) (s := c1) (idx := 1162) (rd := .x10) (val := BitVec.ofNat 64 (36 * (8 * L))) (by omega) hpcc1 dec_1162 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_c1, (hrc1 .x18 (by decide)).trans ((hcs_t7 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18), show (36#64 : BitVec 64) = BitVec.ofNat 64 36 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx10_c3, hrc3⟩ := step_alu_ex (regions := regions) (s := c2) (idx := 1163) (rd := .x10) (val := BitVec.ofNat 64 (tb + 36 * (8 * L))) (by omega) hpcc2 dec_1163 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans ((hcs_t7 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_c2, bv64_add]) (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx11_c4, hrc4⟩ := step_alu_ex (regions := regions) (s := c3) (idx := 1164) (rd := .x11) (val := 38#64) (by omega) hpcc3 dec_1164 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨c5, rc5, hpcc5, hmc5, hx11_c5, hrc5⟩ := step_alu_ex (regions := regions) (s := c4) (idx := 1165) (rd := .x11) (val := BitVec.ofNat 64 (38 * (8 * L))) (by omega) hpcc4 dec_1165 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_c4, (hrc4 .x18 (by decide)).trans ((hrc3 .x18 (by decide)).trans ((hrc2 .x18 (by decide)).trans ((hrc1 .x18 (by decide)).trans ((hcs_t7 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)))), show (38#64 : BitVec 64) = BitVec.ofNat 64 38 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨c6, rc6, hpcc6, hmc6, hx11_c6, hrc6⟩ := step_alu_ex (regions := regions) (s := c5) (idx := 1166) (rd := .x11) (val := BitVec.ofNat 64 (tb + 38 * (8 * L))) (by omega) hpcc5 dec_1166 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc5 .x22 (by decide)).trans ((hrc4 .x22 (by decide)).trans ((hrc3 .x22 (by decide)).trans ((hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans ((hcs_t7 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22))))), hx11_c5, bv64_add]) (by decide)
  obtain ⟨c7, rc7, hpcc7, hmc7, hx12_c7, hrc7⟩ := step_alu_ex (regions := regions) (s := c6) (idx := 1167) (rd := .x12) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpcc6 dec_1167 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc6 .x9 (by decide)).trans ((hrc5 .x9 (by decide)).trans ((hrc4 .x9 (by decide)).trans ((hrc3 .x9 (by decide)).trans ((hrc2 .x9 (by decide)).trans ((hrc1 .x9 (by decide)).trans ((hcs_t7 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)))))), bv64_slli1 (by omega)]) (by decide)
  obtain ⟨c8, rc8, hpcc8, hmc8, hx1_c8, hrc8⟩ := step_jal_ex (regions := regions) (s := c7) (idx := 1168) (target := lbl_bi_cmp_s) (by omega) hpcc7 dec_1168 (pc_jal_bwd (off := 2093204) (by decide) (by decide) (by omega) (by simp [lbl_bi_cmp_s])) (by decide)
  have hmc8_t7 : c8.mem = t7.mem := hmc8.trans (hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1))))))
  obtain ⟨cmp, rcmp, hpccmp, hmcmp, hregcmp, hx10_cmp⟩ :=
    run_bi_cmp_s h_llld.toRead h_lllr.toRead (by omega) (by omega) (by omega) hpcc8 hx1_c8
      ((hrc8 .x10 (by decide)).trans ((hrc7 .x10 (by decide)).trans ((hrc6 .x10 (by decide)).trans ((hrc5 .x10 (by decide)).trans ((hrc4 .x10 (by decide)).trans hx10_c3)))))
      ((hrc8 .x11 (by decide)).trans ((hrc7 .x11 (by decide)).trans hx11_c6))
      ((hrc8 .x12 (by decide)).trans hx12_c7)
  have hcs_cmp : ∀ r, IsCalleeSaved r → r ≠ .x1 → cmp.getReg r = t4.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregcmp r hn.1 hn.2.1).trans ((hrc8 r h1).trans ((hrc7 r hn.2.2.2).trans ((hrc6 r hn.2.2.1).trans ((hrc5 r hn.2.2.1).trans ((hrc4 r hn.2.2.1).trans ((hrc3 r hn.2.1).trans ((hrc2 r hn.2.1).trans ((hrc1 r hn.2.1).trans (hcs_t7 r hr h1)))))))))
  let lhsV : Int := (100 : Int) * (bD G (i + 1) * bD G (i - 1))
  let rhsV : Int := (92 : Int) * bD G i ^ 2 - (100 : Int) * minorB G (i - 1) i (i - 1) ^ 2
  have hmc_eq : cmp.mem = t7.mem := hmcmp.trans hmc8_t7
  have hx10_cmp' : cmp.getReg .x10 = (if lhsV < rhsV then BitVec.ofInt 64 (-1) else if rhsV < lhsV then 1#64 else 0#64) := by
    have hL' : getS c8 (tb + 36 * (8 * L)) (2 * L) = lhsV := by
      rw [show getS c8 (tb + 36 * (8 * L)) (2 * L) = getS t7 (tb + 36 * (8 * L)) (2 * L) from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmc8_t7],
          show getS t7 (tb + 36 * (8 * L)) (2 * L) = getS t6 (tb + 36 * (8 * L)) (2 * L) from getS_congr fun l hl => by
            let a := tb + 36 * (8 * L) + 8 * l
            change rdW t7 a = rdW t6 a
            rw [hmemt7.rdW_eq (by omega) (Or.inl (by omega)), show rdW w9 a = rdW t6 a by simp [rdW, MachineState.getMem, hmw9_t6]], hLLLD_t6]
    have hR' : getS c8 (tb + 38 * (8 * L)) (2 * L) = rhsV := by
      rw [show getS c8 (tb + 38 * (8 * L)) (2 * L) = getS t7 (tb + 38 * (8 * L)) (2 * L) from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmc8_t7], hLLLR2]
    rw [hx10_cmp, hL', hR']
  have hmem_cmp_t4 : MemExcept t4 cmp (LLLMod bBase mBase k L sb tb) :=
    (MemExcept.of_mem_eq hmu12_t4 _).trans ((hmemt5.mono fun _ ha => mulsMod_to_lllMod ⟨le_rfl, by omega⟩ ha).trans
      ((MemExcept.of_mem_eq hmv7_t5 _).trans ((MemExcept.of_memOnlyIn hmemt6 fun a h1 h2 => Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))).trans
        ((MemExcept.of_mem_eq hmw9_t6 _).trans ((MemExcept.of_memOnlyIn hmemt7 fun a h1 h2 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))) |>.trans (MemExcept.of_mem_eq hmc_eq _))))))
  have h64_cmp : rdW cmp (sb + 64) = BitVec.ofNat 64 i := by
    let a := sb + 64
    change rdW cmp a = _
    rw [show rdW cmp a = rdW t7 a by simp [rdW, MachineState.getMem, hmc_eq],
        hmemt7.rdW_eq (by omega) (htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
        show rdW w9 a = rdW t6 a by simp [rdW, MachineState.getMem, hmw9_t6],
        hmemt6.rdW_eq (by omega) (htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
        show rdW v7 a = rdW t5 a by simp [rdW, MachineState.getMem, hmv7_t5],
        hmemt5 a (by omega) (by rintro (h' | h' | h') <;> simp only [InRange, MulsHdr] at h' <;> rcases htb_hdr with h | h <;> omega),
        show rdW u12 a = rdW t4 a by simp [rdW, MachineState.getMem, hmu12_t4], h64_t4]
  have htone_cmp : getS cmp (tb + 30 * (8 * L)) L = 1 := by
    rw [show getS cmp (tb + 30 * (8 * L)) L = getS t4 (tb + 30 * (8 * L)) L from getS_congr fun l hl => by
      let a := tb + 30 * (8 * L) + 8 * l
      change rdW cmp a = rdW t4 a
      rw [show rdW cmp a = rdW t7 a by simp [rdW, MachineState.getMem, hmc_eq],
          hmemt7.rdW_eq (by omega) (Or.inl (by omega)),
          show rdW w9 a = rdW t6 a by simp [rdW, MachineState.getMem, hmw9_t6],
          hmemt6.rdW_eq (by omega) (Or.inr (by omega)),
          show rdW v7 a = rdW t5 a by simp [rdW, MachineState.getMem, hmv7_t5],
          hmemt5 a (by omega) (by rintro (h' | h' | h') <;> simp only [InRange, MulsHdr] at h' <;> rcases htb_hdr with h | h <;> omega),
          show rdW u12 a = rdW t4 a by simp [rdW, MachineState.getMem, hmu12_t4]], htone_t4]
  have hB_cmp : readB cmp bBase k = B := by
    funext r c
    have hrc := bAddr_le_end (bBase := bBase) r.isLt c.isLt
    have hge : bBase ≤ bAddr bBase k r.val c.val := Nat.le_add_right _ _
    let a := bAddr bBase k r.val c.val
    change (rdW cmp a).toInt = _
    rw [show rdW cmp a = rdW t7 a by simp [rdW, MachineState.getMem, hmc_eq],
        hmemt7.rdW_eq (by omega) (hb_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))),
        show rdW w9 a = rdW t6 a by simp [rdW, MachineState.getMem, hmw9_t6],
        hmemt6.rdW_eq (by omega) (hb_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))),
        show rdW v7 a = rdW t5 a by simp [rdW, MachineState.getMem, hmv7_t5],
        hmemt5 a (by omega) (by rintro (h' | h' | h') <;> simp only [InRange, MulsHdr] at h' <;> rcases hb_tb with h1 | h1 <;> rcases hb_hdr with h2 | h2 <;> omega),
        show rdW u12 a = rdW t4 a by simp [rdW, MachineState.getMem, hmu12_t4]]
    exact congrFun (congrFun hB_t4 r) c
  have hM_cmp : ∀ r c, r < k → c ≤ r → getS cmp (triAddr mBase L r c) L = minorB (gramMat B) c r c := by
    intro r c hr hc
    have hge := triAddr_ge mBase L r c
    have hle := triAddr_le_end (mBase := mBase) (L := L) hr hc
    have hm_end : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by
      have h := hm_lt; rwa [show 8 * (k * (k + 1) / 2 * L) = k * (k + 1) / 2 * (8 * L) by ring] at h
    rw [show getS cmp (triAddr mBase L r c) L = getS t4 (triAddr mBase L r c) L from getS_congr fun l hl => by
      let a := triAddr mBase L r c + 8 * l
      change rdW cmp a = rdW t4 a
      rw [show rdW cmp a = rdW t7 a by simp [rdW, MachineState.getMem, hmc_eq],
          hmemt7.rdW_eq (by omega) (hm_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))),
          show rdW w9 a = rdW t6 a by simp [rdW, MachineState.getMem, hmw9_t6],
          hmemt6.rdW_eq (by omega) (hm_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))),
          show rdW v7 a = rdW t5 a by simp [rdW, MachineState.getMem, hmv7_t5],
          hmemt5 a (by omega) (by rintro (h' | h' | h') <;> simp only [InRange, MulsHdr] at h' <;> rcases hm_tb with h1 | h1 <;> rcases hm_hdr with h2 | h2 <;> omega),
          show rdW u12 a = rdW t4 a by simp [rdW, MachineState.getMem, hmu12_t4]], hM_t4 r c hr hc]
  have r_p2 :=
    ((((GuardedRunsLe.of_exact (((((((((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6).thenDo ru7).thenDo ru8).thenDo ru9).thenDo ru10).thenDo ru11).thenDo ru12)).thenDo rt5).thenDo
      ((GuardedRunsLe.of_exact ((((((rv1.thenDo rv2).thenDo rv3).thenDo rv4).thenDo rv5).thenDo rv6).thenDo rv7)).thenDo rt6)).thenDo
      (((GuardedRunsLe.of_exact ((((((((rw1.thenDo rw2).thenDo rw3).thenDo rw4).thenDo rw5).thenDo rw6).thenDo rw7).thenDo rw8).thenDo rw9)).thenDo rt7).thenDo
        ((GuardedRunsLe.of_exact (((((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rc6).thenDo rc7).thenDo rc8)).thenDo rcmp)))
  exact ⟨cmp, r_p2.mono (by simp only [cLov2]; omega) (by simp only [instructionCycles, cLov2]; omega),
    hpccmp, hcs_cmp, hmem_cmp_t4, hx10_cmp', h64_cmp, htone_cmp, hB_cmp, hM_cmp⟩

/-- Lovász test + swap/increment step `lll_lov` (1065..1197). -/
theorem lll_lov_step {regions : MemoryRegions} {bBase mBase k L sb tb i : Nat}
    {B0 : Fin k → Fin k → Int}
    (hb : BufOk regions bBase (k * k) true)
    (hm : BufOk regions mBase (k * (k + 1) / 2 * L) true)
    (h_ta : BufOk regions tb (2 * L) true)
    (h_tb : BufOk regions (tb + 2 * (8 * L)) (2 * L) true)
    (h_sa : BufOk regions (tb + 9 * (8 * L)) L true)
    (h_sb : BufOk regions (tb + 10 * (8 * L)) L true)
    (h_tone : BufOk regions (tb + 30 * (8 * L)) L false)
    (h_tdm : BufOk regions (tb + 31 * (8 * L)) L true)
    (h_llld : BufOk regions (tb + 36 * (8 * L)) (2 * L) true)
    (h_lllr : BufOk regions (tb + 38 * (8 * L)) (2 * L) true)
    (hhdr : HdrOk regions sb)
    (hL6 : L = 6) (hi1 : 1 ≤ i) (hik : i < k) (hk8 : k ≤ 8)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 45 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 256 ≤ bBase)
    (hb_m : bBase + 8 * (k * k) ≤ mBase ∨ mBase + k * (k + 1) / 2 * (8 * L) ≤ bBase)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 45 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 256 ≤ mBase)
    (htb_hdr : tb + 45 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1065))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 bBase)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 mBase)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 92)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 100)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 (8 * k))
    (h64 : rdW s (sb + 64) = BitVec.ofNat 64 i)
    (htone : getS s (tb + 30 * (8 * L)) L = 1)
    (hlat : SameRowLat B0 (readB s bBase k))
    (hdsq : (Matrix.of (readB s bBase k)).det ^ 2 = (Matrix.of B0).det ^ 2)
    (hdet : (Matrix.of (readB s bBase k)).det ≠ 0)
    (hgs : ∀ t (ht : t < k), gsSqQ (readB s bBase k) t ht ≤ (2 : ℚ) ^ 39)
    (hred : ∀ a b, 1 ≤ a → a ≤ i → b < a →
      2 * |minorB (gramMat (readB s bBase k)) b a b| ≤ bD (gramMat (readB s bBase k)) (b + 1))
    (hlov : ∀ a, 1 ≤ a → a < i →
      (92 : Int) * bD (gramMat (readB s bBase k)) a ^ 2 -
        (100 : Int) * minorB (gramMat (readB s bBase k)) (a - 1) a (a - 1) ^ 2 ≤
        (100 : Int) * (bD (gramMat (readB s bBase k)) (a + 1) * bD (gramMat (readB s bBase k)) (a - 1)))
    (hrows : ∀ r (hr : r < k), rowSqQ (readB s bBase k) r hr ≤ 3 * (2 : ℚ) ^ 39)
    (hM : ∀ r c, r < k → c ≤ r →
      getS s (triAddr mBase L r c) L = minorB (gramMat (readB s bBase k)) c r c) :
    ∃ (sf : State) (swapped : Bool) (i' : Nat),
      GuardedRunsLe regions s sf (cLov k L) (cLov k L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * (if swapped then 1934 else 1005)) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (LLLMod bBase mBase k L sb tb) ∧
      1 ≤ i' ∧ i' ≤ k ∧
      rdW sf (sb + 64) = BitVec.ofNat 64 i' ∧
      getS sf (tb + 30 * (8 * L)) L = 1 ∧
      SameRowLat B0 (readB sf bBase k) ∧
      (Matrix.of (readB sf bBase k)).det ^ 2 = (Matrix.of B0).det ^ 2 ∧
      (Matrix.of (readB sf bBase k)).det ≠ 0 ∧
      (∀ t (ht : t < k), gsSqQ (readB sf bBase k) t ht ≤ (2 : ℚ) ^ 39) ∧
      (∀ a b, 1 ≤ a → a < i' → b < a →
        2 * |minorB (gramMat (readB sf bBase k)) b a b| ≤ bD (gramMat (readB sf bBase k)) (b + 1)) ∧
      (∀ a, 1 ≤ a → a < i' →
        (92 : Int) * bD (gramMat (readB sf bBase k)) a ^ 2 -
          (100 : Int) * minorB (gramMat (readB sf bBase k)) (a - 1) a (a - 1) ^ 2 ≤
          (100 : Int) * (bD (gramMat (readB sf bBase k)) (a + 1) * bD (gramMat (readB sf bBase k)) (a - 1))) ∧
      (∀ r (hr : r < k), rowSqQ (readB sf bBase k) r hr ≤ 3 * (2 : ℚ) ^ 39) ∧
      (if swapped then
          i' = max 1 (i - 1) ∧
          (100 : Int) * lllPhi (gramMat (readB sf bBase k)) < (92 : Int) * lllPhi (gramMat (readB s bBase k))
       else
          i' = i + 1 ∧ readB sf bBase k = readB s bBase k) ∧
      (swapped = false → ∀ r c, r < k → c ≤ r →
        getS sf (triAddr mBase L r c) L = minorB (gramMat (readB sf bBase k)) c r c) := by
  let B := readB s bBase k
  let G := gramMat B
  let lhsV : Int := (100 : Int) * (bD G (i + 1) * bD G (i - 1))
  let rhsV : Int := (92 : Int) * bD G i ^ 2 - (100 : Int) * minorB G (i - 1) i (i - 1) ^ 2
  have hh_lt := hhdr.lt_pow64; have hb_lt := hb.lt_pow64
  have h64r := hhdr.toRead.word (show 8 < 32 by decide)
  have h64w := hhdr.word (show 8 < 32 by decide)
  have hk20 : k < 2 ^ 20 := by omega
  obtain ⟨t4, rt4_p1, hpct4, hcs_t4, hmem_t4_s, h64_t4, htone_t4, hB_t4, hM_t4, hLLLD_t4, hLLLR1⟩ :=
    lll_lov_part1 hb hm h_ta h_tb h_sa h_sb h_tone h_tdm h_llld h_lllr hhdr hL6 hi1 hik hk8
      hb_tb hb_hdr hm_tb hm_hdr htb_hdr hpc hx9 hx18 hx21 hx22 hx24 hx25 hx26 h64 htone hdet hgs hrows hM
  obtain ⟨cmp, rcmp_p2, hpccmp, hcs_cmp_t4, hmem_cmp_t4, hx10_cmp', h64_cmp, htone_cmp, hB_cmp, hM_cmp⟩ :=
    lll_lov_part2 hb hm h_ta h_tb h_sa h_sb h_tone h_llld h_lllr hhdr hL6 hi1 hik hk8
      hb_tb hb_hdr hm_tb hm_hdr htb_hdr hpct4
      ((hcs_t4 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
      ((hcs_t4 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
      ((hcs_t4 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
      ((hcs_t4 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
      ((hcs_t4 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
      ((hcs_t4 .x26 (by simp [IsCalleeSaved]) (by decide)).trans hx26)
      h64_t4 htone_t4 hB_t4 hdet hgs hrows hM_t4 hLLLD_t4 hLLLR1
  have hcs_cmp : ∀ r, IsCalleeSaved r → r ≠ .x1 → cmp.getReg r = s.getReg r := fun r hr h1 =>
    (hcs_cmp_t4 r hr h1).trans (hcs_t4 r hr h1)
  have hmem_cmp_s : MemExcept s cmp (LLLMod bBase mBase k L sb tb) := hmem_t4_s.trans hmem_cmp_t4
  have r_pre_all := rt4_p1.thenDo rcmp_p2
  have h21_cmp := (hcs_cmp .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
  -- 1169..1197: branch lhs < rhs -> swap; else i + 1
  by_cases hfail : lhsV < rhsV
  · -- Swap branch: 1169..1186..1193
    have hslt_t : (cmp.getReg .x10).slt 0#64 = true := by rw [hx10_cmp', ite_eq_left hfail]; decide
    obtain ⟨b1, rb1, hpcb1, hmb1, hrb1⟩ := step_br_ex (regions := regions) (s := cmp) (idx := 1169) (target := 1170) (by omega) hpccmp dec_1169 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [getReg_x0, hslt_t]; simp only [not_true_eq_false, ite_false, hpccmp]; exact congrArg cmp.setPC (pc_add4 1169))
    have hcs_b1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → b1.getReg r = s.getReg r := fun r hr h1 => (hrb1 r).trans (hcs_cmp r hr h1)
    obtain ⟨x1, rx1, hpcx1, hmx1, hx5_x1, hrx1⟩ := step_ld_ex (regions := regions) (s := b1) (idx := 1170) (addr := sb + 64) (by omega) hpcb1 dec_1170 (by rw [(hcs_b1 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
    have h64_x1 : x1.getReg .x5 = BitVec.ofNat 64 i := hx5_x1.trans (by simp [rdW, MachineState.getMem, hmb1]; exact h64_cmp)
    obtain ⟨x2, rx2, hpcx2, hmx2, hx6_x2, hrx2⟩ := step_alu_ex (regions := regions) (s := x1) (idx := 1171) (rd := .x6) (val := BitVec.ofNat 64 (i - 1)) (by omega) hpcx1 dec_1171 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h64_x1, bv64_add_4095_eq hi1 (by omega)]) (by decide)
    obtain ⟨x3, rx3, hpcx3, hmx3, hx7_x3, hrx3⟩ := step_alu_ex (regions := regions) (s := x2) (idx := 1172) (rd := .x7) (val := BitVec.ofNat 64 (i * (8 * k))) (by omega) hpcx2 dec_1172 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrx2 .x5 (by decide)).trans h64_x1, (hrx2 .x27 (by decide)).trans ((hrx1 .x27 (by decide)).trans ((hcs_b1 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)), ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨x4, rx4, hpcx4, hmx4, hx7_x4, hrx4⟩ := step_alu_ex (regions := regions) (s := x3) (idx := 1173) (rd := .x7) (val := BitVec.ofNat 64 (bBase + i * (8 * k))) (by omega) hpcx3 dec_1173 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrx3 .x19 (by decide)).trans ((hrx2 .x19 (by decide)).trans ((hrx1 .x19 (by decide)).trans ((hcs_b1 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19))), hx7_x3, bv64_add]) (by decide)
    obtain ⟨x5, rx5, hpcx5, hmx5, hx28_x5, hrx5⟩ := step_alu_ex (regions := regions) (s := x4) (idx := 1174) (rd := .x28) (val := BitVec.ofNat 64 ((i - 1) * (8 * k))) (by omega) hpcx4 dec_1174 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrx4 .x6 (by decide)).trans ((hrx3 .x6 (by decide)).trans hx6_x2), (hrx4 .x27 (by decide)).trans ((hrx3 .x27 (by decide)).trans ((hrx2 .x27 (by decide)).trans ((hrx1 .x27 (by decide)).trans ((hcs_b1 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)))), ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨x6, rx6, hpcx6, hmx6, hx28_x6, hrx6⟩ := step_alu_ex (regions := regions) (s := x5) (idx := 1175) (rd := .x28) (val := BitVec.ofNat 64 (bBase + (i - 1) * (8 * k))) (by omega) hpcx5 dec_1175 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrx5 .x19 (by decide)).trans ((hrx4 .x19 (by decide)).trans ((hrx3 .x19 (by decide)).trans ((hrx2 .x19 (by decide)).trans ((hrx1 .x19 (by decide)).trans ((hcs_b1 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19))))), hx28_x5, bv64_add]) (by decide)
    obtain ⟨x7, rx7, hpcx7, hmx7, hx29_x7, hrx7⟩ := step_alu_ex (regions := regions) (s := x6) (idx := 1176) (rd := .x29) (val := 0#64) (by omega) hpcx6 dec_1176 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
    have hmx7_cmp : x7.mem = cmp.mem := hmx7.trans (hmx6.trans (hmx5.trans (hmx4.trans (hmx3.trans (hmx2.trans (hmx1.trans hmb1))))))
    obtain ⟨sw, rsw, hpcsw, hregsw, hmemsw, hBsw⟩ :=
      lll_sw_loop (B0 := B) hb hi1 hik hk20 k 0 x7 (by omega)
        (by have : readB x7 bBase k = readB cmp bBase k := by funext r c; simp [readB, rdW, MachineState.getMem, hmx7_cmp]
            rw [this, hB_cmp]; funext r c; simp only [Nat.not_lt_zero, ite_false]; rfl) hpcx7
        ((hrx7 .x7 (by decide)).trans ((hrx6 .x7 (by decide)).trans ((hrx5 .x7 (by decide)).trans hx7_x4)))
        ((hrx7 .x8 (by decide)).trans ((hrx6 .x8 (by decide)).trans ((hrx5 .x8 (by decide)).trans ((hrx4 .x8 (by decide)).trans ((hrx3 .x8 (by decide)).trans ((hrx2 .x8 (by decide)).trans ((hrx1 .x8 (by decide)).trans ((hcs_b1 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8))))))))
        ((hrx7 .x28 (by decide)).trans hx28_x6) hx29_x7
    have hcs_sw : ∀ r, IsCalleeSaved r → r ≠ .x1 → sw.getReg r = s.getReg r := fun r hr h1 => by
      have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregsw r hr h1).trans ((hrx7 r hn.2.2.2.2).trans ((hrx6 r hn.2.2.2.1).trans ((hrx5 r hn.2.2.2.1).trans ((hrx4 r hn.2.2.1).trans ((hrx3 r hn.2.2.1).trans ((hrx2 r hn.2.1).trans ((hrx1 r hn.1).trans (hcs_b1 r hr h1))))))))
    have h21_sw := (hcs_sw .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
    have h64_sw : rdW sw (sb + 64) = BitVec.ofNat 64 i := by
      rw [hmemsw.rdW_eq (by omega) (hb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
          show rdW x7 (sb + 64) = rdW cmp (sb + 64) by simp [rdW, MachineState.getMem, hmx7_cmp], h64_cmp]
    -- 1187..1193: i' = max 1 (i - 1), j 1005
    obtain ⟨n1, rn1, hpcn1, hmn1, hx5_n1, hrn1⟩ := step_ld_ex (regions := regions) (s := sw) (idx := 1187) (addr := sb + 64) (by omega) hpcsw dec_1187 (by rw [h21_sw, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
    obtain ⟨n2, rn2, hpcn2, hmn2, hx5_n2, hrn2⟩ := step_alu_ex (regions := regions) (s := n1) (idx := 1188) (rd := .x5) (val := BitVec.ofNat 64 (i - 1)) (by omega) hpcn1 dec_1188 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_n1, h64_sw, bv64_add_4095_eq hi1 (by omega)]) (by decide)
    obtain ⟨n3, rn3, hpcn3, hmn3, hx6_n3, hrn3⟩ := step_alu_ex (regions := regions) (s := n2) (idx := 1189) (rd := .x6) (val := 1#64) (by omega) hpcn2 dec_1189 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
    have hset : ∃ n4 : State, GuardedRunsLe regions n3 n4 2 2 ∧ n4.pc = BitVec.ofNat 64 (4096 + 4 * 1192) ∧
        n4.mem = sw.mem ∧ n4.getReg .x5 = BitVec.ofNat 64 (max 1 (i - 1)) ∧
        (∀ r, r ≠ .x5 → n4.getReg r = n3.getReg r) := by
      have hmn3_sw : n3.mem = sw.mem := hmn3.trans (hmn2.trans hmn1)
      by_cases hge1 : 1 ≤ i - 1
      · obtain ⟨f1, rf1, hpcf1, hmf1, hrf1⟩ := step_br_ex (regions := regions) (s := n3) (idx := 1190) (target := 1192) (by omega) hpcn3 dec_1190 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [(hrn3 .x5 (by decide)).trans hx5_n2, hx6_n3, bv64_bge_true_nat hge1 (by omega)]; simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpcn3]
              rw [show (8 : BitVec 13) = BitVec.ofNat 13 8 from rfl]
              exact congrArg n3.setPC (pc_branch_fwd (idx := 1190) (target := 1192) (off := 8) (by decide) (by decide)))
        exact ⟨f1, (GuardedRunsLe.of_exact rf1).mono (by omega) (by omega), hpcf1, hmf1.trans hmn3_sw,
          by rw [hrf1 .x5, (hrn3 .x5 (by decide)).trans hx5_n2, max_eq_right hge1], fun r _ => hrf1 r⟩
      · have hlt1 : i - 1 < 1 := by omega
        obtain ⟨f1, rf1, hpcf1, hmf1, hrf1⟩ := step_br_ex (regions := regions) (s := n3) (idx := 1190) (target := 1191) (by omega) hpcn3 dec_1190 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [(hrn3 .x5 (by decide)).trans hx5_n2, hx6_n3, bv64_bge_false_nat hlt1 (by omega)]; simp only [not_true_eq_false, ite_false, hpcn3]; exact congrArg n3.setPC (pc_add4 1190))
        obtain ⟨f2, rf2, hpcf2, hmf2, hx5_f2, hrf2⟩ := step_alu_ex (regions := regions) (s := f1) (idx := 1191) (rd := .x5) (val := 1#64) (by omega) hpcf1 dec_1191 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
        exact ⟨f2, (GuardedRunsLe.of_exact (rf1.thenDo rf2)).mono (by omega) (by simp only [instructionCycles]; omega), hpcf2, hmf2.trans (hmf1.trans hmn3_sw),
          by rw [hx5_f2, max_eq_left (by omega)], fun r hr => (hrf2 r hr).trans (hrf1 r)⟩
    obtain ⟨n4, rn4, hpcn4, hmn4_sw, hx5_n4, hrn4⟩ := hset
    obtain ⟨n5, rn5, hpcn5, hwrn5, hfrn5, hrn5⟩ := step_sd_ex (regions := regions) (s := n4) (idx := 1192) (addr := sb + 64) (by omega) hpcn4 dec_1192 (by rw [(hrn4 .x21 (by decide)).trans ((hrn3 .x21 (by decide)).trans ((hrn2 .x21 (by decide)).trans ((hrn1 .x21 (by decide)).trans h21_sw))), show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64w.1 h64w.2.1 h64w.2.2
    obtain ⟨n6, rn6, hpcn6, hmn6, hrn6⟩ := step_j_ex (regions := regions) (s := n5) (idx := 1193) (target := 1934) (by omega) hpcn5 dec_1193 (pc_jal_fwd (off := 2964) (by decide) (by decide))
    let B' := rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩
    have hne_ij : (⟨i - 1, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have hdet' : (Matrix.of B').det = -(Matrix.of B).det := det_rowSwap B hne_ij
    have hB'_n6 : readB n6 bBase k = B' := by
      funext r c
      have hrc := bAddr_le_end (bBase := bBase) r.isLt c.isLt
      have hge : bBase ≤ bAddr bBase k r.val c.val := Nat.le_add_right _ _
      let a := bAddr bBase k r.val c.val
      change (rdW n6 a).toInt = _
      rw [show rdW n6 a = rdW n5 a by simp [rdW, MachineState.getMem, hmn6],
          hfrn5 a (by omega) (hb_hdr.elim (fun h => by omega) (fun h => by omega)),
          show rdW n4 a = rdW sw a by simp [rdW, MachineState.getMem, hmn4_sw]]
      exact congrFun (congrFun hBsw r) c
    have hgs' : ∀ t (ht : t < k), gsSqQ B' t ht ≤ (2 : ℚ) ^ 39 := fun t ht =>
      (gsSqQ_rowSwap_adj_le B hdet hi1 hik (delta_num := 92) (delta_den := 100) (by decide) (by decide) hfail ht).trans
        (max_le (hgs (i - 1) (by omega)) (hgs t ht))
    have hrows' : ∀ r (hr : r < k), rowSqQ B' r hr ≤ 3 * (2 : ℚ) ^ 39 := fun r hr => by
      let idx : Fin k := Equiv.swap (⟨i - 1, by omega⟩ : Fin k) ⟨i, hik⟩ ⟨r, hr⟩
      have h := hrows idx.val idx.isLt
      simpa [rowSqQ, gsDot, B', rowSwap, idx] using h
    have hsw_lt : ∀ u : Fin k, u.val < i - 1 → Equiv.swap (⟨i - 1, by omega⟩ : Fin k) ⟨i, hik⟩ u = u := fun u hu =>
      Equiv.swap_apply_of_ne_of_ne
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    have hred' : ∀ a b, 1 ≤ a → a < max 1 (i - 1) → b < a →
        2 * |minorB (gramMat B') b a b| ≤ bD (gramMat B') (b + 1) := fun a b ha1 ha hba => by
      have ha_lt : a < i - 1 := by omega
      have hminor_eq : minorB (gramMat B') b a b = minorB (gramMat B) b a b := by
        simp only [minorB, (show b ≤ k by omega), (show a < k by omega), (show b < k by omega), and_self, dite_true]
        congr 1; ext x y
        simp only [borderSub, gramMat_rowSwap, Matrix.of_apply, B']
        rw [hsw_lt _ (by split_ifs <;> dsimp <;> omega), hsw_lt _ (by split_ifs <;> dsimp <;> omega)]
      rw [hminor_eq, bD_rowSwap_adj_ne B hi1 hik (by omega) (by omega)]
      exact hred a b ha1 (by omega) hba
    have hlov' : ∀ a, 1 ≤ a → a < max 1 (i - 1) →
        (92 : Int) * bD (gramMat B') a ^ 2 - (100 : Int) * minorB (gramMat B') (a - 1) a (a - 1) ^ 2 ≤
          (100 : Int) * (bD (gramMat B') (a + 1) * bD (gramMat B') (a - 1)) := fun a ha1 ha => by
      have ha_lt : a < i - 1 := by omega
      have hminor_eq : minorB (gramMat B') (a - 1) a (a - 1) = minorB (gramMat B) (a - 1) a (a - 1) := by
        simp only [minorB, (show a - 1 ≤ k by omega), (show a < k by omega), (show a - 1 < k by omega), and_self, dite_true]
        congr 1; ext x y
        simp only [borderSub, gramMat_rowSwap, Matrix.of_apply, B']
        rw [hsw_lt _ (by split_ifs <;> dsimp <;> omega), hsw_lt _ (by split_ifs <;> dsimp <;> omega)]
      rw [hminor_eq, bD_rowSwap_adj_ne B hi1 hik (by omega) (by omega),
          bD_rowSwap_adj_ne B hi1 hik (by omega) (by omega),
          bD_rowSwap_adj_ne B hi1 hik (by omega) (by omega)]
      exact hlov a ha1 (by omega)
    have hmem_n6_cmp : MemExcept cmp n6 (LLLMod bBase mBase k L sb tb) :=
      (MemExcept.of_mem_eq hmx7_cmp _).trans ((MemExcept.of_memOnlyIn hmemsw fun a h1 h2 => Or.inl ⟨h1, h2⟩).trans
        ((MemExcept.of_mem_eq hmn4_sw _).trans
          (fun a ha hn => by
            rw [show rdW n6 a = rdW n5 a by simp [rdW, MachineState.getMem, hmn6], hfrn5 a ha (by
              simp only [LLLHdr] at hn; omega)])))
    have hcs_n6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → n6.getReg r = s.getReg r := fun r hr h1 => by
      have hn : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrn6 r).trans ((hrn5 r).trans ((hrn4 r hn.1).trans ((hrn3 r hn.2).trans ((hrn2 r hn.1).trans ((hrn1 r hn.1).trans (hcs_sw r hr h1))))))
    have r_tail := ((((GuardedRunsLe.of_exact (((((((rb1.thenDo rx1).thenDo rx2).thenDo rx3).thenDo rx4).thenDo rx5).thenDo rx6).thenDo rx7)).thenDo rsw).thenDo
      (GuardedRunsLe.of_exact ((rn1.thenDo rn2).thenDo rn3))).thenDo rn4).thenDo (GuardedRunsLe.of_exact (rn5.thenDo rn6))
    refine ⟨n6, true, max 1 (i - 1), (r_pre_all.thenDo r_tail).mono (by simp only [cLov]; omega) (by simp only [instructionCycles, cLov]; omega),
      hpcn6, hcs_n6, hmem_cmp_s.trans hmem_n6_cmp, le_max_left _ _, by omega,
      by rw [show rdW n6 (sb + 64) = rdW n5 (sb + 64) by simp [rdW, MachineState.getMem, hmn6], hwrn5, hx5_n4],
      by rw [show getS n6 (tb + 30 * (8 * L)) L = getS cmp (tb + 30 * (8 * L)) L from getS_congr fun l hl => hmem_n6_cmp _ (by have := h_tone.lt_pow64; omega) (by simp only [LLLMod, LLLHdr, BareissHdr, InRange]; rcases hb_tb with h1|h1 <;> rcases hm_tb with h2|h2 <;> rcases htb_hdr with h3|h3 <;> omega), htone_cmp],
      by rw [hB'_n6]; exact sameRowLat_trans hlat (sameRowLat_rowSwap B _ _),
      by rw [hB'_n6, hdet', neg_sq]; exact hdsq,
      by rw [hB'_n6, hdet']; exact neg_ne_zero.mpr hdet,
      by rw [hB'_n6]; exact hgs', by rw [hB'_n6]; exact hred', by rw [hB'_n6]; exact hlov', by rw [hB'_n6]; exact hrows',
      by simp only [ite_true]; exact ⟨trivial, by rw [hB'_n6]; exact lll_swap_decreases_phi B hdet hi1 hik (delta_num := 92) (delta_den := 100) (by decide) hfail⟩, by intro h; contradiction⟩
  · -- No-swap branch: 1169 -> 1194..1197 (i' = i + 1)
    have hslt_f : (cmp.getReg .x10).slt 0#64 = false := by
      rw [hx10_cmp', ite_eq_right hfail]; split_ifs <;> decide
    obtain ⟨b1, rb1, hpcb1, hmb1, hrb1⟩ := step_br_ex (regions := regions) (s := cmp) (idx := 1169) (target := 1194) (by omega) hpccmp dec_1169 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [getReg_x0, hslt_f]; simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpccmp]
          rw [show (100 : BitVec 13) = BitVec.ofNat 13 100 from rfl]
          exact congrArg cmp.setPC (pc_branch_fwd (idx := 1169) (target := 1194) (off := 100) (by decide) (by decide)))
    have h21_b1 := (hrb1 .x21).trans h21_cmp
    obtain ⟨n1, rn1, hpcn1, hmn1, hx5_n1, hrn1⟩ := step_ld_ex (regions := regions) (s := b1) (idx := 1194) (addr := sb + 64) (by omega) hpcb1 dec_1194 (by rw [h21_b1, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
    obtain ⟨n2, rn2, hpcn2, hmn2, hx5_n2, hrn2⟩ := step_alu_ex (regions := regions) (s := n1) (idx := 1195) (rd := .x5) (val := BitVec.ofNat 64 (i + 1)) (by omega) hpcn1 dec_1195 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_n1, show rdW b1 (sb + 64) = rdW cmp (sb + 64) by simp [rdW, MachineState.getMem, hmb1], h64_cmp, bv64_add_one (by omega)]) (by decide)
    obtain ⟨n3, rn3, hpcn3, hwrn3, hfrn3, hrn3⟩ := step_sd_ex (regions := regions) (s := n2) (idx := 1196) (addr := sb + 64) (by omega) hpcn2 dec_1196 (by rw [(hrn2 .x21 (by decide)).trans ((hrn1 .x21 (by decide)).trans h21_b1), show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64w.1 h64w.2.1 h64w.2.2
    obtain ⟨n4, rn4, hpcn4, hmn4, hrn4⟩ := step_j_ex (regions := regions) (s := n3) (idx := 1197) (target := 1005) (by omega) hpcn3 dec_1197 (pc_jal_bwd (off := 2096384) (by decide) (by decide) (by omega) (by decide))
    have hmem_n4_cmp : MemExcept cmp n4 (fun a => a = sb + 64) := fun a ha hn => by
      rw [show rdW n4 a = rdW n3 a by simp [rdW, MachineState.getMem, hmn4], hfrn3 a ha (by omega)]; simp [rdW, MachineState.getMem, hmn2, hmn1, hmb1]
    have hB_n4 : readB n4 bBase k = B := by
      funext r c
      have hrc := bAddr_le_end (bBase := bBase) r.isLt c.isLt
      have hge : bBase ≤ bAddr bBase k r.val c.val := Nat.le_add_right _ _
      let a := bAddr bBase k r.val c.val
      change (rdW n4 a).toInt = _
      rw [hmem_n4_cmp a (by omega) (hb_hdr.elim (fun h => by omega) (fun h => by omega))]
      exact congrFun (congrFun hB_cmp r) c
    have hcs_n4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → n4.getReg r = s.getReg r := fun r hr h1 => by
      have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrn4 r).trans ((hrn3 r).trans ((hrn2 r h5).trans ((hrn1 r h5).trans ((hrb1 r).trans (hcs_cmp r hr h1)))))
    have hlov_i : (92 : Int) * bD G i ^ 2 - (100 : Int) * minorB G (i - 1) i (i - 1) ^ 2 ≤
        (100 : Int) * (bD G (i + 1) * bD G (i - 1)) := by dsimp only [lhsV, rhsV] at hfail; omega
    refine ⟨n4, false, i + 1, (r_pre_all.thenDo (GuardedRunsLe.of_exact ((((rb1.thenDo rn1).thenDo rn2).thenDo rn3).thenDo rn4))).mono (by simp only [cLov]; omega) (by simp only [instructionCycles, cLov]; omega),
      hpcn4, hcs_n4, hmem_cmp_s.trans (hmem_n4_cmp.mono fun a ha => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha)))))))),
      by omega, by omega,
      by rw [show rdW n4 (sb + 64) = rdW n3 (sb + 64) by simp [rdW, MachineState.getMem, hmn4], hwrn3, hx5_n2],
      by rw [show getS n4 (tb + 30 * (8 * L)) L = getS cmp (tb + 30 * (8 * L)) L from getS_congr fun l hl => hmem_n4_cmp _ (by have := h_tone.lt_pow64; omega) (htb_hdr.elim (fun h => by omega) (fun h => by omega)), htone_cmp],
      by rwa [hB_n4], by rwa [hB_n4], by rwa [hB_n4], by rwa [hB_n4],
      fun a b ha1 ha hba => by rw [hB_n4]; exact hred a b ha1 (by omega) hba,
      fun a ha1 ha => by
        rw [hB_n4]
        by_cases hai : a = i
        · subst a; exact hlov_i
        · exact hlov a ha1 (by omega),
      by rwa [hB_n4], by simp only [Bool.false_eq_true, ite_false]; exact ⟨trivial, hB_n4⟩,
      fun _ r c hr hc => by
        have hge := triAddr_ge mBase L r c
        have hle := triAddr_le_end (mBase := mBase) (L := L) hr hc
        have hm_end := hm.lt_pow64
        have he : 8 * (k * (k + 1) / 2 * L) = k * (k + 1) / 2 * (8 * L) := by ring
        rw [he] at hm_end
        rw [show getS n4 (triAddr mBase L r c) L = getS cmp (triAddr mBase L r c) L from getS_congr fun l hl => hmem_n4_cmp _ (by omega) (hm_hdr.elim (fun h => by omega) (fun h => by omega)), hM_cmp r c hr hc, hB_n4]⟩

/- Main LLL loop `lll_lp` (1005..1197), structurally recursive on `fuel ≥ 2 * (1964 - swaps) + (k - i)`. -/


end HermiteSVP.Gen.Strong
