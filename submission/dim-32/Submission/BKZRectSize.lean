import Submission.BKZCutRows
import Submission.BKZRectUpdate
namespace HermiteSVP.Gen
open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP
set_option maxHeartbeats 0
private theorem int_abs_lt_pow2_of_rat {x : Int} {n : Nat} (h : |(x : ℚ)| < (2 : ℚ) ^ n) :
    |x| < (2 : Int) ^ n := by exact_mod_cast h
private theorem fl_rect_sr_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (p : FPParams)
    (B0 : Fin (k+1) → Fin (k+1) → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {i : Nat} (hi1 : 1 ≤ i) (hi : i < k+1)
    (inv : DepCholeskyInv B0 MU D i FP_P p.alpha)
    (hrows_S1 : ∀ a (ha : a < k+1), rowSqQ B0 a ha ≤ p.S1 ^ 2) :
    ∀ (rem : Nat) (B_cur : Fin (k+1) → Fin (k+1) → Int) (MU_cur : Nat → Int) (s : State),
      FPSizeRedInv B0 B_cur MU MU_cur i rem FP_P hi p.S1 →
      (∀ r (_hr : i < r) (hrk : r < k+1), B_cur ⟨r, hrk⟩ = B0 ⟨r, hrk⟩) →
      (∀ m ≤ k+1, bD (gramMat B_cur) m = bD (gramMat B0) m) →
      (∀ t (ht : t < k+1), gsSqQ B_cur t ht = gsSqQ B0 t ht) →
      (∀ n, SameRowLat (cutRows B_cur n) (cutRows B0 n)) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 2025) →
      RectRegs lay s →
      rdW s (lay.sb + 72) = (if rem = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (rem - 1)) →
      getS s (lay.slot 20) FP_L_W = 1 →
      (∀ r u (hr : r < k+1) (hu : u < k), getS s (lay.bAddr r u) FP_L_B = B0 ⟨r, hr⟩ (⟨u, hu⟩ : Fin k).castSucc) →
      (∀ a b, a < i → b < a → getS s (lay.muAddr a b) FP_L_MU = MU a b) →
      (∀ t (ht : t < k), getS s (lay.btmpAddr t) FP_L_BTMP = B_cur ⟨i, hi⟩ (⟨t, ht⟩ : Fin k).castSucc) →
      (∀ t < rem, getS s (lay.muRowAddr t) FP_L_W = MU_cur t) →
      ∃ (sf : State) (B' : Fin (k+1) → Fin (k+1) → Int),
        GuardedRunsLe regions s sf
          (rem * (60 + (7 + 9 * FP_L_W) + (4 + 15 * FP_L_W) + (8 + 8 * FP_L_W) + (4 + 8 * FP_L_BTMP) + cyFPUpdb k + cyFPUpdm k) + 2)
          (rem * (60 + (7 + 9 * FP_L_W) + (4 + 15 * FP_L_W) + (8 + 8 * FP_L_W) + (4 + 8 * FP_L_BTMP) + cyFPUpdb k + cyFPUpdm k) + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 2156) ∧
        RectRegs lay sf ∧
        MemExcept s sf (RectSRMod lay) ∧
        SameRowLat B' B0 ∧
        (Matrix.of B').det = (Matrix.of B0).det ∧
        (∀ a (ha : a < i), B' ⟨a, by omega⟩ = B0 ⟨a, by omega⟩) ∧
        (∀ a (_ha : i < a) (hak : a < k+1), B' ⟨a, hak⟩ = B0 ⟨a, hak⟩) ∧
        (∀ m ≤ k+1, bD (gramMat B') m = bD (gramMat B0) m) ∧
        (∀ t (ht : t < k+1), gsSqQ B' t ht = gsSqQ B0 t ht) ∧
        (∀ n, SameRowLat (cutRows B' n) (cutRows B0 n)) ∧
        (∀ l (hl : l < i), |gsMuQ B' i l hi (by omega)| ≤ 501 / 1000) ∧
        (∀ t (ht : t < k), getS sf (lay.btmpAddr t) FP_L_BTMP = B' ⟨i, hi⟩ (⟨t, ht⟩ : Fin k).castSucc) := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs72r := hhdr.toRead.word (show 9 < 32 by decide)
  have hs72w := hhdr.word (show 9 < 32 by decide)
  have hW_pos : 0 < FP_L_W := by have := p.hP_lt_W; omega
  have hBtmp_pos : 0 < FP_L_BTMP := by have := p.hLB_pos; have := p.hLB_lt_Btmp; omega
  have hslot4_ok : BufOk regions (lay.slot 4) FP_L_W true := by simpa using lay.slot_ok (idx := 4) (w := 1) (by decide)
  have hslot4_btmp_ok : BufOk regions (lay.slot 4) FP_L_BTMP true :=
    (hslot4_ok.sub (off := 0) (n := FP_L_BTMP) p.hLBtmp_le_W) |> fun h => by simpa using h
  have hslot13_btmp_ok : BufOk regions (lay.slot 13) FP_L_BTMP true :=
    ((lay.slot_ok (idx := 13) (w := 1) (by decide)).sub (off := 0) (n := FP_L_BTMP) (by have := p.hLBtmp_le_W; omega)) |> fun h => by simpa using h
  have hslot20_ok : BufOk regions (lay.slot 20) FP_L_W true := by simpa using lay.slot_ok (idx := 20) (w := 1) (by decide)
  have hk_le_N : k+1 ≤ FP_N := lay.hkRows
  intro rem
  induction rem with
  | zero =>
    intro B_cur MU_cur s sri htail hbD hgs hcut hpc hregs h72 _ _ _ hbtmp _
    simp only [ite_true] at h72
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 2025) (addr := lay.sb + 72) (by omega) hpc dec_2025
      (by rw [hregs.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 2026) (target := 2156) (by omega) hpc1 dec_2026
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx5_1, h72, getReg_x0, show (BitVec.ofInt 64 (-1)).slt 0#64 = true by decide, hpc1]
        simp only [ite_true]
        exact congrArg (s1.setPC) (pc_branch_fwd (idx := 2026) (off := 520) (target := 2156) (by decide) (by omega)))
    refine ⟨s2, B_cur, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
      hpc2, RectRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr2 r).trans (hr1 r hne5)) hregs,
      MemExcept.of_mem_eq (hm2.trans hm1) _,
      sri.hlat, sri.hdet, sri.hpref, htail, hbD, hgs, hcut,
      fun l hl => sri.hred l (Nat.zero_le l) hl,
      fun t ht => by
        rw [getS_of_mem_eq (hm2.trans hm1) _ _]
        exact hbtmp t ht⟩
  | succ j ih =>
    intro B_cur MU_cur s sri htail hbD hgs hcut hpc hregs h72 htone hB_mem hMU_mem hbtmp hMUr
    have hji : j < i := by have := sri.hrem; omega
    have hjk : j < k+1 := by omega
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at h72
    have hstep := dep_size_reduce_step inv hi (by have := p.hP_eq; have := p.hP_words_pos; omega)
      p.hS1_ge (p.hP_unred_k hk_le_N) (fun a ha => hrows_S1 a (by omega)) sri
    set q : Int := (MU_cur j + (2 : Int) ^ (FP_P - 1)) / ((2 : Int) ^ FP_P)
    set B_next := rowUpdate B_cur ⟨i, hi⟩ ⟨j, hjk⟩ q
    set MU_next := fun l => if l < j then MU_cur l - q * MU j l else MU_cur l
    have hq_bnd : |(q : ℚ)| ≤ 3 * (48 / 25 : ℚ) ^ i * p.S1 := hstep.1
    have hMU_cur_bnd : ∀ l, l < j + 1 → |(MU_cur l : ℚ) / (2 : ℚ) ^ FP_P| ≤ 3 * (48 / 25 : ℚ) ^ i * p.S1 := hstep.2.1
    have hB_next_bnd : ∀ c : Fin (k+1), |(B_next ⟨i, hi⟩ c : ℚ)| ≤ 6 * (48 / 25 : ℚ) ^ i * p.S1 ^ 2 := hstep.2.2.1
    have hsri_next : FPSizeRedInv B0 B_next MU MU_next i j FP_P hi p.S1 := hstep.2.2.2
    have hpow48_le : (48 / 25 : ℚ) ^ i ≤ (48 / 25 : ℚ) ^ FP_N := pow_le_pow_right₀ (by norm_num) (by omega)
    have hq_fit_btmp : -(2 ^ (64 * FP_L_BTMP - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_BTMP - 1) := by
      have h1 : |(q : ℚ)| < (2 : ℚ) ^ (64 * FP_L_BTMP - 1) := by
        have h2 : 3 * (48 / 25 : ℚ) ^ i * p.S1 ≤ 3 * (48 / 25 : ℚ) ^ FP_N * p.S1 := by
          have : 0 ≤ p.S1 := by linarith [p.hS1_ge]
          nlinarith
        exact lt_of_le_of_lt (hq_bnd.trans h2) p.hSR_q_fit
      have hI : |q| < 2 ^ (64 * FP_L_BTMP - 1) := by exact_mod_cast h1
      exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
    have hq_fit_W : -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_W - 1) := by
      have hpow : (2 : Int) ^ (64 * FP_L_BTMP - 1) ≤ (2 : Int) ^ (64 * FP_L_W - 1) :=
        pow_le_pow_right₀ (by decide) (by have := p.hLBtmp_le_W; omega)
      omega
    have hmur_j_ok := lay.muRowAddr_ok hjk
    have hmur_hi_ok : BufOk regions (lay.muRowAddr j + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) true :=
      hmur_j_ok.sub (off := FP_P_WORDS) (n := FP_L_W - FP_P_WORDS) (by have := p.hP_lt_W; omega)
    have hmur_rnd_w := hmur_j_ok.toRead.word (show FP_P_WORDS - 1 < FP_L_W by have := p.hP_words_pos; have := p.hP_lt_W; omega)
    -- 1011..1012: LD x5, 72(x21); BLT x5, x0, fl_srdone (not taken since 0 ≤ j < 2^63)
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 2025) (addr := lay.sb + 72) (by omega) hpc dec_2025
      (by rw [hregs.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    have hj_slt0 : (BitVec.ofNat 64 j).slt 0#64 = false := by
      have hj_lt : j < 2 ^ 63 := by have := p.hN_lt; omega
      exact bv64_bge_true_of_ge (Nat.zero_le j) hj_lt
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 2026) (target := 2027) (by omega) hpc1 dec_2026
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h72, getReg_x0, hj_slt0, hpc1, pc_add4]; rfl)
    -- 1013..1022: bi_sext(slot 4, muRowAddr j + 8*FP_P_WORDS, FP_L_W - FP_P_WORDS, FP_L_W)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_mul_nat_ex (idx := 2027) (rd := .x6)
      (by omega) hpc2 dec_2027 ((hr2 .x5).trans (hx5_1.trans h72)) ((hr2 .x18).trans ((hr1 .x18 (by decide)).trans hregs.hx18)) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_add_nat_ex (idx := 2028) (rd := .x6)
      (by omega) hpc3 dec_2028 ((hr3 .x25 (by decide)).trans ((hr2 .x25).trans ((hr1 .x25 (by decide)).trans hregs.hx25))) hx6_3 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_li_nat_ex (idx := 2029) (rd := .x10) (rd_nat := 4)
      (by omega) hpc4 dec_2029 (by decide) (by decide) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ := step_mul_nat_ex (idx := 2030) (rd := .x10)
      (by omega) hpc5 dec_2030 hx10_5 ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18).trans ((hr1 .x18 (by decide)).trans hregs.hx18))))) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_add_nat_ex (idx := 2031) (rd := .x10)
      (by omega) hpc6 dec_2031 ((hr6 .x22 (by decide)).trans ((hr5 .x22 (by decide)).trans ((hr4 .x22 (by decide)).trans ((hr3 .x22 (by decide)).trans ((hr2 .x22).trans ((hr1 .x22 (by decide)).trans hregs.hx22)))))) hx10_6 (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx7_8, hr8⟩ := step_li_nat_ex (idx := 2032) (rd := .x7) (rd_nat := 8 * FP_P_WORDS)
      (by omega) hpc7 dec_2032 (by decide) (by decide) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx11_9, hr9⟩ := step_add_nat_ex (idx := 2033) (rd := .x11)
      (by omega) hpc8 dec_2033 ((hr8 .x6 (by decide)).trans ((hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans ((hr5 .x6 (by decide)).trans hx6_4)))) hx7_8 (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx12_10, hr10⟩ := step_li_nat_ex (idx := 2034) (rd := .x12) (rd_nat := FP_L_W - FP_P_WORDS)
      (by omega) hpc9 dec_2034 (by decide) (by decide) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx13_11, hr11⟩ := step_addi_nat_ex (idx := 2035) (rd := .x13) (off := 0)
      (by omega) hpc10 dec_2035 ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9).trans ((hr1 .x9 (by decide)).trans hregs.hx9)))))))))) (by decide) (by decide) (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx1_12, hr12⟩ := step_jal_ex (regions := regions) (s := s11)
      (idx := 2036) (target := 773) (rd := .x1) (by omega) hpc11 dec_2036
      (pc_jal_bwd (idx := 2036) (off := 2092100) (target := 773) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm12_s : s12.mem = s.mem :=
      hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))
    have hregs12 : RectRegs lay s12 :=
      RectRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr12 r hne.2.2.2.2.2.2.2).trans ((hr11 r hne.2.2.2.2.2.2.1).trans ((hr10 r hne.2.2.2.2.2.1).trans
          ((hr9 r hne.2.2.2.2.1).trans ((hr8 r hne.2.2.1).trans ((hr7 r hne.2.2.2.1).trans ((hr6 r hne.2.2.2.1).trans
            ((hr5 r hne.2.2.2.1).trans ((hr4 r hne.2.1).trans ((hr3 r hne.2.1).trans ((hr2 r).trans (hr1 r hne.1)))))))))))) hregs
    obtain ⟨s13, r13, hpc13, hreg13, hmem13, _, hsext13, _⟩ := run_bi_sext (regions := regions) (s := s12)
      (dst := lay.slot 4) (src := lay.muRowAddr j + 8 * FP_P_WORDS) (Ls := FP_L_W - FP_P_WORDS) (Ld := FP_L_W) (ret := 2037)
      hslot4_ok hmur_hi_ok.toRead
      (Or.inr (Or.inl (by simp only [RectLayout.slot, RectLayout.muRowAddr, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase]; omega)))
      (by have := p.hP_lt_W; omega) hW_pos (by have := p.hW_lt; omega) (by have := p.hW_lt; omega)
      (by omega) hpc12 hx1_12
      ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans hx10_7)))))
      ((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans hx11_9)))
      ((hr12 .x12 (by decide)).trans ((hr11 .x12 (by decide)).trans hx12_10))
      ((hr12 .x13 (by decide)).trans (by simpa using hx13_11))
    have hregs13 : RectRegs lay s13 := RectRegs.of_leaf hreg13 hregs12
    have hfloor13 : getS s13 (lay.slot 4) FP_L_W = getS s (lay.muRowAddr j + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) := by
      rw [hsext13 (by omega)]
      exact getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm12_s]
    -- 1023..1029: load rounding word MU_row[j][P_words - 1]; BGE x7, x0, fl_qok
    obtain ⟨s14, r14, hpc14, hm14, hx5_14, hr14⟩ := step_ld_ex (regions := regions) (s := s13)
      (idx := 2037) (addr := lay.sb + 72) (by omega) hpc13 dec_2037
      (by rw [hregs13.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    have h72_13 : rdW s13 (lay.sb + 72) = BitVec.ofNat 64 j := by
      rw [hmem13.rdW_eq (by omega) (by simp only [RectLayout.slot, RectLayout.tb]; omega),
        show rdW s12 (lay.sb + 72) = rdW s (lay.sb + 72) from by simp [rdW, MachineState.getMem, hm12_s], h72]
    obtain ⟨s15, r15, hpc15, hm15, hx6_15, hr15⟩ := step_mul_nat_ex (idx := 2038) (rd := .x6)
      (by omega) hpc14 dec_2038 (hx5_14.trans h72_13) ((hr14 .x18 (by decide)).trans hregs13.hx18) (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx6_16, hr16⟩ := step_add_nat_ex (idx := 2039) (rd := .x6)
      (by omega) hpc15 dec_2039 ((hr15 .x25 (by decide)).trans ((hr14 .x25 (by decide)).trans hregs13.hx25)) hx6_15 (by decide)
    obtain ⟨s17, r17, hpc17, hm17, hx7_17, hr17⟩ := step_li_nat_ex (idx := 2040) (rd := .x7) (rd_nat := 8 * (FP_P_WORDS - 1))
      (by omega) hpc16 dec_2040 (by decide) (by decide) (by decide)
    obtain ⟨s18, r18, hpc18, hm18, hx6_18, hr18⟩ := step_add_nat_ex (idx := 2041) (rd := .x6)
      (by omega) hpc17 dec_2041 ((hr17 .x6 (by decide)).trans hx6_16) hx7_17 (by decide)
    obtain ⟨s19, r19, hpc19, hm19, hx7_19, hr19⟩ := step_ld_ex (regions := regions) (s := s18)
      (idx := 2042) (addr := lay.muRowAddr j + 8 * (FP_P_WORDS - 1)) (by omega) hpc18 dec_2042
      (by rw [hx6_18, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), add_zero]; rfl)
      hmur_rnd_w.1 hmur_rnd_w.2.1 hmur_rnd_w.2.2 (by decide)
    have hm19_13 : s19.mem = s13.mem := hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans hm14))))
    have hrnd_w_eq : rdW s18 (lay.muRowAddr j + 8 * (FP_P_WORDS - 1)) = rdW s (lay.muRowAddr j + 8 * (FP_P_WORDS - 1)) := by
      rw [rdW_of_mem_eq (hm18.trans (hm17.trans (hm16.trans (hm15.trans hm14)))) _]
      rw [hmem13.rdW_eq (by have := hmur_j_ok.lt_pow64; have := p.hP_lt_W; have := p.hP_words_pos; omega) (by simp only [RectLayout.slot, RectLayout.muRowAddr, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase]; omega)]
      exact rdW_of_mem_eq hm12_s _
    have hregs19 : RectRegs lay s19 :=
      RectRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr19 r hne.2.2).trans ((hr18 r hne.2.1).trans ((hr17 r hne.2.2).trans ((hr16 r hne.2.1).trans ((hr15 r hne.2.1).trans (hr14 r hne.1)))))) hregs13
    -- Branch at 1029 -> reach 2053 (1039) with getS (slot 4) FP_L_W = q!
    have hround_eq : q = if (rdW s (lay.muRowAddr j + 8 * (FP_P_WORDS - 1))).slt 0#64 = true then
        getS s (lay.muRowAddr j + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) + 1
      else getS s (lay.muRowAddr j + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) := by
      have h := getS_round_div_pow2_eq (s := s) (ptr := lay.muRowAddr j) p.hP_words_pos p.hP_lt_W
      rw [← p.hP_eq, hMUr j (by omega)] at h
      exact h
    have ⟨sq, rq, hpcq, hregsq, hmemq, hq_slot4⟩ :
        ∃ sq : State, GuardedRunsLe regions s19 sq (12 + (4 + 15 * FP_L_W)) (12 + (4 + 15 * FP_L_W)) ∧
          sq.pc = BitVec.ofNat 64 (4096 + 4 * 2053) ∧
          RectRegs lay sq ∧
          MemOnlyIn s19 sq (lay.slot 4) (lay.slot 5) ∧
          getS sq (lay.slot 4) FP_L_W = q := by
      by_cases hneg : (rdW s (lay.muRowAddr j + 8 * (FP_P_WORDS - 1))).slt 0#64 = true
      · -- 1029 not taken, 1030..1038: bi_add(slot 4, slot 4, slot 20, FP_L_W)
        obtain ⟨a1, ra1, ha1pc, ha1m, ha1r⟩ := step_br_ex (regions := regions) (s := s19)
          (idx := 2043) (target := 2044) (by omega) hpc19 dec_2043
          rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [hx7_19, hrnd_w_eq, getReg_x0, hneg, hpc19, pc_add4]; rfl)
        obtain ⟨a2, ra2, ha2pc, ha2m, hx10_2, ha2r⟩ := step_li_nat_ex (idx := 2044) (rd := .x10) (rd_nat := 4)
          (by omega) ha1pc dec_2044 (by decide) (by decide) (by decide)
        obtain ⟨a3, ra3, ha3pc, ha3m, hx10_3, ha3r⟩ := step_mul_nat_ex (idx := 2045) (rd := .x10)
          (by omega) ha2pc dec_2045 hx10_2 ((ha2r .x18 (by decide)).trans ((ha1r .x18).trans hregs19.hx18)) (by decide)
        obtain ⟨a4, ra4, ha4pc, ha4m, hx10_4, ha4r⟩ := step_add_nat_ex (idx := 2046) (rd := .x10)
          (by omega) ha3pc dec_2046 ((ha3r .x22 (by decide)).trans ((ha2r .x22 (by decide)).trans ((ha1r .x22).trans hregs19.hx22))) hx10_3 (by decide)
        obtain ⟨a5, ra5, ha5pc, ha5m, hx11_5, ha5r⟩ := step_addi_nat_ex (idx := 2047) (rd := .x11) (off := 0)
          (by omega) ha4pc dec_2047 hx10_4 (by decide) (by decide) (by decide)
        obtain ⟨a6, ra6, ha6pc, ha6m, hx12_6, ha6r⟩ := step_li_nat_ex (idx := 2048) (rd := .x12) (rd_nat := 20)
          (by omega) ha5pc dec_2048 (by decide) (by decide) (by decide)
        obtain ⟨a7, ra7, ha7pc, ha7m, hx12_7, ha7r⟩ := step_mul_nat_ex (idx := 2049) (rd := .x12)
          (by omega) ha6pc dec_2049 hx12_6 ((ha6r .x18 (by decide)).trans ((ha5r .x18 (by decide)).trans ((ha4r .x18 (by decide)).trans ((ha3r .x18 (by decide)).trans ((ha2r .x18 (by decide)).trans ((ha1r .x18).trans hregs19.hx18)))))) (by decide)
        obtain ⟨a8, ra8, ha8pc, ha8m, hx12_8, ha8r⟩ := step_add_nat_ex (idx := 2050) (rd := .x12)
          (by omega) ha7pc dec_2050 ((ha7r .x22 (by decide)).trans ((ha6r .x22 (by decide)).trans ((ha5r .x22 (by decide)).trans ((ha4r .x22 (by decide)).trans ((ha3r .x22 (by decide)).trans ((ha2r .x22 (by decide)).trans ((ha1r .x22).trans hregs19.hx22))))))) hx12_7 (by decide)
        obtain ⟨a9, ra9, ha9pc, ha9m, hx13_9, ha9r⟩ := step_addi_nat_ex (idx := 2051) (rd := .x13) (off := 0)
          (by omega) ha8pc dec_2051 ((ha8r .x9 (by decide)).trans ((ha7r .x9 (by decide)).trans ((ha6r .x9 (by decide)).trans ((ha5r .x9 (by decide)).trans ((ha4r .x9 (by decide)).trans ((ha3r .x9 (by decide)).trans ((ha2r .x9 (by decide)).trans ((ha1r .x9).trans hregs19.hx9)))))))) (by decide) (by decide) (by decide)
        obtain ⟨a10, ra10, ha10pc, ha10m, hx1_10, ha10r⟩ := step_jal_ex (regions := regions) (s := a9)
          (idx := 2052) (target := 133) (rd := .x1) (by omega) ha9pc dec_2052
          (pc_jal_bwd (idx := 2052) (off := 2089476) (target := 133) (by decide) (by decide) (by omega) (by omega)) (by decide)
        have hm_a10_19 : a10.mem = s19.mem :=
          ha10m.trans (ha9m.trans (ha8m.trans (ha7m.trans (ha6m.trans (ha5m.trans (ha4m.trans (ha3m.trans (ha2m.trans ha1m))))))))
        have hregs_a10 : RectRegs lay a10 :=
          RectRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (ha10r r hne.2.2.2.2).trans ((ha9r r hne.2.2.2.1).trans ((ha8r r hne.2.2.1).trans
              ((ha7r r hne.2.2.1).trans ((ha6r r hne.2.2.1).trans ((ha5r r hne.2.1).trans
                ((ha4r r hne.1).trans ((ha3r r hne.1).trans ((ha2r r hne.1).trans (ha1r r)))))))))) hregs19
        obtain ⟨a11, ra11, ha11pc, hreg_a11, hmem_a11, hadd_a11⟩ := run_bi_add (regions := regions) (s := a10)
          (dst := lay.slot 4) (pa := lay.slot 4) (pb := lay.slot 20) (L := FP_L_W) (ret := 2053)
          hslot4_ok hslot4_ok.toRead hslot20_ok.toRead (Or.inl rfl)
          (Or.inr (Or.inl (by simp only [RectLayout.slot]; omega)))
          (by have := p.hW_lt; omega) (by omega) ha10pc hx1_10
          ((ha10r .x10 (by decide)).trans ((ha9r .x10 (by decide)).trans ((ha8r .x10 (by decide)).trans ((ha7r .x10 (by decide)).trans ((ha6r .x10 (by decide)).trans ((ha5r .x10 (by decide)).trans hx10_4))))))
          (((ha10r .x11 (by decide)).trans ((ha9r .x11 (by decide)).trans ((ha8r .x11 (by decide)).trans ((ha7r .x11 (by decide)).trans ((ha6r .x11 (by decide)).trans hx11_5))))) |>.trans (by simp [RectLayout.slot]))
          ((ha10r .x12 (by decide)).trans ((ha9r .x12 (by decide)).trans hx12_8))
          ((ha10r .x13 (by decide)).trans (by simpa using hx13_9))
        have h4_a10 : getS a10 (lay.slot 4) FP_L_W = getS s (lay.muRowAddr j + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) := by
          rw [show getS a10 (lay.slot 4) FP_L_W = getS s13 (lay.slot 4) FP_L_W from
            getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm_a10_19, hm19_13], hfloor13]
        have h20_a10 : getS a10 (lay.slot 20) FP_L_W = 1 := by
          rw [show getS a10 (lay.slot 20) FP_L_W = getS s13 (lay.slot 20) FP_L_W from
            getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm_a10_19, hm19_13]]
          rw [hmem13.getS_eq (by have := hslot20_ok.lt_pow64; omega) (Or.inr (by simp only [RectLayout.slot]; omega))]
          rw [show getS s12 (lay.slot 20) FP_L_W = getS s (lay.slot 20) FP_L_W from
            getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm12_s], htone]
        have hsum_eq : getS a10 (lay.slot 4) FP_L_W + getS a10 (lay.slot 20) FP_L_W = q := by
          rw [h4_a10, h20_a10, hround_eq, ite_eq_left_iff.mpr (fun h => (h hneg).elim)]
        have hq_a11 : getS a11 (lay.slot 4) FP_L_W = q := by
          have h := getS_add_of_bi_add hW_pos hadd_a11 (by rw [hsum_eq]; exact hq_fit_W.1) (by rw [hsum_eq]; exact hq_fit_W.2)
          rwa [hsum_eq] at h
        have hr_a := (((((((((GuardedRunsLe.of_exact ra1).thenDo (GuardedRunsLe.of_exact ra2)).thenDo (GuardedRunsLe.of_exact ra3)).thenDo (GuardedRunsLe.of_exact ra4)).thenDo (GuardedRunsLe.of_exact ra5)).thenDo (GuardedRunsLe.of_exact ra6)).thenDo (GuardedRunsLe.of_exact ra7)).thenDo (GuardedRunsLe.of_exact ra8)).thenDo (GuardedRunsLe.of_exact ra9)).thenDo (GuardedRunsLe.of_exact ra10)
        refine ⟨a11, (hr_a.thenDo ra11).mono (by omega) (by omega), ha11pc,
          RectRegs.of_leaf hreg_a11 hregs_a10,
          (MemOnlyIn.of_mem_eq hm_a10_19 _ _).trans (hmem_a11.mono le_rfl (by simp only [RectLayout.slot]; omega)),
          hq_a11⟩
      · -- 1029 taken -> 2053 (1039)
        have hnot_slt : (rdW s (lay.muRowAddr j + 8 * (FP_P_WORDS - 1))).slt 0#64 = false := by
          cases hb : (rdW s (lay.muRowAddr j + 8 * (FP_P_WORDS - 1))).slt 0#64
          · rfl
          · exact (hneg hb).elim
        obtain ⟨a1, ra1, ha1pc, ha1m, ha1r⟩ := step_br_ex (regions := regions) (s := s19)
          (idx := 2043) (target := 2053) (by omega) hpc19 dec_2043
          rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by
            dsimp only [execInstrBr]; rw [hx7_19, hrnd_w_eq, getReg_x0, hnot_slt, hpc19]
            simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
            exact congrArg (s19.setPC) (pc_branch_fwd (idx := 2043) (off := 40) (target := 2053) (by decide) (by omega)))
        have hq_a1 : getS a1 (lay.slot 4) FP_L_W = q := by
          rw [show getS a1 (lay.slot 4) FP_L_W = getS s13 (lay.slot 4) FP_L_W from
            getS_congr fun _ _ => by simp [rdW, MachineState.getMem, ha1m, hm19_13], hfloor13,
            hround_eq, ite_eq_right_iff.mpr (fun h => (hneg h).elim)]
        refine ⟨a1, (GuardedRunsLe.of_exact ra1).mono (by omega) (by omega), ha1pc,
          RectRegs.of_calleeSaved (fun r _ => ha1r r) hregs19, MemOnlyIn.of_mem_eq ha1m _ _, hq_a1⟩
    have hmem_sq_s : MemOnlyIn s sq (lay.slot 4) (lay.slot 5) :=
      ((MemOnlyIn.of_mem_eq hm12_s _ _).trans (hmem13.mono le_rfl (by simp only [RectLayout.slot]; omega))).trans
        ((MemOnlyIn.of_mem_eq hm19_13 _ _).trans hmemq)
    -- 1039..1044: bi_is_zero(slot 4, FP_L_W); BNE x10, x0, fl_srn
    obtain ⟨z1, rz1, hpcz1, hmz1, hx10_z1, hrz1⟩ := step_li_nat_ex (idx := 2053) (rd := .x10) (rd_nat := 4)
      (by omega) hpcq dec_2053 (by decide) (by decide) (by decide)
    obtain ⟨z2, rz2, hpcz2, hmz2, hx10_z2, hrz2⟩ := step_mul_nat_ex (idx := 2054) (rd := .x10)
      (by omega) hpcz1 dec_2054 hx10_z1 ((hrz1 .x18 (by decide)).trans hregsq.hx18) (by decide)
    obtain ⟨z3, rz3, hpcz3, hmz3, hx10_z3, hrz3⟩ := step_add_nat_ex (idx := 2055) (rd := .x10)
      (by omega) hpcz2 dec_2055 ((hrz2 .x22 (by decide)).trans ((hrz1 .x22 (by decide)).trans hregsq.hx22)) hx10_z2 (by decide)
    obtain ⟨z4, rz4, hpcz4, hmz4, hx11_z4, hrz4⟩ := step_addi_nat_ex (idx := 2056) (rd := .x11) (off := 0)
      (by omega) hpcz3 dec_2056 ((hrz3 .x9 (by decide)).trans ((hrz2 .x9 (by decide)).trans ((hrz1 .x9 (by decide)).trans hregsq.hx9))) (by decide) (by decide) (by decide)
    obtain ⟨z5, rz5, hpcz5, hmz5, hx1_z5, hrz5⟩ := step_jal_ex (regions := regions) (s := z4)
      (idx := 2057) (target := 169) (rd := .x1) (by omega) hpcz4 dec_2057
      (pc_jal_bwd (idx := 2057) (off := 2089600) (target := 169) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hmz5_q : z5.mem = sq.mem := hmz5.trans (hmz4.trans (hmz3.trans (hmz2.trans hmz1)))
    have hregs_z5 : RectRegs lay z5 :=
      RectRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrz5 r hne.2.2).trans ((hrz4 r hne.2.1).trans ((hrz3 r hne.1).trans ((hrz2 r hne.1).trans (hrz1 r hne.1))))) hregsq
    obtain ⟨z6, rz6, hpcz6, hmz6, hreg_z6, hx10_z6⟩ := run_bi_is_zero (regions := regions) (s := z5)
      (pa := lay.slot 4) (L := FP_L_W) (ret := 2058)
      hslot4_ok.toRead (by have := p.hW_lt; omega) (by omega) hpcz5 hx1_z5
      ((hrz5 .x10 (by decide)).trans ((hrz4 .x10 (by decide)).trans hx10_z3))
      ((hrz5 .x11 (by decide)).trans (by simpa using hx11_z4))
    have hregs_z6 : RectRegs lay z6 :=
      { hx2 := (hreg_z6 .x2  (by decide) (by decide)).trans hregs_z5.hx2
        hx3 := (hreg_z6 .x3  (by decide) (by decide)).trans hregs_z5.hx3
        hx4 := (hreg_z6 .x4  (by decide) (by decide)).trans hregs_z5.hx4
        hx8 := (hreg_z6 .x8  (by decide) (by decide)).trans hregs_z5.hx8
        hx9  := (hreg_z6 .x9  (by decide) (by decide)).trans hregs_z5.hx9
        hx18 := (hreg_z6 .x18 (by decide) (by decide)).trans hregs_z5.hx18
        hx19 := (hreg_z6 .x19 (by decide) (by decide)).trans hregs_z5.hx19
        hx20 := (hreg_z6 .x20 (by decide) (by decide)).trans hregs_z5.hx20
        hx21 := (hreg_z6 .x21 (by decide) (by decide)).trans hregs_z5.hx21
        hx22 := (hreg_z6 .x22 (by decide) (by decide)).trans hregs_z5.hx22
        hx23 := (hreg_z6 .x23 (by decide) (by decide)).trans hregs_z5.hx23
        hx24 := (hreg_z6 .x24 (by decide) (by decide)).trans hregs_z5.hx24
        hx25 := (hreg_z6 .x25 (by decide) (by decide)).trans hregs_z5.hx25
        hx26 := (hreg_z6 .x26 (by decide) (by decide)).trans hregs_z5.hx26
        hx27 := (hreg_z6 .x27 (by decide) (by decide)).trans hregs_z5.hx27 }
    have hmz6_q : z6.mem = sq.mem := hmz6.trans hmz5_q
    have hq_zero_iff : getU z5 (lay.slot 4) FP_L_W = 0 ↔ q = 0 := by
      have hsq4 : getS z5 (lay.slot 4) FP_L_W = q := by
        rw [show getS z5 (lay.slot 4) FP_L_W = getS sq (lay.slot 4) FP_L_W from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmz5_q], hq_slot4]
      rw [← hsq4]; unfold getS; dsimp only
      have hlt := getU_lt z5 (lay.slot 4) FP_L_W
      have hpow_pos : 0 < 2 ^ (64 * FP_L_W - 1) := Nat.two_pow_pos _
      split_ifs with h
      · constructor <;> intro h0 <;> omega
      · have hne1 : getU z5 (lay.slot 4) FP_L_W ≠ 0 := by omega
        have hne2 : (getU z5 (lay.slot 4) FP_L_W : Int) - (2 ^ (64 * FP_L_W) : Nat) ≠ 0 := by
          have : (getU z5 (lay.slot 4) FP_L_W : Int) < (2 ^ (64 * FP_L_W) : Nat) := by exact_mod_cast hlt
          omega
        exact ⟨fun h0 => (hne1 h0).elim, fun h0 => (hne2 h0).elim⟩
    -- Branch at 1044 -> reach 2152 (1138) with B_next in B_tmp and MU_next in MU_row!
    have ⟨sn, rn, hpcn, hregsn, hmemn, hbtmp_n, hMUr_n⟩ :
        ∃ sn : State, GuardedRunsLe regions z6 sn
            (15 + (4 + 8 * FP_L_BTMP) + cyFPUpdb k + cyFPUpdm k)
            (15 + (4 + 8 * FP_L_BTMP) + cyFPUpdb k + cyFPUpdm k) ∧
          sn.pc = BitVec.ofNat 64 (4096 + 4 * 2152) ∧
          RectRegs lay sn ∧
          MemExcept z6 sn (RectSRBodyMod lay) ∧
          (∀ t (ht : t < k), getS sn (lay.btmpAddr t) FP_L_BTMP = B_next ⟨i, hi⟩ (⟨t, ht⟩ : Fin k).castSucc) ∧
          (∀ t < j, getS sn (lay.muRowAddr t) FP_L_W = MU_next t) := by
      by_cases hq0 : q = 0
      · -- q = 0: BNE x10, x0, fl_srn is TAKEN!
        have hu0 : getU z5 (lay.slot 4) FP_L_W = 0 := hq_zero_iff.mpr hq0
        obtain ⟨b1, rb1, hb1pc, hb1m, hb1r⟩ := step_br_ex (regions := regions) (s := z6)
          (idx := 2058) (target := 2152) (by omega) hpcz6 dec_2058
          rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by
            dsimp only [execInstrBr]; rw [hx10_z6, ite_eq_left_iff.mpr (fun h => (h hu0).elim), getReg_x0, show (1#64 != 0#64) = true by decide, hpcz6]
            simp only [ite_true]
            exact congrArg (z6.setPC) (pc_branch_fwd (idx := 2058) (off := 376) (target := 2152) (by decide) (by omega)))
        have hBnext_eq : B_next = B_cur := by
          funext r c; dsimp only [B_next]; unfold rowUpdate
          by_cases hr : r = ⟨i, hi⟩ <;> simp [hr, hq0]
        have hMUnext_eq : ∀ t < j, MU_next t = MU_cur t := fun t ht => by
          dsimp only [MU_next]; simp only [ht, ite_true, hq0, zero_mul, sub_zero]
        refine ⟨b1, (GuardedRunsLe.of_exact rb1).mono (by omega) (by omega), hb1pc,
          RectRegs.of_calleeSaved (fun r _ => hb1r r) hregs_z6,
          MemExcept.of_mem_eq hb1m _,
          fun t ht => by
            rw [hBnext_eq, show getS b1 (lay.btmpAddr t) FP_L_BTMP = getS sq (lay.btmpAddr t) FP_L_BTMP from
              getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hb1m, hmz6_q]]
            rw [hmem_sq_s.getS_eq (lay.btmpAddr_ok ht).lt_pow64
              (Or.inr (by simp only [RectLayout.slot, RectLayout.btmpAddr, RectLayout.btmpBase, RectLayout.bBase]; omega))]
            exact hbtmp t ht,
          fun t ht => by
            rw [hMUnext_eq t ht, show getS b1 (lay.muRowAddr t) FP_L_W = getS sq (lay.muRowAddr t) FP_L_W from
              getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hb1m, hmz6_q]]
            rw [hmem_sq_s.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64
              (Or.inr (by simp only [RectLayout.slot, RectLayout.muRowAddr, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase]; omega))]
            exact hMUr t (by omega)⟩
      · -- q ≠ 0: 1044 not taken -> 1045..1052 bi_copy(slot 13, slot 4, FP_L_BTMP) -> run_fl_rect_updb -> run_fl_rect_updm!
        have hu_ne : getU z5 (lay.slot 4) FP_L_W ≠ 0 := fun h0 => hq0 (hq_zero_iff.mp h0)
        obtain ⟨c1, rc1, hc1pc, hc1m, hc1r⟩ := step_br_ex (regions := regions) (s := z6)
          (idx := 2058) (target := 2059) (by omega) hpcz6 dec_2058
          rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [hx10_z6, ite_eq_right_iff.mpr (fun h => (hu_ne h).elim), getReg_x0, show (0#64 != 0#64) = false by decide, hpcz6, pc_add4]; rfl)
        obtain ⟨c2, rc2, hc2pc, hc2m, hx10_c2, hc2r⟩ := step_li_nat_ex (idx := 2059) (rd := .x10) (rd_nat := 13)
          (by omega) hc1pc dec_2059 (by decide) (by decide) (by decide)
        obtain ⟨c3, rc3, hc3pc, hc3m, hx10_c3, hc3r⟩ := step_mul_nat_ex (idx := 2060) (rd := .x10)
          (by omega) hc2pc dec_2060 hx10_c2 ((hc2r .x18 (by decide)).trans ((hc1r .x18).trans hregs_z6.hx18)) (by decide)
        obtain ⟨c4, rc4, hc4pc, hc4m, hx10_c4, hc4r⟩ := step_add_nat_ex (idx := 2061) (rd := .x10)
          (by omega) hc3pc dec_2061 ((hc3r .x22 (by decide)).trans ((hc2r .x22 (by decide)).trans ((hc1r .x22).trans hregs_z6.hx22))) hx10_c3 (by decide)
        obtain ⟨c5, rc5, hc5pc, hc5m, hx11_c5, hc5r⟩ := step_li_nat_ex (idx := 2062) (rd := .x11) (rd_nat := 4)
          (by omega) hc4pc dec_2062 (by decide) (by decide) (by decide)
        obtain ⟨c6, rc6, hc6pc, hc6m, hx11_c6, hc6r⟩ := step_mul_nat_ex (idx := 2063) (rd := .x11)
          (by omega) hc5pc dec_2063 hx11_c5 ((hc5r .x18 (by decide)).trans ((hc4r .x18 (by decide)).trans ((hc3r .x18 (by decide)).trans ((hc2r .x18 (by decide)).trans ((hc1r .x18).trans hregs_z6.hx18))))) (by decide)
        obtain ⟨c7, rc7, hc7pc, hc7m, hx11_c7, hc7r⟩ := step_add_nat_ex (idx := 2064) (rd := .x11)
          (by omega) hc6pc dec_2064 ((hc6r .x22 (by decide)).trans ((hc5r .x22 (by decide)).trans ((hc4r .x22 (by decide)).trans ((hc3r .x22 (by decide)).trans ((hc2r .x22 (by decide)).trans ((hc1r .x22).trans hregs_z6.hx22)))))) hx11_c6 (by decide)
        obtain ⟨c8, rc8, hc8pc, hc8m, hx12_c8, hc8r⟩ := step_li_nat_ex (idx := 2065) (rd := .x12) (rd_nat := FP_L_BTMP)
          (by omega) hc7pc dec_2065 (by decide) (by decide) (by decide)
        obtain ⟨c9, rc9, hc9pc, hc9m, hx1_c9, hc9r⟩ := step_jal_ex (regions := regions) (s := c8)
          (idx := 2066) (target := 99) (rd := .x1) (by omega) hc8pc dec_2066
          (pc_jal_bwd (idx := 2066) (off := 2089284) (target := 99) (by decide) (by decide) (by omega) (by omega)) (by decide)
        have hm_c9_z6 : c9.mem = z6.mem :=
          hc9m.trans (hc8m.trans (hc7m.trans (hc6m.trans (hc5m.trans (hc4m.trans (hc3m.trans (hc2m.trans hc1m)))))))
        have hregs_c9 : RectRegs lay c9 :=
          RectRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hc9r r hne.2.2.2).trans ((hc8r r hne.2.2.1).trans ((hc7r r hne.2.1).trans
              ((hc6r r hne.2.1).trans ((hc5r r hne.2.1).trans ((hc4r r hne.1).trans
                ((hc3r r hne.1).trans ((hc2r r hne.1).trans (hc1r r))))))))) hregs_z6
        obtain ⟨c10, rc10, hc10pc, hreg_c10, hmem_c10, hcp_c10⟩ := run_bi_copy (regions := regions) (s := c9)
          (dst := lay.slot 13) (src := lay.slot 4) (L := FP_L_BTMP) (ret := 2067)
          hslot13_btmp_ok hslot4_btmp_ok.toRead
          (Or.inr (Or.inr (by simp only [RectLayout.slot]; have := p.hLBtmp_le_W; omega)))
          (by have := p.hLBtmp_le_W; have := p.hW_lt; omega) (by omega) hc9pc hx1_c9
          ((hc9r .x10 (by decide)).trans ((hc8r .x10 (by decide)).trans ((hc7r .x10 (by decide)).trans ((hc6r .x10 (by decide)).trans ((hc5r .x10 (by decide)).trans hx10_c4)))))
          ((hc9r .x11 (by decide)).trans ((hc8r .x11 (by decide)).trans hx11_c7))
          ((hc9r .x12 (by decide)).trans hx12_c8)
        have hregs_c10 : RectRegs lay c10 := RectRegs.of_leaf hreg_c10 hregs_c9
        have hq_13_c10 : getS c10 (lay.slot 13) FP_L_BTMP = q := by
          have h4_c9 : getS c9 (lay.slot 4) FP_L_W = q := by
            rw [show getS c9 (lay.slot 4) FP_L_W = getS sq (lay.slot 4) FP_L_W from
              getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm_c9_z6, hmz6_q], hq_slot4]
          have htr := getS_trunc_eq (s := c9) (s' := c9) (dst := lay.slot 4) (src := lay.slot 4)
            (Ls := FP_L_W) (Ld := FP_L_BTMP) hBtmp_pos p.hLBtmp_le_W
            (fun _ _ => rfl) (by rw [h4_c9]; exact hq_fit_btmp.1) (by rw [h4_c9]; exact hq_fit_btmp.2)
          rw [hcp_c10.2, htr, h4_c9]
        -- Overflow bounds for run_fl_rect_updb
        have hS1_nn : (0 : ℚ) ≤ p.S1 := by linarith [p.hS1_ge]
        have hpow_le : (48 / 25 : ℚ) ^ i ≤ (48 / 25 : ℚ) ^ FP_N :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hprod_b_fit : ∀ c : Fin k, -(2 ^ (64 * FP_L_BTMP - 1) : Int) ≤ q * B0 ⟨j, hjk⟩ c.castSucc ∧
            q * B0 ⟨j, hjk⟩ c.castSucc < 2 ^ (64 * FP_L_BTMP - 1) := by
          intro c
          have hent : |(B0 ⟨j, hjk⟩ c.castSucc : ℚ)| ≤ p.S1 := by
            unfold FPParams.S1; exact_mod_cast p.entry_abs_le hrows_S1 ⟨j, hjk⟩ c.castSucc
          have hprod : |((q * B0 ⟨j, hjk⟩ c.castSucc : Int) : ℚ)| < (2 : ℚ) ^ (64 * FP_L_BTMP - 1) := by
            push_cast; rw [abs_mul]
            have h1 : |(q : ℚ)| * |(B0 ⟨j, hjk⟩ c.castSucc : ℚ)| ≤ 3 * (48 / 25 : ℚ) ^ i * p.S1 * p.S1 :=
              mul_le_mul hq_bnd hent (abs_nonneg _) (by positivity)
            have h2 : 3 * (48 / 25 : ℚ) ^ i * p.S1 * p.S1 ≤ 6 * (48 / 25 : ℚ) ^ FP_N * p.S1 ^ 2 := by
              have h3 : 3 * (48 / 25 : ℚ) ^ i ≤ 6 * (48 / 25 : ℚ) ^ FP_N := by
                have : (0 : ℚ) ≤ (48 / 25 : ℚ) ^ i := by positivity
                linarith
              calc 3 * (48 / 25 : ℚ) ^ i * p.S1 * p.S1
                  = (3 * (48 / 25 : ℚ) ^ i) * p.S1 ^ 2 := by ring
                _ ≤ (6 * (48 / 25 : ℚ) ^ FP_N) * p.S1 ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
            exact lt_of_le_of_lt (h1.trans h2) p.hSR_Btmp_fit
          have hI : |q * B0 ⟨j, hjk⟩ c.castSucc| < 2 ^ (64 * FP_L_BTMP - 1) := int_abs_lt_pow2_of_rat hprod
          exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
        have hres_b_fit : ∀ c : Fin k, -(2 ^ (64 * FP_L_BTMP - 1) : Int) ≤ B_cur ⟨i, hi⟩ c.castSucc - q * B0 ⟨j, hjk⟩ c.castSucc ∧
            B_cur ⟨i, hi⟩ c.castSucc - q * B0 ⟨j, hjk⟩ c.castSucc < 2 ^ (64 * FP_L_BTMP - 1) := by
          intro c
          have heq : B_cur ⟨i, hi⟩ c.castSucc - q * B0 ⟨j, hjk⟩ c.castSucc = B_next ⟨i, hi⟩ c.castSucc := by
            dsimp only [B_next]; unfold rowUpdate
            simp only [ite_true, congrFun (sri.hpref j hji) c.castSucc]
          rw [heq]
          have h1 : |(B_next ⟨i, hi⟩ c.castSucc : ℚ)| < (2 : ℚ) ^ (64 * FP_L_BTMP - 1) := by
            have h2 : 6 * (48 / 25 : ℚ) ^ i * p.S1 ^ 2 ≤ 6 * (48 / 25 : ℚ) ^ FP_N * p.S1 ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) (sq_nonneg _)
            exact lt_of_le_of_lt ((hB_next_bnd c.castSucc).trans h2) p.hSR_Btmp_fit
          have hI : |B_next ⟨i, hi⟩ c.castSucc| < 2 ^ (64 * FP_L_BTMP - 1) := int_abs_lt_pow2_of_rat h1
          exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
        have hmem_c10_s : MemExcept s c10 (fun a => InRange a (lay.slot 4) (lay.slot 5) ∨ InRange a (lay.slot 13) (lay.slot 14)) :=
          ((MemExcept.of_memOnlyIn_range hmem_sq_s).mono fun _ h => Or.inl h).trans
            ((MemExcept.of_mem_eq (hm_c9_z6.trans hmz6_q) _).trans
              ((MemExcept.of_memOnlyIn_range hmem_c10).mono fun a ha => by
                right; simp only [InRange, RectLayout.slot] at ha ⊢; have := p.hLBtmp_le_W; omega))
        -- Run fl_rect_updb!
        obtain ⟨u1, ru1, hpcu1, hregs_u1, hmem_u1, hbtmp_u1⟩ :=
          run_fl_rect_updb lay p (fun r c => B0 r c.castSucc) hjk q (fun c => B_cur ⟨i, hi⟩ c.castSucc) hprod_b_fit hres_b_fit
            hc10pc hregs_c10
            (by rw [hmem_c10_s (lay.sb + 72) (by omega) (by simp only [InRange, RectLayout.slot, RectLayout.tb]; omega), h72])
            hq_13_c10
            (fun r u hr hu => by
              rw [hmem_c10_s.getS_eq (lay.bAddr_ok hr hu).lt_pow64 (fun w hw => by simp only [InRange, RectLayout.slot, RectLayout.bAddr, RectLayout.bBase]; omega)]
              exact hB_mem r u hr hu)
            (fun t ht => by
              rw [hmem_c10_s.getS_eq (lay.btmpAddr_ok ht).lt_pow64 (fun w hw => by simp only [InRange, RectLayout.slot, RectLayout.btmpAddr, RectLayout.btmpBase, RectLayout.bBase]; omega)]
              exact hbtmp t ht)
        -- Overflow bounds for run_fl_rect_updm
        have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
        have hprod_m_fit : ∀ l < j, -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q * MU j l ∧ q * MU j l < 2 ^ (64 * FP_L_W - 1) := by
          intro l hl
          have hmu_le := p.dep_mu_abs_le_powP hk_le_N inv hji hl
          have h1 : |((q * MU j l : Int) : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
            push_cast; rw [abs_mul]
            have h2 : |(q : ℚ)| * |(MU j l : ℚ)| ≤ 3 * (48 / 25 : ℚ) ^ i * p.S1 * (2 : ℚ) ^ FP_P :=
              mul_le_mul hq_bnd hmu_le (abs_nonneg _) (by positivity)
            have h3 : 3 * (48 / 25 : ℚ) ^ i * p.S1 * (2 : ℚ) ^ FP_P ≤ 3 * (48 / 25 : ℚ) ^ FP_N * p.S1 * (2 : ℚ) ^ FP_P := by
              have hnn : 0 ≤ p.S1 * (2 : ℚ) ^ FP_P := mul_nonneg hS1_nn hP_pos.le
              calc 3 * (48 / 25 : ℚ) ^ i * p.S1 * (2 : ℚ) ^ FP_P
                  = (3 * (48 / 25 : ℚ) ^ i) * (p.S1 * (2 : ℚ) ^ FP_P) := by ring
                _ ≤ (3 * (48 / 25 : ℚ) ^ FP_N) * (p.S1 * (2 : ℚ) ^ FP_P) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hnn
                _ = 3 * (48 / 25 : ℚ) ^ FP_N * p.S1 * (2 : ℚ) ^ FP_P := by ring
            exact lt_of_le_of_lt (h2.trans h3) p.hSR_MU_fit
          have hI : |q * MU j l| < 2 ^ (64 * FP_L_W - 1) := int_abs_lt_pow2_of_rat h1
          exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
        have hres_m_fit : ∀ l < j, -(2 ^ (64 * FP_L_W - 1) : Int) ≤ MU_cur l - q * MU j l ∧
            MU_cur l - q * MU j l < 2 ^ (64 * FP_L_W - 1) := by
          intro l hl
          have hcur := hMU_cur_bnd l (by omega)
          rw [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos] at hcur
          have hmu_le := p.dep_mu_abs_le_powP hk_le_N inv hji hl
          have h1 : |((MU_cur l - q * MU j l : Int) : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
            push_cast
            have htri := abs_sub (MU_cur l : ℚ) ((q : ℚ) * (MU j l : ℚ))
            rw [abs_mul] at htri
            have hmul : |(q : ℚ)| * |(MU j l : ℚ)| ≤ 3 * (48 / 25 : ℚ) ^ i * p.S1 * (2 : ℚ) ^ FP_P :=
              mul_le_mul hq_bnd hmu_le (abs_nonneg _) (by positivity)
            have h2 : 6 * (48 / 25 : ℚ) ^ i * p.S1 * (2 : ℚ) ^ FP_P ≤ 6 * (48 / 25 : ℚ) ^ FP_N * p.S1 * (2 : ℚ) ^ FP_P := by
              have hnn : 0 ≤ p.S1 * (2 : ℚ) ^ FP_P := mul_nonneg hS1_nn hP_pos.le
              calc 6 * (48 / 25 : ℚ) ^ i * p.S1 * (2 : ℚ) ^ FP_P
                  = (6 * (48 / 25 : ℚ) ^ i) * (p.S1 * (2 : ℚ) ^ FP_P) := by ring
                _ ≤ (6 * (48 / 25 : ℚ) ^ FP_N) * (p.S1 * (2 : ℚ) ^ FP_P) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hnn
                _ = 6 * (48 / 25 : ℚ) ^ FP_N * p.S1 * (2 : ℚ) ^ FP_P := by ring
            have hsum : |(MU_cur l : ℚ)| + |(q : ℚ)| * |(MU j l : ℚ)| ≤ 6 * (48 / 25 : ℚ) ^ i * p.S1 * (2 : ℚ) ^ FP_P := by
              linarith
            exact lt_of_le_of_lt ((htri.trans hsum).trans h2) p.hSR_prod_fit
          have hI : |MU_cur l - q * MU j l| < 2 ^ (64 * FP_L_W - 1) := int_abs_lt_pow2_of_rat h1
          exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
        have hq4_u1 : getS u1 (lay.slot 4) FP_L_W = q := by
          rw [hmem_u1.getS_eq hslot4_ok.lt_pow64 (fun t ht => not_rectUpdbMod_slot4 lay p ht)]
          rw [hmem_c10.getS_eq hslot4_ok.lt_pow64 (Or.inl (by simp only [RectLayout.slot]; omega))]
          rw [getS_of_mem_eq (hm_c9_z6.trans hmz6_q), hq_slot4]
        -- Run fl_rect_updm!
        have h72_u1 : rdW u1 (lay.sb + 72) = BitVec.ofNat 64 j := by
          rw [hmem_u1 (lay.sb + 72) (by omega) (by
            simp only [RectUpdbMod, MulsHdr, InRange, RectLayout.slot, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]
            rintro (h|h|h|h|h) <;> omega)]
          rw [hmem_c10_s (lay.sb + 72) (by omega) (by simp only [InRange, RectLayout.slot, RectLayout.tb]; omega), h72]
        obtain ⟨u2, ru2, hpcu2, hregs_u2, hmem_u2, hmur_u2⟩ :=
          run_fl_rect_updm lay p MU hjk q MU_cur hprod_m_fit hres_m_fit
            hpcu1 hregs_u1 h72_u1 hq4_u1
            (fun t ht => by
              rw [hmem_u1.getS_eq (lay.muAddr_ok hjk ht).lt_pow64 (fun w hw => by
                have hlo : lay.muBase ≤ lay.muAddr j t + 8 * w := by simp only [RectLayout.muAddr]; omega
                have hle : lay.dBase ≤ lay.muBase := by simp only [RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase]; omega
                simp only [RectUpdbMod, MulsHdr, InRange, RectLayout.slot, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at hlo hle ⊢
                have := p.hLBtmp_le_W
                rintro (h|h|h|h|h) <;> omega)]
              rw [hmem_c10_s.getS_eq (lay.muAddr_ok hjk ht).lt_pow64 (fun w hw => by simp only [InRange, RectLayout.slot, RectLayout.muAddr, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase]; omega)]
              exact hMU_mem j t hji ht)
            (fun t ht => by
              rw [hmem_u1.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun w hw => by
                have hlo : lay.dBase ≤ lay.muRowAddr t + 8 * w := by
                  simp only [RectLayout.muRowAddr, RectLayout.muRowBase, RectLayout.rBase]; omega
                simp only [RectUpdbMod, MulsHdr, InRange, RectLayout.slot, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at hlo ⊢
                have := p.hLBtmp_le_W
                rintro (h|h|h|h|h) <;> omega)]
              rw [hmem_c10_s.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun w hw => by simp only [InRange, RectLayout.slot, RectLayout.muRowAddr, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase]; omega)]
              exact hMUr t (by omega))
        have hmem_z6_u2 : MemExcept z6 u2 (RectSRBodyMod lay) :=
          ((MemExcept.of_mem_eq hm_c9_z6 _).trans ((MemExcept.of_memOnlyIn_range hmem_c10).mono fun a ha => by
            right; right; right; left; simp only [InRange, RectLayout.slot] at ha ⊢; have := p.hLBtmp_le_W; omega)).trans
            ((hmem_u1.mono fun a ha => by
              rcases ha with h|h|h|h|h
              · right; left; exact h
              · right; right; left; exact h
              · right; right; right; left; simp only [InRange, RectLayout.slot] at h ⊢; have := p.h11Btmp_le_4W; omega
              · right; right; right; left; simp only [InRange, RectLayout.slot] at h ⊢; omega
              · right; right; right; right; left; exact h).trans
              (hmem_u2.mono fun a ha => by
                rcases ha with h|h|h|h
                · left; exact h
                · right; right; left; exact h
                · right; right; right; left; simp only [InRange, RectLayout.slot] at h ⊢; omega
                · right; right; right; right; right
                  simp only [InRange, RectLayout.muRowAddr, RectLayout.muBase] at h ⊢
                  have := Nat.mul_le_mul_right (8 * FP_L_W) hjk.le; omega))
        have hrc1_9 := ((((((((GuardedRunsLe.of_exact rc1).thenDo (GuardedRunsLe.of_exact rc2)).thenDo (GuardedRunsLe.of_exact rc3)).thenDo (GuardedRunsLe.of_exact rc4)).thenDo (GuardedRunsLe.of_exact rc5)).thenDo (GuardedRunsLe.of_exact rc6)).thenDo (GuardedRunsLe.of_exact rc7)).thenDo (GuardedRunsLe.of_exact rc8)).thenDo (GuardedRunsLe.of_exact rc9)
        refine ⟨u2, (((hrc1_9.thenDo rc10).thenDo ru1).thenDo ru2).mono (by omega) (by omega),
          hpcu2, hregs_u2, hmem_z6_u2,
          fun t ht => by
            rw [hmem_u2.getS_eq (lay.btmpAddr_ok ht).lt_pow64 (fun w hw => by
              have hhi : lay.btmpAddr t + 8 * w < lay.dBase := by
                have h1 : (t + 1) * (8 * FP_L_BTMP) ≤ k * (8 * FP_L_BTMP) := Nat.mul_le_mul_right _ ht
                rw [Nat.add_mul, one_mul] at h1; simp only [RectLayout.btmpAddr, RectLayout.dBase]; omega
              have hlo : lay.slot 18 ≤ lay.btmpAddr t + 8 * w := by
                simp only [RectLayout.slot, RectLayout.btmpAddr, RectLayout.btmpBase, RectLayout.bBase]; omega
              have hd_le : lay.dBase ≤ lay.muRowBase := by simp only [RectLayout.muRowBase, RectLayout.rBase]; omega
              simp only [RectUpdmMod, MulsHdr, InRange, RectLayout.slot, RectLayout.tb] at hhi hlo hd_le ⊢
              rintro (h|h|h|h) <;> omega)]
            rw [hbtmp_u1 t ht]; dsimp only [B_next]; unfold rowUpdate
            simp only [ite_true, congrFun (sri.hpref j hji) (⟨t, ht⟩ : Fin k).castSucc],
          fun t ht => by dsimp only [MU_next]; simp only [ht, ite_true]; exact hmur_u2 t ht⟩
    -- 1138..1141: f_j := j - 1; J fl_rect_sr (1011)
    obtain ⟨n1, rn1, hpcn1, hmn1, hx5_n1, hrn1⟩ := step_ld_ex (regions := regions) (s := sn)
      (idx := 2152) (addr := lay.sb + 72) (by omega) hpcn dec_2152
      (by rw [hregsn.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    have h72_sn : rdW sn (lay.sb + 72) = BitVec.ofNat 64 j := by
      rw [hmemn (lay.sb + 72) (by omega) (not_rectSRBodyMod_sb72 lay), rdW_of_mem_eq hmz6_q,
        hmem_sq_s.rdW_eq (by omega) (by simp only [RectLayout.slot, RectLayout.tb]; omega), h72]
    have hdec_val : BitVec.ofNat 64 j + signExtend12 (4095 : BitVec 12) =
        if j = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (j - 1) := by
      by_cases hj0 : j = 0
      · subst hj0; simp only [ite_true, sext12_neg1]; decide
      · simp only [hj0, ite_false]; exact bv64_sub_one (by omega) (by have := p.hN_lt; omega)
    obtain ⟨n2, rn2, hpcn2, hmn2, hx5_n2, hrn2⟩ := step_alu_ex (regions := regions) (s := n1)
      (idx := 2153) (rd := .x5) (val := if j = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (j - 1))
      (by omega) hpcn1 dec_2153 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx5_n1, h72_sn, hdec_val]) (by decide)
    obtain ⟨n3, rn3, hpcn3, hwr_n3, hfr_n3, hrn3⟩ := step_sd_ex (regions := regions) (s := n2)
      (idx := 2154) (addr := lay.sb + 72) (by omega) hpcn2 dec_2154
      (by rw [(hrn2 .x21 (by decide)).trans ((hrn1 .x21 (by decide)).trans hregsn.hx21),
        show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72w.1 hs72w.2.1 hs72w.2.2
    obtain ⟨n4, rn4, hpcn4, hmn4, hrn4⟩ := step_j_ex (regions := regions) (s := n3)
      (idx := 2155) (target := 2025) (by omega) hpcn3 dec_2155
      (pc_jal_bwd (idx := 2155) (off := 2096632) (target := 2025) (by decide) (by decide) (by omega) (by omega))
    have hregs_n4 : RectRegs lay n4 :=
      RectRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrn4 r).trans ((hrn3 r).trans ((hrn2 r hne5).trans (hrn1 r hne5)))) hregsn
    have hmem_step : MemExcept s n4 (RectSRMod lay) := by
      have h1 : MemExcept s z6 (RectSRMod lay) :=
        ((MemExcept.of_memOnlyIn_range hmem_sq_s).mono fun a ha => by
          right; right; right; right; left; simp only [InRange, RectLayout.slot] at ha ⊢; omega).trans
          (MemExcept.of_mem_eq hmz6_q _)
      have h2 : MemExcept z6 sn (RectSRMod lay) := hmemn.mono fun _ h => Or.inr h
      have h3 : MemExcept sn n4 (RectSRMod lay) :=
        ((MemExcept.of_mem_eq (hmn2.trans hmn1) _).trans
          (fun a halt hnot => hfr_n3 a halt (fun heq => hnot (by subst heq; left; rfl)))).trans
            (MemExcept.of_mem_eq hmn4 _)
      exact (h1.trans h2).trans h3
    have hmem_n4_sn : MemExcept sn n4 (fun a => a = lay.sb + 72) :=
      ((MemExcept.of_mem_eq (hmn2.trans hmn1) _).trans (fun a halt hnot => hfr_n3 a halt hnot)).trans
        (MemExcept.of_mem_eq hmn4 _)
    have htail_next : ∀ r (hr : i < r) (hrk : r < k+1), B_next ⟨r, hrk⟩ = B0 ⟨r, hrk⟩ := by
      intro r hr hrk
      funext c; dsimp only [B_next]; unfold rowUpdate
      have hne : (⟨r, hrk⟩ : Fin (k+1)) ≠ ⟨i, hi⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      simp only [hne, ite_false]; exact congrFun (htail r hr hrk) c
    have hbD_next : ∀ m ≤ k+1, bD (gramMat B_next) m = bD (gramMat B0) m := fun m hm =>
      (bD_rowUpdate_eq B_cur hji hi q hm).trans (hbD m hm)
    have hgs_next : ∀ t (ht : t < k+1), gsSqQ B_next t ht = gsSqQ B0 t ht := fun t ht =>
      (dep_rowUpdate_gso_all B_cur ⟨i,hi⟩ ⟨j,hjk⟩ hji q t ht).trans (hgs t ht)
    obtain ⟨sf, B', rf, hpcf, hregsf, hmemf, hlatf, hdetf, hpreff, htailf, hbDf, hgsf, hcutf, hredf, hbtmpf⟩ :=
      ih B_next MU_next n4 hsri_next htail_next hbD_next hgs_next (fun n => sameRowLat_trans (cutRows_update B_cur hji q n) (hcut n)) hpcn4 hregs_n4
        (by rw [rdW_of_mem_eq hmn4, hwr_n3, hx5_n2])
        (by rw [hmem_step.getS_eq hslot20_ok.lt_pow64 (fun t ht => not_rectSRMod_tone lay ht), htone])
        (fun r u hr hu => by
          rw [hmem_step.getS_eq (lay.bAddr_ok hr hu).lt_pow64 (fun t ht => not_rectSRMod_bAddr lay hr hu ht)]
          exact hB_mem r u hr hu)
        (fun a b ha hb => by
          rw [hmem_step.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun t _ => not_rectSRMod_muAddr lay)]
          exact hMU_mem a b ha hb)
        (fun t ht => by
          rw [hmem_n4_sn.getS_eq (lay.btmpAddr_ok ht).lt_pow64 (fun w _ => by simp only [RectLayout.btmpAddr, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega)]
          exact hbtmp_n t ht)
        (fun t ht => by
          rw [hmem_n4_sn.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun w _ => by simp only [RectLayout.muRowAddr, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega)]
          exact hMUr_n t ht)
    have hmax1 : max (FP_L_W - FP_P_WORDS) FP_L_W = FP_L_W := Nat.max_eq_right (by omega)
    have hr1_12 := (((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)
    have hr14_19 := (((((GuardedRunsLe.of_exact r14).thenDo (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)
    have hrz1_5 := ((((GuardedRunsLe.of_exact rz1).thenDo (GuardedRunsLe.of_exact rz2)).thenDo (GuardedRunsLe.of_exact rz3)).thenDo (GuardedRunsLe.of_exact rz4)).thenDo (GuardedRunsLe.of_exact rz5)
    have hrn1_4 := (((GuardedRunsLe.of_exact rn1).thenDo (GuardedRunsLe.of_exact rn2)).thenDo (GuardedRunsLe.of_exact rn3)).thenDo (GuardedRunsLe.of_exact rn4)
    have hr_body := ((((((hr1_12.thenDo r13).thenDo hr14_19).thenDo rq).thenDo hrz1_5).thenDo rz6).thenDo rn).thenDo hrn1_4
    refine ⟨sf, B', (hr_body.thenDo rf).mono (by rw [hmax1, add_mul, one_mul]; omega) (by rw [hmax1, add_mul, one_mul]; simp only [instructionCycles]; omega),
      hpcf, hregsf, hmem_step.trans hmemf, hlatf, hdetf, hpreff, htailf, hbDf, hgsf, hcutf, hredf, hbtmpf⟩

/-- Full verified `fl_rect_sr` (`1008..1141` -> `1142`): 1-pass backward size-reduction of row `i`. -/
theorem run_fl_rect_sr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (p : FPParams)
    (B0 : Fin (k+1) → Fin (k+1) → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (MU_row : Nat → Int)
    {s : State} {i : Nat} (hi1 : 1 ≤ i) (hi : i < k+1)
    (inv : DepCholeskyInv B0 MU D i FP_P p.alpha)
    (hrows_S1 : ∀ a (ha : a < k+1), rowSqQ B0 a ha ≤ p.S1 ^ 2)
    (hMU_init : ∀ l (hl : l < i),
      |(MU_row l : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B0 i l hi (by omega)| ≤
        4 * ((10 : ℚ) ^ l * p.S1 / (2 : ℚ) ^ FP_P))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2022))
    (hregs : RectRegs lay s)
    (h64 : rdW s (lay.sb + 64) = BitVec.ofNat 64 i)
    (htone : getS s (lay.slot 20) FP_L_W = 1)
    (hB_mem : ∀ r u (hr : r < k+1) (hu : u < k), getS s (lay.bAddr r u) FP_L_B = B0 ⟨r, hr⟩ (⟨u, hu⟩ : Fin k).castSucc)
    (hMU_mem : ∀ a b, a < i → b < a → getS s (lay.muAddr a b) FP_L_MU = MU a b)
    (hbtmp : ∀ t (ht : t < k), getS s (lay.btmpAddr t) FP_L_BTMP = B0 ⟨i, hi⟩ (⟨t, ht⟩ : Fin k).castSucc)
    (hMUr : ∀ t < i, getS s (lay.muRowAddr t) FP_L_W = MU_row t) :
    ∃ (sf : State) (B' : Fin (k+1) → Fin (k+1) → Int),
      GuardedRunsLe regions s sf (cyFPSR k) (cyFPSR k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 2156) ∧
      RectRegs lay sf ∧
      MemExcept s sf (RectSRMod lay) ∧
      SameRowLat B' B0 ∧
      (Matrix.of B').det = (Matrix.of B0).det ∧
      (∀ a (ha : a < i), B' ⟨a, by omega⟩ = B0 ⟨a, by omega⟩) ∧
      (∀ a (_ha : i < a) (hak : a < k+1), B' ⟨a, hak⟩ = B0 ⟨a, hak⟩) ∧
      (∀ m ≤ k+1, bD (gramMat B') m = bD (gramMat B0) m) ∧
        (∀ t (ht : t < k+1), gsSqQ B' t ht = gsSqQ B0 t ht) ∧
        (∀ n, SameRowLat (cutRows B' n) (cutRows B0 n)) ∧
      (∀ l (hl : l < i), |gsMuQ B' i l hi (by omega)| ≤ 501 / 1000) ∧
      (∀ t (ht : t < k), getS sf (lay.btmpAddr t) FP_L_BTMP = B' ⟨i, hi⟩ (⟨t, ht⟩ : Fin k).castSucc) := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs72w := hhdr.word (show 9 < 32 by decide)
  have hslot20_ok : BufOk regions (lay.slot 20) FP_L_W true := by simpa using lay.slot_ok (idx := 20) (w := 1) (by decide)
  -- 1008..1010: LD x5, 64(x21); ADDI x5, x5, -1; SD x5, 72(x21)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
    (idx := 2022) (addr := lay.sb + 64) (by omega) hpc dec_2022
    (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_addi_neg1_ex (idx := 2023) (rd := .x5)
    (by omega) hpc1 dec_2023 (hx5_1.trans h64) hi1 (by have := lay.hkRows; have := p.hN_lt; omega) (by decide)
  obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (regions := regions) (s := s2)
    (idx := 2024) (addr := lay.sb + 72) (by omega) hpc2 dec_2024
    (by rw [(hr2 .x21 (by decide)).trans ((hr1 .x21 (by decide)).trans hregs.hx21),
      show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
    hs72w.1 hs72w.2.1 hs72w.2.2
  have hregs3 : RectRegs lay s3 :=
    RectRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr3 r).trans ((hr2 r hne5).trans (hr1 r hne5))) hregs
  have hmem3 : MemExcept s s3 (fun a => a = lay.sb + 72) :=
    (MemExcept.of_mem_eq (hm2.trans hm1) _).trans (fun a halt hnot => hfr3 a halt hnot)
  have hsri0 : FPSizeRedInv B0 B0 MU MU_row i i FP_P hi p.S1 :=
    { hrem := le_rfl
      hlat := sameRowLat_refl B0
      hdet := rfl
      hpref := fun _ _ => rfl
      hred := fun t ht1 ht2 => by omega
      hmag := fun l hl => by
        have h1 := (dep_gsR_abs_le inv hi p.hS1_ge (hrows_S1 i hi) hl).2
        have h2 : (6 / 5 : ℚ) ^ l ≤ (6 / 5 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
        have h3 : p.S1 * (6 / 5 : ℚ) ^ l ≤ p.S1 * (6 / 5 : ℚ) ^ i :=
          mul_le_mul_of_nonneg_left h2 (by linarith [p.hS1_ge])
        simp only [Nat.sub_self, pow_zero, one_mul]; linarith
      herr := fun l hl => by
        simp only [Nat.sub_self, pow_zero, sub_self, mul_zero, zero_mul, add_zero]
        exact hMU_init l hl
      hbnd := fun c => by
        simp only [Nat.sub_self, pow_zero, sub_self, mul_zero, zero_mul, add_zero]
        exact entry_abs_le_of_rowSqQ B0 hi (by linarith [p.hS1_ge]) (hrows_S1 i hi) c }
  obtain ⟨sf, B', rf, hpcf, hregsf, hmemf, hlatf, hdetf, hpreff, htailf, hbDf, hgsf, hcutf, hredf, hbtmpf⟩ :=
    fl_rect_sr_loop lay p B0 MU D hi1 hi inv hrows_S1 i B0 MU_row s3 hsri0 (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun n => sameRowLat_refl _) hpc3 hregs3
      (by simp only [show i ≠ 0 by omega, ite_false]; exact hwr3.trans hx5_2)
      (by rw [hmem3.getS_eq hslot20_ok.lt_pow64 (fun t _ => by simp only [RectLayout.slot, RectLayout.tb]; omega), htone])
      (fun r u hr hu => by rw [hmem3.getS_eq (lay.bAddr_ok hr hu).lt_pow64 (fun t _ => by simp only [RectLayout.bAddr, RectLayout.bBase, RectLayout.tb]; omega)]; exact hB_mem r u hr hu)
      (fun a b ha hb => by rw [hmem3.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun t _ => by simp only [RectLayout.muAddr, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega)]; exact hMU_mem a b ha hb)
      (fun t ht => by rw [hmem3.getS_eq (lay.btmpAddr_ok ht).lt_pow64 (fun w _ => by simp only [RectLayout.btmpAddr, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega)]; exact hbtmp t ht)
      (fun t ht => by rw [hmem3.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun w _ => by simp only [RectLayout.muRowAddr, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega)]; exact hMUr t ht)
  have hi_le_k : i ≤ k := by omega
  have hmul : i * (60 + (7 + 9 * FP_L_W) + (4 + 15 * FP_L_W) + (8 + 8 * FP_L_W) + (4 + 8 * FP_L_BTMP) + cyFPUpdb k + cyFPUpdm k) ≤
      k * (60 + (7 + 9 * FP_L_W) + (4 + 15 * FP_L_W) + (8 + 8 * FP_L_W) + (4 + 8 * FP_L_BTMP) + cyFPUpdb k + cyFPUpdm k) :=
    Nat.mul_le_mul_right _ hi_le_k
  have hr_pre := ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)
  refine ⟨sf, B', (hr_pre.thenDo rf).mono (by unfold cyFPSR; omega) (by unfold cyFPSR; omega),
    hpcf, hregsf, (hmem3.mono fun _ h => Or.inl h).trans hmemf, hlatf, hdetf, hpreff, htailf, hbDf, hgsf, hcutf, hredf, hbtmpf⟩


#print axioms run_fl_rect_sr
end HermiteSVP.Gen
