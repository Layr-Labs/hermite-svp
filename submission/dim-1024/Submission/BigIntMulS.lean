import Submission.BigIntMul

/-!
# Verified Signed Multi-Limb Multiplication (`bi_mul_s`, Universal in `L`)

`bi_mul_s` (269..336): computes `getS s' dst (2 * L) = getS s pa L * getS s pb L` for ALL signed
`L`-limb inputs `pa, pb` (including `-2^(64*L - 1)`!).
Uses header slots `24, 128..159, 208..215` and temp slots `T_SA = 9`, `T_SB = 10` (each `L` limbs).
-/

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

theorem taddr_mul_eq {tb slot L : Nat} (htb : tb + slot * (8 * L) < 2 ^ 64) :
    BitVec.ofNat 64 tb + BitVec.ofNat 64 slot * BitVec.ofNat 64 (8 * L) =
      BitVec.ofNat 64 (tb + slot * (8 * L)) := by
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]

theorem getS_msb_is_neg {s : State} {ptr L : Nat} (hL : 0 < L) :
    (rdW s (ptr + 8 * (L - 1))).toNat < 2 ^ 63 ↔ 0 ≤ getS s ptr L := by
  unfold getS; dsimp only
  rw [getU_split_top s ptr L hL]
  have h1 := getU_lt s ptr (L - 1)
  have hp : 2 ^ (64 * L) = 2 ^ 64 * 2 ^ (64 * (L - 1)) := by
    rw [show 64 * L = 64 + 64 * (L - 1) by omega, Nat.pow_add]
  have hph : 2 ^ (64 * L - 1) = 2 ^ 63 * 2 ^ (64 * (L - 1)) := by
    rw [show 64 * L - 1 = 63 + 64 * (L - 1) by omega, Nat.pow_add]
  set P := 2 ^ (64 * (L - 1))
  have hP : 0 < P := by positivity
  set u := getU s ptr (L - 1)
  set w := (rdW s (ptr + 8 * (L - 1))).toNat
  have hw := (rdW s (ptr + 8 * (L - 1))).isLt
  have hcond : u + w * P < 2 ^ (64 * L - 1) ↔ w < 2 ^ 63 := by
    rw [hph]; constructor <;> intro h <;> nlinarith
  by_cases hs : w < 2 ^ 63
  · rw [if_pos (hcond.mpr hs)]; exact ⟨fun _ => by positivity, fun _ => hs⟩
  · rw [if_neg (fun h => hs (hcond.mp h))]
    constructor
    · intro h; exact (hs h).elim
    · intro h; have : (u : Int) + (w : Int) * P < (2 ^ 64 : Int) * P := by
        have h1Z : (u : Int) < P := by exact_mod_cast h1
        have hwZ : (w : Int) < 2 ^ 64 := by exact_mod_cast hw
        have hPZ : (0 : Int) < P := by exact_mod_cast hP
        nlinarith
      have hsub : ((u + w * P : Nat) : Int) - ((2 ^ (64 * L) : Nat) : Int) < 0 := by
        rw [hp]; push_cast; linarith
      linarith

theorem getU_abs_of_getS {s s' : State} {dst src L : Nat} (hL : 0 < L)
    (habs : if 0 ≤ getS s src L then getU s' dst L = getU s src L
            else getU s' dst L = (2 ^ (64 * L) - getU s src L) % 2 ^ (64 * L)) :
    (getU s' dst L : Int) = |getS s src L| := by
  unfold getS at habs ⊢; dsimp only at habs ⊢
  have hlt := getU_lt s src L
  have hp : 2 ^ (64 * L) = 2 * 2 ^ (64 * L - 1) := by
    conv_lhs => rw [show 64 * L = (64 * L - 1) + 1 by omega, Nat.pow_succ]
    ring
  by_cases hs : getU s src L < 2 ^ (64 * L - 1)
  · rw [if_pos hs] at habs ⊢
    rw [if_pos (by positivity)] at habs
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast habs
  · rw [if_neg hs] at habs ⊢
    have hneg : (getU s src L : Int) - (2 ^ (64 * L) : Nat) < 0 := by omega
    rw [if_neg (by omega)] at habs
    have hmod : (2 ^ (64 * L) - getU s src L) % 2 ^ (64 * L) = 2 ^ (64 * L) - getU s src L :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod] at habs
    rw [abs_of_neg hneg]
    have : (getU s' dst L : Int) = (2 ^ (64 * L) : Int) - (getU s src L : Int) := by
      rw [habs, Nat.cast_sub hlt.le]; push_cast; rfl
    push_cast at hneg ⊢; linarith

private theorem getS_abs_le {s : State} {ptr L : Nat} (hLpos : 0 < L) :
    |getS s ptr L| ≤ 2 ^ (64 * L - 1) := by
  have hlt : (getU s ptr L : Int) < 2 ^ (64 * L) := by
    have := getU_lt s ptr L
    exact_mod_cast this
  have hp : (2 ^ (64 * L) : Int) = 2 * 2 ^ (64 * L - 1) := by
    conv_lhs => rw [show 64 * L = (64 * L - 1) + 1 by omega, pow_succ]
    ring
  unfold getS; dsimp only
  split_ifs with hs
  · rw [abs_of_nonneg (by positivity)]; exact_mod_cast hs.le
  · have hs' : (2 ^ (64 * L - 1) : Int) ≤ (getU s ptr L : Int) := by exact_mod_cast Nat.le_of_not_lt hs
    rw [show ((2 ^ (64 * L) : Nat) : Int) = (2 ^ (64 * L) : Int) by simp]
    rw [abs_of_neg (by linarith)]
    linarith

/-- Header slots written by `bi_mul_s`: `sb+24`, `sb+32`, `sb+128..159`, `sb+208`. -/
def MulsHdr (sb a : Nat) : Prop :=
  a = sb + 24 ∨ a = sb + 32 ∨ InRange a (sb + 128) (sb + 160) ∨ a = sb + 208

private theorem ms_sign_helper {regions : MemoryRegions} {s : State} {pa pb L T sb tb ret : Nat}
    (hpa : BufOk regions pa L false) (hpb : BufOk regions pb L false)
    (hLpos : 0 < L) (hL : L < 2 ^ 59) (hret : 4096 + 4 * ret < 2 ^ 64) (hLT : L ≤ T)
    (hsa : BufOk regions (tb + 9 * (8 * T)) L true)
    (hsb : BufOk regions (tb + 10 * (8 * T)) L true)
    (hhdr : HdrOk regions sb)
    (hdisj_sa_a : tb + 9 * (8 * T) + 8 * L ≤ pa ∨ pa + 8 * L ≤ tb + 9 * (8 * T))
    (hdisj_sb_b : tb + 10 * (8 * T) + 8 * L ≤ pb ∨ pb + 8 * L ≤ tb + 10 * (8 * T))
    (hdisj_sa_b : tb + 9 * (8 * T) + 8 * L ≤ pb ∨ pb + 8 * L ≤ tb + 9 * (8 * T))
    (hdisj_sa_hdr : tb + 9 * (8 * T) + 8 * L ≤ sb ∨ sb + 256 ≤ tb + 9 * (8 * T))
    (hdisj_sb_hdr : tb + 10 * (8 * T) + 8 * L ≤ sb ∨ sb + 256 ≤ tb + 10 * (8 * T))
    (hdisj_sa_sb : tb + 9 * (8 * T) + 8 * L ≤ tb + 10 * (8 * T))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 284))
    (h21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 tb)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 (8 * T))
    (hx6 : s.getReg .x6 = (if 0 ≤ getS s pa L then 0#64 else 1#64))
    (hpa_s : rdW s (sb + 136) = BitVec.ofNat 64 pa)
    (hpb_s : rdW s (sb + 144) = BitVec.ofNat 64 pb)
    (hL_s : rdW s (sb + 152) = BitVec.ofNat 64 L)
    (hkeep_s : ∀ r, IsCalleeSaved r → s.getReg r = s.getReg r) :
    ∃ s' : State, GuardedRunsLe regions s s' (39 + 22 * L) (43 + 22 * L) ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * 319) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → s'.getReg r = s.getReg r) ∧
      MemExcept s s' (fun a => InRange a (tb + 9 * (8 * T)) (tb + 9 * (8 * T) + 8 * L) ∨
        InRange a (tb + 10 * (8 * T)) (tb + 10 * (8 * T) + 8 * L)) ∧
      (getU s' (tb + 9 * (8 * T)) L : Int) = |getS s pa L| ∧
      (getU s' (tb + 10 * (8 * T)) L : Int) = |getS s pb L| := by
  have _ := hkeep_s
  let sa := tb + 9 * (8 * T)
  let sb_t := tb + 10 * (8 * T)
  have hsa_le_sbt : sa + 8 * L ≤ sb_t := by dsimp [sa, sb_t]; omega
  have hsa_lt := hsa.lt_pow64
  have hsb_lt := hsb.lt_pow64
  have hpa_lt := hpa.lt_pow64
  have hpb_lt := hpb.lt_pow64
  have hhdr_lt := hhdr.lt_pow64
  -- Step A: write abs(pa) to T_SA (either bi_copy at 285..291 or bi_neg at 292..297)
  have stepA : ∃ sA : State, GuardedRunsLe regions s sA (12 + 11 * L) (14 + 11 * L) ∧
      sA.pc = BitVec.ofNat 64 (4096 + 4 * 298) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sA.getReg r = s.getReg r) ∧
      MemOnlyIn s sA sa (sa + 8 * L) ∧
      (getU sA sa L : Int) = |getS s pa L| := by
    by_cases hneg : 0 ≤ getS s pa L
    · obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 284) (target := 285)
        (by omega) hpc dec_284 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx6, if_pos hneg, getReg_x0]; simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, hpc]; exact congrArg s.setPC (pc_add4 284))
      obtain ⟨s2, r2, hpc2, hm2, hx10_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 285)
        (rd := .x10) (val := BitVec.ofNat 64 9) (by omega) hpc1 dec_285 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [getReg_x0, show (0#64 + signExtend12 9 : BitVec 64) = 9#64 by decide]) (by decide)
      obtain ⟨s3, r3, hpc3, hm3, hx10_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 286)
        (rd := .x10) (val := BitVec.ofNat 64 (9 * (8 * T))) (by omega) hpc2 dec_286 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [hx10_2, (hr2 .x18 (by decide)).trans ((hr1 .x18).trans h18), ← BitVec.ofNat_mul]) (by decide)
      obtain ⟨s4, r4, hpc4, hm4, hx10_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 287)
        (rd := .x10) (val := BitVec.ofNat 64 sa) (by omega) hpc3 dec_287 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [(hr3 .x22 (by decide)).trans ((hr2 .x22 (by decide)).trans ((hr1 .x22).trans h22)), hx10_3, bv64_add]) (by decide)
      have h136 := hhdr.toRead.word (show 17 < 32 by decide)
      have h152 := hhdr.toRead.word (show 19 < 32 by decide)
      have h21_4 : s4.getReg .x21 = BitVec.ofNat 64 sb := (hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21 (by decide)).trans ((hr1 .x21).trans h21)))
      obtain ⟨s5, r5, hpc5, hm5, hx11_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4) (idx := 288)
        (addr := sb + 136) (by omega) hpc4 dec_288 (by rw [h21_4, show (136 : BitVec 12) = BitVec.ofNat 12 136 from rfl, bv64_add_sext12_nat (off := 136) (by decide)]) h136.1 h136.2.1 h136.2.2 (by decide)
      obtain ⟨s6, r6, hpc6, hm6, hx12_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5) (idx := 289)
        (addr := sb + 152) (by omega) hpc5 dec_289 (by rw [(hr5 .x21 (by decide)).trans h21_4, show (152 : BitVec 12) = BitVec.ofNat 12 152 from rfl, bv64_add_sext12_nat (off := 152) (by decide)]) h152.1 h152.2.1 h152.2.2 (by decide)
      obtain ⟨s7, r7, hpc7, hm7, hx1_7, hr7⟩ := step_jal_ex (regions := regions) (s := s6) (idx := 290) (target := lbl_bi_copy)
        (by omega) hpc6 dec_290 (pc_jal_bwd (off := 2096388) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
      have hm7_eq : s7.mem = s.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
      obtain ⟨s8, r8, hpc8, hreg8, hmem8, hU8, _⟩ := run_bi_copy hsa hpa (Or.inr hdisj_sa_a) (by omega) (by omega) hpc7 hx1_7
        ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans hx10_4)))
        ((hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans (hx11_5.trans (by simp [rdW, MachineState.getMem, hm4, hm3, hm2, hm1]; exact hpa_s))))
        ((hr7 .x12 (by decide)).trans (hx12_6.trans (by simp [rdW, MachineState.getMem, hm5, hm4, hm3, hm2, hm1]; exact hL_s)))
      obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_j_ex (regions := regions) (s := s8) (idx := 291) (target := 298)
        (by omega) hpc8 dec_291 (pc_jal_fwd (off := 28) (by decide) (by decide))
      have hU_eq : getU s9 sa L = getU s pa L := by
        rw [show getU s9 sa L = getU s8 sa L from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hm9], hU8]
        exact getU_congr fun j _ => by simp [rdW, MachineState.getMem, hm7_eq]
      refine ⟨s9, ((GuardedRunsLe.of_exact ((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7)).thenDo r8).thenDo (GuardedRunsLe.of_exact r9)
          |>.mono (by dsimp; omega) (by dsimp; simp only [instructionCycles]; omega), hpc9,
        fun r hr hne => (hr9 r).trans ((hreg8 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (hne rfl).elim | decide)).trans
          (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · exact (hne rfl).elim
              all_goals exact (hr7 _ (by decide)).trans ((hr6 _ (by decide)).trans ((hr5 _ (by decide)).trans ((hr4 _ (by decide)).trans ((hr3 _ (by decide)).trans ((hr2 _ (by decide)).trans (hr1 _)))))))),
        (MemOnlyIn.of_mem_eq hm7_eq _ _).trans (hmem8.trans (MemOnlyIn.of_mem_eq hm9 _ _)),
        getU_abs_of_getS hLpos (by rw [if_pos hneg]; exact hU_eq)⟩
    · obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 284) (target := 292)
        (by omega) hpc dec_284 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx6, if_neg hneg, getReg_x0, if_pos (by decide), hpc]
            rw [show (32 : BitVec 13) = BitVec.ofNat 13 32 from rfl]
            exact congrArg s.setPC (pc_branch_fwd (idx := 284) (target := 292) (off := 32) (by decide) (by decide)))
      obtain ⟨s2, r2, hpc2, hm2, hx10_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 292)
        (rd := .x10) (val := BitVec.ofNat 64 9) (by omega) hpc1 dec_292 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [getReg_x0, show (0#64 + signExtend12 9 : BitVec 64) = 9#64 by decide]) (by decide)
      obtain ⟨s3, r3, hpc3, hm3, hx10_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 293)
        (rd := .x10) (val := BitVec.ofNat 64 (9 * (8 * T))) (by omega) hpc2 dec_293 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [hx10_2, (hr2 .x18 (by decide)).trans ((hr1 .x18).trans h18), ← BitVec.ofNat_mul]) (by decide)
      obtain ⟨s4, r4, hpc4, hm4, hx10_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 294)
        (rd := .x10) (val := BitVec.ofNat 64 sa) (by omega) hpc3 dec_294 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [(hr3 .x22 (by decide)).trans ((hr2 .x22 (by decide)).trans ((hr1 .x22).trans h22)), hx10_3, bv64_add]) (by decide)
      have h136 := hhdr.toRead.word (show 17 < 32 by decide)
      have h152 := hhdr.toRead.word (show 19 < 32 by decide)
      have h21_4 : s4.getReg .x21 = BitVec.ofNat 64 sb := (hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21 (by decide)).trans ((hr1 .x21).trans h21)))
      obtain ⟨s5, r5, hpc5, hm5, hx11_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4) (idx := 295)
        (addr := sb + 136) (by omega) hpc4 dec_295 (by rw [h21_4, show (136 : BitVec 12) = BitVec.ofNat 12 136 from rfl, bv64_add_sext12_nat (off := 136) (by decide)]) h136.1 h136.2.1 h136.2.2 (by decide)
      obtain ⟨s6, r6, hpc6, hm6, hx12_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5) (idx := 296)
        (addr := sb + 152) (by omega) hpc5 dec_296 (by rw [(hr5 .x21 (by decide)).trans h21_4, show (152 : BitVec 12) = BitVec.ofNat 12 152 from rfl, bv64_add_sext12_nat (off := 152) (by decide)]) h152.1 h152.2.1 h152.2.2 (by decide)
      obtain ⟨s7, r7, hpc7, hm7, hx1_7, hr7⟩ := step_jal_ex (regions := regions) (s := s6) (idx := 297) (target := lbl_bi_neg)
        (by omega) hpc6 dec_297 (pc_jal_bwd (off := 2096440) (by decide) (by decide) (by omega) (by simp [lbl_bi_neg])) (by decide)
      have hm7_eq : s7.mem = s.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
      obtain ⟨s8, r8, hpc8, hreg8, hmem8, hU8⟩ := run_bi_neg hsa hpa (Or.inr hdisj_sa_a) (by omega) (by omega) hpc7 hx1_7
        ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans hx10_4)))
        ((hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans (hx11_5.trans (by simp [rdW, MachineState.getMem, hm4, hm3, hm2, hm1]; exact hpa_s))))
        ((hr7 .x12 (by decide)).trans (hx12_6.trans (by simp [rdW, MachineState.getMem, hm5, hm4, hm3, hm2, hm1]; exact hL_s)))
      have hU_eq : getU s8 sa L = (2 ^ (64 * L) - getU s pa L) % 2 ^ (64 * L) := by
        rw [hU8]; congr 2; exact getU_congr fun j _ => by simp [rdW, MachineState.getMem, hm7_eq]
      refine ⟨s8, ((GuardedRunsLe.of_exact ((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7)).thenDo r8)
          |>.mono (by dsimp; omega) (by dsimp; simp only [instructionCycles]; omega), hpc8,
        fun r hr hne => (hreg8 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (hne rfl).elim | decide)).trans
          (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · exact (hne rfl).elim
              all_goals exact (hr7 _ (by decide)).trans ((hr6 _ (by decide)).trans ((hr5 _ (by decide)).trans ((hr4 _ (by decide)).trans ((hr3 _ (by decide)).trans ((hr2 _ (by decide)).trans (hr1 _))))))),
        (MemOnlyIn.of_mem_eq hm7_eq _ _).trans hmem8,
        getU_abs_of_getS hLpos (by rw [if_neg hneg]; exact hU_eq)⟩
  -- Step B (298..318): identical logic writing abs(pb) to T_SB
  obtain ⟨sA, rA, hpcA, hregA, hmemA, hAbsA⟩ := stepA
  have h144 := hhdr.toRead.word (show 18 < 32 by decide)
  have h152 := hhdr.toRead.word (show 19 < 32 by decide)
  have h21A : sA.getReg .x21 = BitVec.ofNat 64 sb := (hregA .x21 (by simp [IsCalleeSaved]) (by decide)).trans h21
  have h22A : sA.getReg .x22 = BitVec.ofNat 64 tb := (hregA .x22 (by simp [IsCalleeSaved]) (by decide)).trans h22
  have h18A : sA.getReg .x18 = BitVec.ofNat 64 (8 * T) := (hregA .x18 (by simp [IsCalleeSaved]) (by decide)).trans h18
  obtain ⟨sb1, rb1, hpcb1, hmb1, hx5_b1, hrb1⟩ := step_ld_ex (regions := regions) (s := sA) (idx := 298)
    (addr := sb + 152) (by omega) hpcA dec_298 (by rw [h21A, show (152 : BitVec 12) = BitVec.ofNat 12 152 from rfl, bv64_add_sext12_nat (off := 152) (by decide)]) h152.1 h152.2.1 h152.2.2 (by decide)
  have hx5_L : sb1.getReg .x5 = BitVec.ofNat 64 L :=
    hx5_b1.trans ((hmemA.rdW_eq (by omega) (by rcases hdisj_sa_hdr with h | h <;> omega)).trans hL_s)
  obtain ⟨sb2, rb2, hpcb2, hmb2, hx5_b2, hrb2⟩ := step_alu_ex (regions := regions) (s := sb1) (idx := 299)
    (rd := .x5) (val := BitVec.ofNat 64 (L - 1)) (by omega) hpcb1 dec_299 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx5_L, bv64_sub_one hLpos (by omega)]) (by decide)
  obtain ⟨sb3, rb3, hpcb3, hmb3, hx5_b3, hrb3⟩ := step_alu_ex (regions := regions) (s := sb2) (idx := 300)
    (rd := .x5) (val := BitVec.ofNat 64 (8 * (L - 1))) (by omega) hpcb2 dec_300 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx5_b2, slli3_eq_mul8 (by omega)]) (by decide)
  have h21_b3 : sb3.getReg .x21 = BitVec.ofNat 64 sb := (hrb3 .x21 (by decide)).trans ((hrb2 .x21 (by decide)).trans ((hrb1 .x21 (by decide)).trans h21A))
  obtain ⟨sb4, rb4, hpcb4, hmb4, hx7_b4, hrb4⟩ := step_ld_ex (regions := regions) (s := sb3) (idx := 301)
    (addr := sb + 144) (by omega) hpcb3 dec_301 (by rw [h21_b3, show (144 : BitVec 12) = BitVec.ofNat 12 144 from rfl, bv64_add_sext12_nat (off := 144) (by decide)]) h144.1 h144.2.1 h144.2.2 (by decide)
  have hx7_pb : sb4.getReg .x7 = BitVec.ofNat 64 pb :=
    hx7_b4.trans (by simp [rdW, MachineState.getMem, hmb3, hmb2, hmb1]
                     exact (hmemA.rdW_eq (by omega) (by rcases hdisj_sa_hdr with h | h <;> omega)).trans hpb_s)
  obtain ⟨sb5, rb5, hpcb5, hmb5, hx7_b5, hrb5⟩ := step_alu_ex (regions := regions) (s := sb4) (idx := 302)
    (rd := .x7) (val := BitVec.ofNat 64 (pb + 8 * (L - 1))) (by omega) hpcb4 dec_302 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx7_pb, (hrb4 .x5 (by decide)).trans hx5_b3, bv64_add]) (by decide)
  have hpb_top := hpb.word (show L - 1 < L by omega)
  obtain ⟨sb6, rb6, hpcb6, hmb6, hx7_b6, hrb6⟩ := step_ld_ex (regions := regions) (s := sb5) (idx := 303)
    (addr := pb + 8 * (L - 1)) (by omega) hpcb5 dec_303 (by rw [hx7_b5, sext12_zero, BitVec.add_zero]) hpb_top.1 hpb_top.2.1 hpb_top.2.2 (by decide)
  have htop_b_eq : sb6.getReg .x7 = rdW s (pb + 8 * (L - 1)) := by
    rw [hx7_b6]; simp [rdW, MachineState.getMem, hmb5, hmb4, hmb3, hmb2, hmb1]
    exact hmemA.rdW_eq (by omega) (by rcases hdisj_sa_b with h | h <;> omega)
  obtain ⟨sb7, rb7, hpcb7, hmb7, hx7_b7, hrb7⟩ := step_alu_ex (regions := regions) (s := sb6) (idx := 304)
    (rd := .x7) (val := if 0 ≤ getS s pb L then 0#64 else 1#64) (by omega) hpcb6 dec_304 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [htop_b_eq, bv64_srli63_msb]
        by_cases hneg : 0 ≤ getS s pb L
        · rw [if_pos ((getS_msb_is_neg hLpos).mpr hneg), if_pos hneg]
        · rw [if_neg (fun h => hneg ((getS_msb_is_neg hLpos).mp h)), if_neg hneg]) (by decide)
  have hmb7_eq : sb7.mem = sA.mem := hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1)))))
  have h21_b7 : sb7.getReg .x21 = BitVec.ofNat 64 sb := (hrb7 .x21 (by decide)).trans ((hrb6 .x21 (by decide)).trans ((hrb5 .x21 (by decide)).trans ((hrb4 .x21 (by decide)).trans h21_b3)))
  have h22_b7 : sb7.getReg .x22 = BitVec.ofNat 64 tb := (hrb7 .x22 (by decide)).trans ((hrb6 .x22 (by decide)).trans ((hrb5 .x22 (by decide)).trans ((hrb4 .x22 (by decide)).trans ((hrb3 .x22 (by decide)).trans ((hrb2 .x22 (by decide)).trans ((hrb1 .x22 (by decide)).trans h22A))))))
  have h18_b7 : sb7.getReg .x18 = BitVec.ofNat 64 (8 * T) := (hrb7 .x18 (by decide)).trans ((hrb6 .x18 (by decide)).trans ((hrb5 .x18 (by decide)).trans ((hrb4 .x18 (by decide)).trans ((hrb3 .x18 (by decide)).trans ((hrb2 .x18 (by decide)).trans ((hrb1 .x18 (by decide)).trans h18A))))))
  have hkeep_b7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → sb7.getReg r = s.getReg r := fun r hr hne => by
    have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h7 : r ≠ .x7 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrb7 r h7).trans ((hrb6 r h7).trans ((hrb5 r h7).trans ((hrb4 r h7).trans ((hrb3 r h5).trans ((hrb2 r h5).trans ((hrb1 r h5).trans (hregA r hr hne)))))))
  have r_bpre := ((((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7)
  have stepB : ∃ sf : State, GuardedRunsLe regions sb7 sf (12 + 11 * L) (14 + 11 * L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 319) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemOnlyIn sb7 sf sb_t (sb_t + 8 * L) ∧
      (getU sf sb_t L : Int) = |getS s pb L| := by
    by_cases hneg : 0 ≤ getS s pb L
    · obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := sb7) (idx := 305) (target := 306)
        (by omega) hpcb7 dec_305 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx7_b7, if_pos hneg, getReg_x0]; simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, hpcb7]; exact congrArg sb7.setPC (pc_add4 305))
      obtain ⟨s2, r2, hpc2, hm2, hx10_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 306)
        (rd := .x10) (val := BitVec.ofNat 64 10) (by omega) hpc1 dec_306 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [getReg_x0, show (0#64 + signExtend12 10 : BitVec 64) = 10#64 by decide]) (by decide)
      obtain ⟨s3, r3, hpc3, hm3, hx10_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 307)
        (rd := .x10) (val := BitVec.ofNat 64 (10 * (8 * T))) (by omega) hpc2 dec_307 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [hx10_2, (hr2 .x18 (by decide)).trans ((hr1 .x18).trans h18_b7), ← BitVec.ofNat_mul]) (by decide)
      obtain ⟨s4, r4, hpc4, hm4, hx10_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 308)
        (rd := .x10) (val := BitVec.ofNat 64 sb_t) (by omega) hpc3 dec_308 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [(hr3 .x22 (by decide)).trans ((hr2 .x22 (by decide)).trans ((hr1 .x22).trans h22_b7)), hx10_3, bv64_add]) (by decide)
      have h21_4 : s4.getReg .x21 = BitVec.ofNat 64 sb := (hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21 (by decide)).trans ((hr1 .x21).trans h21_b7)))
      obtain ⟨s5, r5, hpc5, hm5, hx11_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4) (idx := 309)
        (addr := sb + 144) (by omega) hpc4 dec_309 (by rw [h21_4, show (144 : BitVec 12) = BitVec.ofNat 12 144 from rfl, bv64_add_sext12_nat (off := 144) (by decide)]) h144.1 h144.2.1 h144.2.2 (by decide)
      obtain ⟨s6, r6, hpc6, hm6, hx12_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5) (idx := 310)
        (addr := sb + 152) (by omega) hpc5 dec_310 (by rw [(hr5 .x21 (by decide)).trans h21_4, show (152 : BitVec 12) = BitVec.ofNat 12 152 from rfl, bv64_add_sext12_nat (off := 152) (by decide)]) h152.1 h152.2.1 h152.2.2 (by decide)
      obtain ⟨s7, r7, hpc7, hm7, hx1_7, hr7⟩ := step_jal_ex (regions := regions) (s := s6) (idx := 311) (target := lbl_bi_copy)
        (by omega) hpc6 dec_311 (pc_jal_bwd (off := 2096304) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
      have hm7_eq : s7.mem = sA.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hmb7_eq))))))
      obtain ⟨s8, r8, hpc8, hreg8, hmem8, hU8, _⟩ := run_bi_copy hsb hpb (Or.inr hdisj_sb_b) (by omega) (by omega) hpc7 hx1_7
        ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans hx10_4)))
        ((hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans (hx11_5.trans (by simp [rdW, MachineState.getMem, hm4, hm3, hm2, hm1, hmb7_eq]; exact (hmemA.rdW_eq (by omega) (by rcases hdisj_sa_hdr with h | h <;> omega)).trans hpb_s))))
        ((hr7 .x12 (by decide)).trans (hx12_6.trans (by simp [rdW, MachineState.getMem, hm5, hm4, hm3, hm2, hm1, hmb7_eq]; exact (hmemA.rdW_eq (by omega) (by rcases hdisj_sa_hdr with h | h <;> omega)).trans hL_s)))
      obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_j_ex (regions := regions) (s := s8) (idx := 312) (target := 319)
        (by omega) hpc8 dec_312 (pc_jal_fwd (off := 28) (by decide) (by decide))
      have hU_eq : getU s9 sb_t L = getU s pb L := by
        rw [show getU s9 sb_t L = getU s8 sb_t L from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hm9], hU8]
        exact getU_congr fun j hj => by
          simp [rdW, MachineState.getMem, hm7_eq]
          exact hmemA.rdW_eq (by omega) (by rcases hdisj_sa_b with h | h <;> omega)
      refine ⟨s9, ((GuardedRunsLe.of_exact ((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7)).thenDo r8).thenDo (GuardedRunsLe.of_exact r9)
          |>.mono (by dsimp; omega) (by dsimp; simp only [instructionCycles]; omega), hpc9,
        fun r hr hne => (hr9 r).trans ((hreg8 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (hne rfl).elim | decide)).trans
          (by have hcs : IsCalleeSaved r := hr
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · exact (hne rfl).elim
              all_goals exact (hr7 _ (by decide)).trans ((hr6 _ (by decide)).trans ((hr5 _ (by decide)).trans ((hr4 _ (by decide)).trans ((hr3 _ (by decide)).trans ((hr2 _ (by decide)).trans ((hr1 _).trans (hkeep_b7 _ hcs hne))))))))),
        (MemOnlyIn.of_mem_eq (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))) _ _).trans (hmem8.trans (MemOnlyIn.of_mem_eq hm9 _ _)),
        getU_abs_of_getS hLpos (by rw [if_pos hneg]; exact hU_eq)⟩
    · obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := sb7) (idx := 305) (target := 313)
        (by omega) hpcb7 dec_305 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx7_b7, if_neg hneg, getReg_x0, if_pos (by decide), hpcb7]
            rw [show (32 : BitVec 13) = BitVec.ofNat 13 32 from rfl]
            exact congrArg sb7.setPC (pc_branch_fwd (idx := 305) (target := 313) (off := 32) (by decide) (by decide)))
      obtain ⟨s2, r2, hpc2, hm2, hx10_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 313)
        (rd := .x10) (val := BitVec.ofNat 64 10) (by omega) hpc1 dec_313 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [getReg_x0, show (0#64 + signExtend12 10 : BitVec 64) = 10#64 by decide]) (by decide)
      obtain ⟨s3, r3, hpc3, hm3, hx10_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 314)
        (rd := .x10) (val := BitVec.ofNat 64 (10 * (8 * T))) (by omega) hpc2 dec_314 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [hx10_2, (hr2 .x18 (by decide)).trans ((hr1 .x18).trans h18_b7), ← BitVec.ofNat_mul]) (by decide)
      obtain ⟨s4, r4, hpc4, hm4, hx10_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 315)
        (rd := .x10) (val := BitVec.ofNat 64 sb_t) (by omega) hpc3 dec_315 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [(hr3 .x22 (by decide)).trans ((hr2 .x22 (by decide)).trans ((hr1 .x22).trans h22_b7)), hx10_3, bv64_add]) (by decide)
      have h21_4 : s4.getReg .x21 = BitVec.ofNat 64 sb := (hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21 (by decide)).trans ((hr1 .x21).trans h21_b7)))
      obtain ⟨s5, r5, hpc5, hm5, hx11_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4) (idx := 316)
        (addr := sb + 144) (by omega) hpc4 dec_316 (by rw [h21_4, show (144 : BitVec 12) = BitVec.ofNat 12 144 from rfl, bv64_add_sext12_nat (off := 144) (by decide)]) h144.1 h144.2.1 h144.2.2 (by decide)
      obtain ⟨s6, r6, hpc6, hm6, hx12_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5) (idx := 317)
        (addr := sb + 152) (by omega) hpc5 dec_317 (by rw [(hr5 .x21 (by decide)).trans h21_4, show (152 : BitVec 12) = BitVec.ofNat 12 152 from rfl, bv64_add_sext12_nat (off := 152) (by decide)]) h152.1 h152.2.1 h152.2.2 (by decide)
      obtain ⟨s7, r7, hpc7, hm7, hx1_7, hr7⟩ := step_jal_ex (regions := regions) (s := s6) (idx := 318) (target := lbl_bi_neg)
        (by omega) hpc6 dec_318 (pc_jal_bwd (off := 2096356) (by decide) (by decide) (by omega) (by simp [lbl_bi_neg])) (by decide)
      have hm7_eq : s7.mem = sA.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hmb7_eq))))))
      obtain ⟨s8, r8, hpc8, hreg8, hmem8, hU8⟩ := run_bi_neg hsb hpb (Or.inr hdisj_sb_b) (by omega) (by omega) hpc7 hx1_7
        ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans hx10_4)))
        ((hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans (hx11_5.trans (by simp [rdW, MachineState.getMem, hm4, hm3, hm2, hm1, hmb7_eq]; exact (hmemA.rdW_eq (by omega) (by rcases hdisj_sa_hdr with h | h <;> omega)).trans hpb_s))))
        ((hr7 .x12 (by decide)).trans (hx12_6.trans (by simp [rdW, MachineState.getMem, hm5, hm4, hm3, hm2, hm1, hmb7_eq]; exact (hmemA.rdW_eq (by omega) (by rcases hdisj_sa_hdr with h | h <;> omega)).trans hL_s)))
      have hU_eq : getU s8 sb_t L = (2 ^ (64 * L) - getU s pb L) % 2 ^ (64 * L) := by
        rw [hU8, getU_congr fun j hj => by
          simp [rdW, MachineState.getMem, hm7_eq]
          exact hmemA.rdW_eq (by omega) (by rcases hdisj_sa_b with h | h <;> omega)]
      refine ⟨s8, ((GuardedRunsLe.of_exact ((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7)).thenDo r8)
          |>.mono (by dsimp; omega) (by dsimp; simp only [instructionCycles]; omega), hpc8,
        fun r hr hne => (hreg8 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (hne rfl).elim | decide)).trans
          (by have hcs : IsCalleeSaved r := hr
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · exact (hne rfl).elim
              all_goals exact (hr7 _ (by decide)).trans ((hr6 _ (by decide)).trans ((hr5 _ (by decide)).trans ((hr4 _ (by decide)).trans ((hr3 _ (by decide)).trans ((hr2 _ (by decide)).trans ((hr1 _).trans (hkeep_b7 _ hcs hne)))))))),
        (MemOnlyIn.of_mem_eq (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))) _ _).trans hmem8,
        getU_abs_of_getS hLpos (by rw [if_neg hneg]; exact hU_eq)⟩
  obtain ⟨sf, rf, hpcf, hregf, hmemf, hAbsB⟩ := stepB
  have hAbsA' : (getU sf sa L : Int) = |getS s pa L| := by
    rw [hmemf.getU_eq (by omega) (by omega),
        show getU sb7 sa L = getU sA sa L from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hmb7_eq], hAbsA]
  refine ⟨sf, ((rA.thenDo (GuardedRunsLe.of_exact r_bpre)).thenDo rf).mono (by dsimp; omega) (by dsimp; simp only [instructionCycles]; omega),
    hpcf, hregf,
    (MemExcept.of_memOnlyIn hmemA fun a h1 h2 => Or.inl ⟨h1, h2⟩).trans
      ((MemExcept.of_mem_eq hmb7_eq _).trans (MemExcept.of_memOnlyIn hmemf fun a h1 h2 => Or.inr ⟨h1, h2⟩)),
    hAbsA', hAbsB⟩

/-- Epilogue of `bi_mul_s` (329..336): conditionally negate `dst[0..2L)`, restore `ra`, and return. -/
private theorem bi_mul_s_epilogue {regions : MemoryRegions} {e1 : State} {dst sb L ret : Nat}
    {sgn : BitVec 64} {aVal bVal : Int}
    (hdst : BufOk regions dst (2 * L) true) (hhdr : HdrOk regions sb)
    (hdst_hdr : dst + 16 * L ≤ sb ∨ sb + 256 ≤ dst)
    (hLpos : 0 < L) (hL : L < 2 ^ 59) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpce1 : e1.pc = BitVec.ofNat 64 (4096 + 4 * 329))
    (hsgn_e1 : e1.getReg .x28 = sgn)
    (h21_e1 : e1.getReg .x21 = BitVec.ofNat 64 sb)
    (hra_e1 : rdW e1 (sb + 24) = BitVec.ofNat 64 (4096 + 4 * ret))
    (hdst_e1 : rdW e1 (sb + 128) = BitVec.ofNat 64 dst)
    (hL_e1 : rdW e1 (sb + 152) = BitVec.ofNat 64 L)
    (hprod_U : (getU e1 dst (2 * L) : Int) = |aVal| * |bVal|)
    (hp_bound : |aVal * bVal| < 2 ^ (64 * (2 * L) - 1))
    (hsgn_spec : (sgn = 0#64 → aVal * bVal = |aVal| * |bVal|) ∧
                 (sgn ≠ 0#64 → aVal * bVal = -(|aVal| * |bVal|))) :
    ∃ sf : State, GuardedRunsLe regions e1 sf (12 + 22 * L) (12 + 22 * L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = e1.getReg r) ∧
      sf.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      MemOnlyIn e1 sf dst (dst + 16 * L) ∧
      getS sf dst (2 * L) = aVal * bVal := by
  have hdst_lt := hdst.lt_pow64; have hhdr_lt := hhdr.lt_pow64
  have hs24r := hhdr.toRead.word (show 3 < 32 by decide)
  have hs128r := hhdr.toRead.word (show 16 < 32 by decide)
  have hs152r := hhdr.toRead.word (show 19 < 32 by decide)
  by_cases hsgn0 : sgn = 0#64
  · obtain ⟨e2, re2, hpce2, hme2, hre2⟩ := step_br_ex (regions := regions) (s := e1) (idx := 329) (target := 335)
      (by omega) hpce1 dec_329 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hsgn_e1, hsgn0, getReg_x0, ite_eq_left (by decide), hpce1]
          rw [show (24 : BitVec 13) = BitVec.ofNat 13 24 from rfl]
          exact congrArg e1.setPC (pc_branch_fwd (idx := 329) (target := 335) (off := 24) (by decide) (by decide)))
    obtain ⟨e3, re3, hpce3, hme3, hx1_e3, hre3⟩ := step_ld_ex (regions := regions) (s := e2) (idx := 335)
      (addr := sb + 24) (by omega) hpce2 dec_335 (by rw [(hre2 .x21).trans h21_e1, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (off := 24) (by decide)]) hs24r.1 hs24r.2.1 hs24r.2.2 (by decide)
    have hra_e3 : e3.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) :=
      hx1_e3.trans ((by simp [rdW, MachineState.getMem, hme2] : rdW e2 (sb + 24) = rdW e1 (sb + 24)).trans hra_e1)
    obtain ⟨e4, re4, hpce4, hme4, hre4⟩ := step_ret_ex (regions := regions) (s := e3) (idx := 336) (target := ret)
      (by omega) hpce3 dec_336 hra_e3 hret
    have hU_e4 : (getU e4 dst (2 * L) : Int) = aVal * bVal := by
      rw [show getU e4 dst (2 * L) = getU e1 dst (2 * L) from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hme4, hme3, hme2], hprod_U, ← hsgn_spec.1 hsgn0]
    have hS_e4 : getS e4 dst (2 * L) = aVal * bVal := by
      unfold getS; dsimp only
      have hlt_u : getU e4 dst (2 * L) < 2 ^ (64 * (2 * L) - 1) := by
        have : (getU e4 dst (2 * L) : Int) < (2 ^ (64 * (2 * L) - 1) : Int) := by
          rw [hU_e4]; exact (abs_lt.mp hp_bound).2
        exact_mod_cast this
      rw [ite_eq_left hlt_u, hU_e4]
    refine ⟨e4, (GuardedRunsLe.of_exact ((re2.thenDo re3).thenDo re4)).mono (by omega) (by omega),
      hpce4, fun r _ hne => (hre4 r).trans ((hre3 r hne).trans (hre2 r)),
      (hre4 .x1).trans hra_e3, MemOnlyIn.of_mem_eq (hme4.trans (hme3.trans hme2)) _ _, hS_e4⟩
  · obtain ⟨e2, re2, hpce2, hme2, hre2⟩ := step_br_ex (regions := regions) (s := e1) (idx := 329) (target := 330)
      (by omega) hpce1 dec_329 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hsgn_e1, getReg_x0, ite_eq_right (by simp [hsgn0]), hpce1]; exact congrArg e1.setPC (pc_add4 329))
    obtain ⟨e3, re3, hpce3, hme3, hx10_e3, hre3⟩ := step_ld_ex (regions := regions) (s := e2) (idx := 330)
      (addr := sb + 128) (by omega) hpce2 dec_330 (by rw [(hre2 .x21).trans h21_e1, show (128 : BitVec 12) = BitVec.ofNat 12 128 from rfl, bv64_add_sext12_nat (off := 128) (by decide)]) hs128r.1 hs128r.2.1 hs128r.2.2 (by decide)
    obtain ⟨e4, re4, hpce4, hme4, hx11_e4, hre4⟩ := step_alu_ex (regions := regions) (s := e3) (idx := 331)
      (rd := .x11) (val := BitVec.ofNat 64 dst) (by omega) hpce3 dec_331 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx10_e3, sext12_zero, BitVec.add_zero]
          change (e3.setReg .x11 (rdW e2 (sb + 128))).setPC (e3.pc + 4#64) = _
          rw [show rdW e2 (sb + 128) = rdW e1 (sb + 128) by simp [rdW, MachineState.getMem, hme2], hdst_e1]; rfl) (by decide)
    obtain ⟨e5, re5, hpce5, hme5, hx12_e5, hre5⟩ := step_ld_ex (regions := regions) (s := e4) (idx := 332)
      (addr := sb + 152) (by omega) hpce4 dec_332 (by rw [(hre4 .x21 (by decide)).trans ((hre3 .x21 (by decide)).trans ((hre2 .x21).trans h21_e1)), show (152 : BitVec 12) = BitVec.ofNat 12 152 from rfl, bv64_add_sext12_nat (off := 152) (by decide)]) hs152r.1 hs152r.2.1 hs152r.2.2 (by decide)
    obtain ⟨e6, re6, hpce6, hme6, hx12_e6, hre6⟩ := step_alu_ex (regions := regions) (s := e5) (idx := 333)
      (rd := .x12) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpce5 dec_333 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx12_e5, show rdW e4 (sb + 152) = rdW e1 (sb + 152) by simp [rdW, MachineState.getMem, hme4, hme3, hme2], hL_e1, bv64_slli1 (by omega)]) (by decide)
    obtain ⟨e7, re7, hpce7, hme7, hx1_e7, hre7⟩ := step_jal_ex (regions := regions) (s := e6) (idx := 334) (target := lbl_bi_neg)
      (by omega) hpce6 dec_334 (pc_jal_bwd (off := 2096292) (by decide) (by decide) (by omega) (by simp [lbl_bi_neg])) (by decide)
    have hme7_eq : e7.mem = e1.mem := hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans hme2))))
    obtain ⟨e8, re8, hpce8, hrege8, hmeme8, hUe8⟩ := run_bi_neg hdst hdst.toRead (Or.inl rfl) (by omega) (by omega) hpce7 hx1_e7
      ((hre7 .x10 (by decide)).trans ((hre6 .x10 (by decide)).trans ((hre5 .x10 (by decide)).trans ((hre4 .x10 (by decide)).trans (hx10_e3.trans (by simp [rdW, MachineState.getMem, hme2]; exact hdst_e1))))))
      ((hre7 .x11 (by decide)).trans ((hre6 .x11 (by decide)).trans ((hre5 .x11 (by decide)).trans hx11_e4)))
      ((hre7 .x12 (by decide)).trans hx12_e6)
    have h21_e8 : e8.getReg .x21 = BitVec.ofNat 64 sb :=
      (hrege8 .x21 (by decide)).trans ((hre7 .x21 (by decide)).trans ((hre6 .x21 (by decide)).trans ((hre5 .x21 (by decide)).trans ((hre4 .x21 (by decide)).trans ((hre3 .x21 (by decide)).trans ((hre2 .x21).trans h21_e1))))))
    obtain ⟨e9, re9, hpce9, hme9, hx1_e9, hre9⟩ := step_ld_ex (regions := regions) (s := e8) (idx := 335)
      (addr := sb + 24) (by omega) hpce8 dec_335 (by rw [h21_e8, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (off := 24) (by decide)]) hs24r.1 hs24r.2.1 hs24r.2.2 (by decide)
    have hra_e9 : e9.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) :=
      hx1_e9.trans ((hmeme8.rdW_eq (by omega) (by rcases hdst_hdr with h | h <;> omega)).trans ((by simp [rdW, MachineState.getMem, hme7_eq] : rdW e7 (sb + 24) = rdW e1 (sb + 24)).trans hra_e1))
    obtain ⟨e10, re10, hpce10, hme10, hre10⟩ := step_ret_ex (regions := regions) (s := e9) (idx := 336) (target := ret)
      (by omega) hpce9 dec_336 hra_e9 hret
    have hopp_sign : aVal * bVal = -(|aVal| * |bVal|) := hsgn_spec.2 hsgn0
    have hU_e10_raw : getU e10 dst (2 * L) = (2 ^ (64 * (2 * L)) - getU e1 dst (2 * L)) % 2 ^ (64 * (2 * L)) := by
      rw [show getU e10 dst (2 * L) = getU e8 dst (2 * L) from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hme10, hme9],
          hUe8,
          show getU e7 dst (2 * L) = getU e1 dst (2 * L) from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hme7_eq]]
    have hS_e10 : getS e10 dst (2 * L) = aVal * bVal := by
      by_cases hz : getU e1 dst (2 * L) = 0
      · have hU0 : getU e10 dst (2 * L) = 0 := by rw [hU_e10_raw, hz, Nat.sub_zero, Nat.mod_self]
        have hp0 : |aVal| * |bVal| = 0 := by rw [← hprod_U, hz]; norm_num
        unfold getS; dsimp only; rw [hU0, ite_eq_left (by positivity), hopp_sign, hp0]; norm_num
      · have hpos_p : 0 < getU e1 dst (2 * L) := Nat.pos_of_ne_zero hz
        have hlt_p := getU_lt e1 dst (2 * L)
        have hU_e10 : (getU e10 dst (2 * L) : Int) = (2 ^ (64 * (2 * L)) : Int) - |aVal| * |bVal| := by
          rw [hU_e10_raw, Nat.mod_eq_of_lt (by omega)]
          push_cast [hlt_p.le]; rw [hprod_U]
        unfold getS; dsimp only
        have hge_u : ¬(getU e10 dst (2 * L) < 2 ^ (64 * (2 * L) - 1)) := by
          intro hlt_u
          have hlt_i : (getU e10 dst (2 * L) : Int) < (2 ^ (64 * (2 * L) - 1) : Int) := by exact_mod_cast hlt_u
          rw [hU_e10] at hlt_i
          have h2 : (2 ^ (64 * (2 * L)) : Int) = 2 * (2 ^ (64 * (2 * L) - 1) : Int) := by
            conv_lhs => rw [show 64 * (2 * L) = (64 * (2 * L) - 1) + 1 by omega, pow_succ]
            ring
          have hlo := (abs_lt.mp hp_bound).1
          rw [hopp_sign] at hlo; linarith
        rw [ite_eq_right hge_u, hU_e10, hopp_sign]
        have h2 : ((2 ^ (64 * (2 * L)) : Nat) : Int) = (2 ^ (64 * (2 * L)) : Int) := by push_cast; rfl
        rw [h2]; ring
    refine ⟨e10, (((GuardedRunsLe.of_exact (((((re2.thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7)).thenDo re8).thenDo (GuardedRunsLe.of_exact (re9.thenDo re10)))
        |>.mono (by omega) (by simp only [instructionCycles]; omega),
      hpce10,
      fun r hr hne => (hre10 r).trans ((hre9 r hne).trans ((hrege8 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (hne rfl).elim | decide)).trans
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
            · exact (hne rfl).elim
            all_goals exact (hre7 _ (by decide)).trans ((hre6 _ (by decide)).trans ((hre5 _ (by decide)).trans ((hre4 _ (by decide)).trans ((hre3 _ (by decide)).trans (hre2 _)))))))),
      (hre10 .x1).trans hra_e9,
      (MemOnlyIn.of_mem_eq (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans hme2))))) _ _).trans ((hmeme8.mono le_rfl (by omega)).trans (MemOnlyIn.of_mem_eq (hme10.trans hme9) _ _)),
      hS_e10⟩

/-- Middle segment of `bi_mul_s` (319..327): load args and invoke `bi_mul_u`. -/
private theorem bi_mul_s_mid {regions : MemoryRegions} {s16 : State} {dst sb tb L T ret : Nat} {sgn : BitVec 64}
    (hdst : BufOk regions dst (2 * L) true)
    (hLT : L ≤ T)
    (hsa : BufOk regions (tb + 9 * (8 * T)) L true)
    (hsb : BufOk regions (tb + 10 * (8 * T)) L true)
    (hhdr : HdrOk regions sb)
    (hL : L < 2 ^ 59) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hsa_dst : dst + 16 * L ≤ tb + 9 * (8 * T) ∨ tb + 11 * (8 * T) ≤ dst)
    (hsa_hdr : tb + 9 * (8 * T) + 8 * L ≤ sb ∨ sb + 256 ≤ tb + 9 * (8 * T))
    (hsb_hdr : tb + 10 * (8 * T) + 8 * L ≤ sb ∨ sb + 256 ≤ tb + 10 * (8 * T))
    (hdst_hdr : dst + 16 * L ≤ sb ∨ sb + 256 ≤ dst)
    (hpc16 : s16.pc = BitVec.ofNat 64 (4096 + 4 * 319))
    (h21_16 : s16.getReg .x21 = BitVec.ofNat 64 sb)
    (h22_16 : s16.getReg .x22 = BitVec.ofNat 64 tb)
    (h18_16 : s16.getReg .x18 = BitVec.ofNat 64 (8 * T))
    (hdst_16 : rdW s16 (sb + 128) = BitVec.ofNat 64 dst)
    (hL_16 : rdW s16 (sb + 152) = BitVec.ofNat 64 L)
    (hra_16 : rdW s16 (sb + 24) = BitVec.ofNat 64 (4096 + 4 * ret))
    (hsgn_16 : rdW s16 (sb + 208) = sgn) :
    ∃ mu : State, GuardedRunsLe regions s16 mu (30 + 12 * L + L * (13 + 17 * L)) (30 + 12 * L + L * (13 + 17 * L)) ∧
      mu.pc = BitVec.ofNat 64 (4096 + 4 * 328) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → mu.getReg r = s16.getReg r) ∧
      MemExcept s16 mu (fun a => InRange a dst (dst + 16 * L) ∨ MulHdr sb a) ∧
      getU mu dst (2 * L) = getU s16 (tb + 9 * (8 * T)) L * getU s16 (tb + 10 * (8 * T)) L ∧
      rdW mu (sb + 128) = BitVec.ofNat 64 dst ∧
      rdW mu (sb + 152) = BitVec.ofNat 64 L ∧
      rdW mu (sb + 24) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      rdW mu (sb + 208) = sgn := by
  let sa := tb + 9 * (8 * T)
  let sb_t := tb + 10 * (8 * T)
  have hdst_lt := hdst.lt_pow64; have hsa_lt := hsa.lt_pow64
  have hsb_lt := hsb.lt_pow64; have hhdr_lt := hhdr.lt_pow64
  have hs128r := hhdr.toRead.word (show 16 < 32 by decide)
  have hs152r := hhdr.toRead.word (show 19 < 32 by decide)
  obtain ⟨m1, rm1, hpcm1, hmm1, hx10_m1, hrm1⟩ := step_ld_ex (regions := regions) (s := s16) (idx := 319)
    (addr := sb + 128) (by omega) hpc16 dec_319 (by rw [h21_16, show (128 : BitVec 12) = BitVec.ofNat 12 128 from rfl, bv64_add_sext12_nat (off := 128) (by decide)]) hs128r.1 hs128r.2.1 hs128r.2.2 (by decide)
  obtain ⟨m2, rm2, hpcm2, hmm2, hx11_m2, hrm2⟩ := step_alu_ex (regions := regions) (s := m1) (idx := 320)
    (rd := .x11) (val := BitVec.ofNat 64 9) (by omega) hpcm1 dec_320 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, show (0#64 + signExtend12 9 : BitVec 64) = 9#64 by decide]) (by decide)
  obtain ⟨m3, rm3, hpcm3, hmm3, hx11_m3, hrm3⟩ := step_alu_ex (regions := regions) (s := m2) (idx := 321)
    (rd := .x11) (val := BitVec.ofNat 64 (9 * (8 * T))) (by omega) hpcm2 dec_321 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx11_m2, (hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans h18_16), ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨m4, rm4, hpcm4, hmm4, hx11_m4, hrm4⟩ := step_alu_ex (regions := regions) (s := m3) (idx := 322)
    (rd := .x11) (val := BitVec.ofNat 64 sa) (by omega) hpcm3 dec_322 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans h22_16)), hx11_m3, bv64_add]) (by decide)
  obtain ⟨m5, rm5, hpcm5, hmm5, hx12_m5, hrm5⟩ := step_alu_ex (regions := regions) (s := m4) (idx := 323)
    (rd := .x12) (val := BitVec.ofNat 64 10) (by omega) hpcm4 dec_323 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, show (0#64 + signExtend12 10 : BitVec 64) = 10#64 by decide]) (by decide)
  obtain ⟨m6, rm6, hpcm6, hmm6, hx12_m6, hrm6⟩ := step_alu_ex (regions := regions) (s := m5) (idx := 324)
    (rd := .x12) (val := BitVec.ofNat 64 (10 * (8 * T))) (by omega) hpcm5 dec_324 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx12_m5, (hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans h18_16)))), ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨m7, rm7, hpcm7, hmm7, hx12_m7, hrm7⟩ := step_alu_ex (regions := regions) (s := m6) (idx := 325)
    (rd := .x12) (val := BitVec.ofNat 64 sb_t) (by omega) hpcm6 dec_325 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hrm6 .x22 (by decide)).trans ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans h22_16))))), hx12_m6, bv64_add]) (by decide)
  have h21_m7 : m7.getReg .x21 = BitVec.ofNat 64 sb := (hrm7 .x21 (by decide)).trans ((hrm6 .x21 (by decide)).trans ((hrm5 .x21 (by decide)).trans ((hrm4 .x21 (by decide)).trans ((hrm3 .x21 (by decide)).trans ((hrm2 .x21 (by decide)).trans ((hrm1 .x21 (by decide)).trans h21_16))))))
  obtain ⟨m8, rm8, hpcm8, hmm8, hx13_m8, hrm8⟩ := step_ld_ex (regions := regions) (s := m7) (idx := 326)
    (addr := sb + 152) (by omega) hpcm7 dec_326 (by rw [h21_m7, show (152 : BitVec 12) = BitVec.ofNat 12 152 from rfl, bv64_add_sext12_nat (off := 152) (by decide)]) hs152r.1 hs152r.2.1 hs152r.2.2 (by decide)
  obtain ⟨m9, rm9, hpcm9, hmm9, hx1_m9, hrm9⟩ := step_jal_ex (regions := regions) (s := m8) (idx := 327) (target := lbl_bi_mul_u)
    (by omega) hpcm8 dec_327 (pc_jal_bwd (off := 2096740) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_u])) (by decide)
  have hmm9_eq : m9.mem = s16.mem := hmm9.trans (hmm8.trans (hmm7.trans (hmm6.trans (hmm5.trans (hmm4.trans (hmm3.trans (hmm2.trans hmm1)))))))
  have hdst_m9 : m9.getReg .x10 = BitVec.ofNat 64 dst :=
    (hrm9 .x10 (by decide)).trans ((hrm8 .x10 (by decide)).trans ((hrm7 .x10 (by decide)).trans ((hrm6 .x10 (by decide)).trans ((hrm5 .x10 (by decide)).trans ((hrm4 .x10 (by decide)).trans ((hrm3 .x10 (by decide)).trans ((hrm2 .x10 (by decide)).trans (hx10_m1.trans hdst_16))))))))
  have hL_m9 : m9.getReg .x13 = BitVec.ofNat 64 L :=
    (hrm9 .x13 (by decide)).trans (hx13_m8.trans ((by simp [rdW, MachineState.getMem, hmm7, hmm6, hmm5, hmm4, hmm3, hmm2, hmm1] : rdW m7 (sb + 152) = rdW s16 (sb + 152)).trans hL_16))
  obtain ⟨mu, rmu, hpcmu, hregmu, hmemmu, hUmu, hdst_s_mu, hL_s_mu⟩ := run_bi_mul_u hdst hsa.toRead hsb.toRead hhdr
    (by rcases hsa_dst with h | h <;> omega) (by rcases hsa_dst with h | h <;> omega)
    hdst_hdr hsa_hdr hsb_hdr hL (by omega) hpcm9
    hx1_m9 hdst_m9
    ((hrm9 .x11 (by decide)).trans ((hrm8 .x11 (by decide)).trans ((hrm7 .x11 (by decide)).trans ((hrm6 .x11 (by decide)).trans ((hrm5 .x11 (by decide)).trans hx11_m4)))))
    ((hrm9 .x12 (by decide)).trans ((hrm8 .x12 (by decide)).trans hx12_m7))
    hL_m9 ((hrm9 .x21 (by decide)).trans ((hrm8 .x21 (by decide)).trans h21_m7))
  have r_mpre := (((((((rm1.thenDo rm2).thenDo rm3).thenDo rm4).thenDo rm5).thenDo rm6).thenDo rm7).thenDo rm8).thenDo rm9
  refine ⟨mu, ((GuardedRunsLe.of_exact r_mpre).thenDo rmu).mono (by have := Nat.mul_le_mul_left L (show 13 + 15 * L ≤ 13 + 17 * L by omega); omega) (by simp only [instructionCycles]; omega),
    hpcmu,
    fun r hr h1 => by
      have hn : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregmu r hr).trans ((hrm9 r h1).trans ((hrm8 r hn.2.2.2).trans ((hrm7 r hn.2.2.1).trans ((hrm6 r hn.2.2.1).trans
        ((hrm5 r hn.2.2.1).trans ((hrm4 r hn.2.1).trans ((hrm3 r hn.2.1).trans ((hrm2 r hn.2.1).trans (hrm1 r hn.1))))))))),
    (MemExcept.of_mem_eq hmm9_eq _).trans hmemmu,
    by rw [hUmu, show getU m9 sa L = getU s16 sa L from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hmm9_eq],
           show getU m9 sb_t L = getU s16 sb_t L from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hmm9_eq]],
    hdst_s_mu, hL_s_mu,
    (hmemmu (sb + 24) (by omega) (by rcases hdst_hdr with h | h <;> simp [MulHdr, InRange] <;> omega)).trans
      ((by simp [rdW, MachineState.getMem, hmm9_eq] : rdW m9 (sb + 24) = rdW s16 (sb + 24)).trans hra_16),
    (hmemmu (sb + 208) (by omega) (by rcases hdst_hdr with h | h <;> simp [MulHdr, InRange] <;> omega)).trans
      ((by simp [rdW, MachineState.getMem, hmm9_eq] : rdW m9 (sb + 208) = rdW s16 (sb + 208)).trans hsgn_16)⟩

/-- Full verified `bi_mul_s` (269..336): signed `L × L → 2L` multiplication.
Exact for ALL signed `L`-limb inputs (even `-2^(64*L - 1)`!). -/
theorem run_bi_mul_s_gen {regions : MemoryRegions} {s : State} {dst pa pb L T sb tb ret : Nat}
    (hdst : BufOk regions dst (2 * L) true) (hpa : BufOk regions pa L false) (hpb : BufOk regions pb L false)
    (hLT : L ≤ T) (hgap : 8 * T < 8 * L + 256)
    (hsa : BufOk regions (tb + 9 * (8 * T)) L true)
    (hsb : BufOk regions (tb + 10 * (8 * T)) L true)
    (hhdr : HdrOk regions sb)
    (hLpos : 0 < L) (hL : L < 2 ^ 59) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hsa_dst : dst + 16 * L ≤ tb + 9 * (8 * T) ∨ tb + 11 * (8 * T) ≤ dst)
    (hsa_a : tb + 9 * (8 * T) + 8 * L ≤ pa ∨ pa + 8 * L ≤ tb + 9 * (8 * T))
    (hsb_b : tb + 10 * (8 * T) + 8 * L ≤ pb ∨ pb + 8 * L ≤ tb + 10 * (8 * T))
    (hsa_b : tb + 9 * (8 * T) + 8 * L ≤ pb ∨ pb + 8 * L ≤ tb + 9 * (8 * T))
    (hsa_hdr : tb + 9 * (8 * T) + 8 * L ≤ sb ∨ sb + 256 ≤ tb + 9 * (8 * T))
    (hsb_hdr : tb + 10 * (8 * T) + 8 * L ≤ sb ∨ sb + 256 ≤ tb + 10 * (8 * T))
    (hdst_hdr : dst + 16 * L ≤ sb ∨ sb + 256 ≤ dst)
    (hpa_hdr : pa + 8 * L ≤ sb ∨ sb + 256 ≤ pa)
    (hpb_hdr : pb + 8 * L ≤ sb ∨ sb + 256 ≤ pb)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bi_mul_s))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pa)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 pb)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 L)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * T))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb) :
    ∃ s' : State, GuardedRunsLe regions s s' (101 + 56 * L + L * (13 + 17 * L)) (101 + 56 * L + L * (13 + 17 * L)) ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      MemExcept s s' (fun a => InRange a dst (dst + 16 * L) ∨ MulsHdr sb a ∨
        InRange a (tb + 9 * (8 * T)) (tb + 11 * (8 * T))) ∧
      getS s' dst (2 * L) = getS s pa L * getS s pb L := by
  let sa := tb + 9 * (8 * T)
  let sb_t := tb + 10 * (8 * T)
  have hdst_lt := hdst.lt_pow64; have hpa_lt := hpa.lt_pow64; have hpb_lt := hpb.lt_pow64
  have hsa_lt := hsa.lt_pow64; have hsb_lt := hsb.lt_pow64; have hhdr_lt := hhdr.lt_pow64
  have hs24 := hhdr.word (show 3 < 32 by decide)
  have hs24r := hhdr.toRead.word (show 3 < 32 by decide)
  have hs128 := hhdr.word (show 16 < 32 by decide)
  have hs128r := hhdr.toRead.word (show 16 < 32 by decide)
  have hs136 := hhdr.word (show 17 < 32 by decide)
  have hs144 := hhdr.word (show 18 < 32 by decide)
  have hs152 := hhdr.word (show 19 < 32 by decide)
  have hs152r := hhdr.toRead.word (show 19 < 32 by decide)
  have hs208 := hhdr.word (show 26 < 32 by decide)
  have hs208r := hhdr.toRead.word (show 26 < 32 by decide)
  -- Save ra, dst, pa, pb, L (269..273)
  obtain ⟨s1, r1, hpc1, hwr1, hfr1, hr1⟩ := step_sd_ex (regions := regions) (s := s) (idx := 269) (addr := sb + 24)
    (by omega) hpc dec_269 (by rw [hx21, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (off := 24) (by decide)]) hs24.1 hs24.2.1 hs24.2.2
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1) (idx := 270) (addr := sb + 128)
    (by omega) hpc1 dec_270 (by rw [(hr1 .x21).trans hx21, show (128 : BitVec 12) = BitVec.ofNat 12 128 from rfl, bv64_add_sext12_nat (off := 128) (by decide)]) hs128.1 hs128.2.1 hs128.2.2
  obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (regions := regions) (s := s2) (idx := 271) (addr := sb + 136)
    (by omega) hpc2 dec_271 (by rw [(hr2 .x21).trans ((hr1 .x21).trans hx21), show (136 : BitVec 12) = BitVec.ofNat 12 136 from rfl, bv64_add_sext12_nat (off := 136) (by decide)]) hs136.1 hs136.2.1 hs136.2.2
  obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (regions := regions) (s := s3) (idx := 272) (addr := sb + 144)
    (by omega) hpc3 dec_272 (by rw [(hr3 .x21).trans ((hr2 .x21).trans ((hr1 .x21).trans hx21)), show (144 : BitVec 12) = BitVec.ofNat 12 144 from rfl, bv64_add_sext12_nat (off := 144) (by decide)]) hs144.1 hs144.2.1 hs144.2.2
  obtain ⟨s5, r5, hpc5, hwr5, hfr5, hr5⟩ := step_sd_ex (regions := regions) (s := s4) (idx := 273) (addr := sb + 152)
    (by omega) hpc4 dec_273 (by rw [(hr4 .x21).trans ((hr3 .x21).trans ((hr2 .x21).trans ((hr1 .x21).trans hx21))), show (152 : BitVec 12) = BitVec.ofNat 12 152 from rfl, bv64_add_sext12_nat (off := 152) (by decide)]) hs152.1 hs152.2.1 hs152.2.2
  have hk5 : ∀ r, s5.getReg r = s.getReg r := fun r => (hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r))))
  -- Extract top sign bits of pa and pb and xor -> sb + 208 (274..283)
  obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 274)
    (rd := .x5) (val := BitVec.ofNat 64 (L - 1)) (by omega) hpc5 dec_274 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hk5 .x13).trans hx13, bv64_sub_one hLpos (by omega)]) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx5_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 275)
    (rd := .x5) (val := BitVec.ofNat 64 (8 * (L - 1))) (by omega) hpc6 dec_275 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx5_6, slli3_eq_mul8 (by omega)]) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx6_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := 276)
    (rd := .x6) (val := BitVec.ofNat 64 (pa + 8 * (L - 1))) (by omega) hpc7 dec_276 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans ((hk5 .x11).trans hx11)), hx5_7, bv64_add]) (by decide)
  have hpat := hpa.word (show L - 1 < L by omega)
  obtain ⟨s9, r9, hpc9, hm9, hx6_9, hr9⟩ := step_ld_ex (regions := regions) (s := s8) (idx := 277)
    (addr := pa + 8 * (L - 1)) (by omega) hpc8 dec_277 (by rw [hx6_8, sext12_zero, BitVec.add_zero]) hpat.1 hpat.2.1 hpat.2.2 (by decide)
  have hmem_s5 : MemExcept s s5 (MulsHdr sb) := fun a ha hnot => by
    simp only [MulsHdr, InRange] at hnot; push Not at hnot
    rw [hfr5 a ha (by omega), hfr4 a ha (by omega), hfr3 a ha (by omega), hfr2 a ha (by omega), hfr1 a ha (by omega)]
  let negA : Bool := decide (¬(0 ≤ getS s pa L))
  let negB : Bool := decide (¬(0 ≤ getS s pb L))
  obtain ⟨s10, r10, hpc10, hm10, hx6_10, hr10⟩ := step_alu_ex (regions := regions) (s := s9) (idx := 278)
    (rd := .x6) (val := if 0 ≤ getS s pa L then 0#64 else 1#64) (by omega) hpc9 dec_278 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx6_9, show rdW s8 (pa + 8 * (L - 1)) = rdW s (pa + 8 * (L - 1)) by
          rw [show rdW s8 (pa + 8 * (L - 1)) = rdW s5 (pa + 8 * (L - 1)) by simp [rdW, MachineState.getMem, hm8, hm7, hm6]]
          exact hmem_s5 (pa + 8 * (L - 1)) (by omega) (by rcases hpa_hdr with h | h <;> simp [MulsHdr, InRange] <;> omega),
          bv64_srli63_msb]
        by_cases hneg : 0 ≤ getS s pa L
        · rw [if_pos ((getS_msb_is_neg hLpos).mpr hneg), if_pos hneg]
        · rw [if_neg (fun h => hneg ((getS_msb_is_neg hLpos).mp h)), if_neg hneg]) (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx7_11, hr11⟩ := step_alu_ex (regions := regions) (s := s10) (idx := 279)
    (rd := .x7) (val := BitVec.ofNat 64 (pb + 8 * (L - 1))) (by omega) hpc10 dec_279 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]
        have h12 : s10.getReg .x12 = BitVec.ofNat 64 pb := (hr10 .x12 (by decide)).trans ((hr9 .x12 (by decide)).trans ((hr8 .x12 (by decide)).trans ((hr7 .x12 (by decide)).trans ((hr6 .x12 (by decide)).trans ((hk5 .x12).trans hx12)))))
        have h5 : s10.getReg .x5 = BitVec.ofNat 64 (8 * (L - 1)) := (hr10 .x5 (by decide)).trans ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans hx5_7))
        rw [h12, h5, bv64_add]) (by decide)
  have hpbt := hpb.word (show L - 1 < L by omega)
  obtain ⟨s12, r12, hpc12, hm12, hx7_12, hr12⟩ := step_ld_ex (regions := regions) (s := s11) (idx := 280)
    (addr := pb + 8 * (L - 1)) (by omega) hpc11 dec_280 (by rw [hx7_11, sext12_zero, BitVec.add_zero]) hpbt.1 hpbt.2.1 hpbt.2.2 (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx7_13, hr13⟩ := step_alu_ex (regions := regions) (s := s12) (idx := 281)
    (rd := .x7) (val := if 0 ≤ getS s pb L then 0#64 else 1#64) (by omega) hpc12 dec_281 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx7_12, show rdW s11 (pb + 8 * (L - 1)) = rdW s (pb + 8 * (L - 1)) by
          rw [show rdW s11 (pb + 8 * (L - 1)) = rdW s5 (pb + 8 * (L - 1)) by simp [rdW, MachineState.getMem, hm11, hm10, hm9, hm8, hm7, hm6]]
          exact hmem_s5 (pb + 8 * (L - 1)) (by omega) (by rcases hpb_hdr with h | h <;> simp [MulsHdr, InRange] <;> omega),
          bv64_srli63_msb]
        by_cases hneg : 0 ≤ getS s pb L
        · rw [if_pos ((getS_msb_is_neg hLpos).mpr hneg), if_pos hneg]
        · rw [if_neg (fun h => hneg ((getS_msb_is_neg hLpos).mp h)), if_neg hneg]) (by decide)
  have hx6_13 : s13.getReg .x6 = (if 0 ≤ getS s pa L then 0#64 else 1#64) :=
    (hr13 .x6 (by decide)).trans ((hr12 .x6 (by decide)).trans ((hr11 .x6 (by decide)).trans hx6_10))
  let sgn : BitVec 64 := (if 0 ≤ getS s pa L then 0#64 else 1#64) ^^^ (if 0 ≤ getS s pb L then 0#64 else 1#64)
  obtain ⟨s14, r14, hpc14, hm14, hx28_14, hr14⟩ := step_alu_ex (regions := regions) (s := s13) (idx := 282)
    (rd := .x28) (val := sgn) (by omega) hpc13 dec_282 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx6_13, hx7_13]) (by decide)
  have hk14 : ∀ r, IsCalleeSaved r → s14.getReg r = s.getReg r := fun r hr => by
    have h567 : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr14 r h567.2.2.2).trans ((hr13 r h567.2.2.1).trans ((hr12 r h567.2.2.1).trans ((hr11 r h567.2.2.1).trans
      ((hr10 r h567.2.1).trans ((hr9 r h567.2.1).trans ((hr8 r h567.2.1).trans ((hr7 r h567.1).trans ((hr6 r h567.1).trans (hk5 r)))))))))
  obtain ⟨s15, r15, hpc15, hwr15, hfr15, hr15⟩ := step_sd_ex (regions := regions) (s := s14) (idx := 283) (addr := sb + 208)
    (by omega) hpc14 dec_283 (by rw [(hk14 .x21 (by simp [IsCalleeSaved])).trans hx21, show (208 : BitVec 12) = BitVec.ofNat 12 208 from rfl, bv64_add_sext12_nat (off := 208) (by decide)]) hs208.1 hs208.2.1 hs208.2.2
  have hmem_s15 : MemExcept s s15 (MulsHdr sb) := fun a ha hnot => by
    have h208 : a ≠ sb + 208 := fun h => hnot (Or.inr (Or.inr (Or.inr h)))
    rw [hfr15 a ha (by omega)]
    rw [show rdW s14 a = rdW s5 a by simp [rdW, MachineState.getMem, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6]]
    exact hmem_s5 a ha hnot
  have hpa_s15 : rdW s15 (sb + 136) = BitVec.ofNat 64 pa := by
    rw [hfr15 _ (by omega) (by omega), show rdW s14 (sb + 136) = rdW s5 (sb + 136) by simp [rdW, MachineState.getMem, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6]]
    rw [hfr5 _ (by omega) (by omega), hfr4 _ (by omega) (by omega), hwr3, (hr2 .x11).trans ((hr1 .x11).trans hx11)]
  have hpb_s15 : rdW s15 (sb + 144) = BitVec.ofNat 64 pb := by
    rw [hfr15 _ (by omega) (by omega), show rdW s14 (sb + 144) = rdW s5 (sb + 144) by simp [rdW, MachineState.getMem, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6]]
    rw [hfr5 _ (by omega) (by omega), hwr4, (hr3 .x12).trans ((hr2 .x12).trans ((hr1 .x12).trans hx12))]
  have hdst_s15 : rdW s15 (sb + 128) = BitVec.ofNat 64 dst := by
    rw [hfr15 _ (by omega) (by omega), show rdW s14 (sb + 128) = rdW s5 (sb + 128) by simp [rdW, MachineState.getMem, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6]]
    rw [hfr5 _ (by omega) (by omega), hfr4 _ (by omega) (by omega), hfr3 _ (by omega) (by omega), hwr2, (hr1 .x10).trans hx10]
  have hL_s15 : rdW s15 (sb + 152) = BitVec.ofNat 64 L := by
    rw [hfr15 _ (by omega) (by omega), show rdW s14 (sb + 152) = rdW s5 (sb + 152) by simp [rdW, MachineState.getMem, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6]]
    rw [hwr5, (hr4 .x13).trans ((hr3 .x13).trans ((hr2 .x13).trans ((hr1 .x13).trans hx13)))]
  have hra_s15 : rdW s15 (sb + 24) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hfr15 _ (by omega) (by omega), show rdW s14 (sb + 24) = rdW s5 (sb + 24) by simp [rdW, MachineState.getMem, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6]]
    rw [hfr5 _ (by omega) (by omega), hfr4 _ (by omega) (by omega), hfr3 _ (by omega) (by omega), hfr2 _ (by omega) (by omega), hwr1, hra]
  -- Call ms_sign_helper (284..319)
  obtain ⟨s16, r16, hpc16, hreg16, hmem16, hAbsA, hAbsB⟩ := ms_sign_helper
    (regions := regions) (s := s15) hpa hpb hLpos hL hret hLT hsa hsb hhdr hsa_a hsb_b hsa_b hsa_hdr hsb_hdr (by omega)
    hpc15 ((hr15 .x21).trans ((hk14 .x21 (by simp [IsCalleeSaved])).trans hx21))
    ((hr15 .x22).trans ((hk14 .x22 (by simp [IsCalleeSaved])).trans hx22))
    ((hr15 .x18).trans ((hk14 .x18 (by simp [IsCalleeSaved])).trans hx18))
    ((hr15 .x6).trans ((hr14 .x6 (by decide)).trans (by rw [hx6_13, getS_congr fun j hj =>
      hmem_s15 (pa + 8 * j) (by omega) (by rcases hpa_hdr with h | h <;> simp [MulsHdr, InRange] <;> omega)])))
    hpa_s15 hpb_s15 hL_s15 (fun _ _ => rfl)
  -- Load dst, T_SA, T_SB, L and call bi_mul_u (319..327)
  have h21_16 : s16.getReg .x21 = BitVec.ofNat 64 sb := (hreg16 .x21 (by simp [IsCalleeSaved]) (by decide)).trans ((hr15 .x21).trans ((hk14 .x21 (by simp [IsCalleeSaved])).trans hx21))
  have h22_16 : s16.getReg .x22 = BitVec.ofNat 64 tb := (hreg16 .x22 (by simp [IsCalleeSaved]) (by decide)).trans ((hr15 .x22).trans ((hk14 .x22 (by simp [IsCalleeSaved])).trans hx22))
  have h18_16 : s16.getReg .x18 = BitVec.ofNat 64 (8 * T) := (hreg16 .x18 (by simp [IsCalleeSaved]) (by decide)).trans ((hr15 .x18).trans ((hk14 .x18 (by simp [IsCalleeSaved])).trans hx18))
  have hhdr_16 : ∀ off, off < 256 → rdW s16 (sb + off) = rdW s15 (sb + off) := fun off hoff =>
    hmem16 (sb + off) (by omega) (by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rcases hsa_hdr with h | h <;> omega
      · rcases hsb_hdr with h | h <;> omega)
  obtain ⟨mu, rmu, hpcmu, hregmu, hmemmu, hUmu, hdst_s_mu, hL_s_mu, hra_mu, hsgn_mu⟩ :=
    bi_mul_s_mid (T := T) (sgn := sgn) hdst hLT hsa hsb hhdr hL hret hsa_dst hsa_hdr hsb_hdr hdst_hdr hpc16 h21_16 h22_16 h18_16
      ((hhdr_16 128 (by decide)).trans hdst_s15) ((hhdr_16 152 (by decide)).trans hL_s15)
      ((hhdr_16 24 (by decide)).trans hra_s15) ((hhdr_16 208 (by decide)).trans (hwr15.trans hx28_14))
  have hprod_U : (getU mu dst (2 * L) : Int) = |getS s pa L| * |getS s pb L| := by
    rw [hUmu]
    have hA0 : (getU s16 sa L : Int) = |getS s pa L| := by
      rw [hAbsA, getS_congr fun j hj => hmem_s15 (pa + 8 * j) (by omega) (by rcases hpa_hdr with h | h <;> simp [MulsHdr, InRange] <;> omega)]
    have hB0 : (getU s16 sb_t L : Int) = |getS s pb L| := by
      rw [hAbsB, getS_congr fun j hj => hmem_s15 (pb + 8 * j) (by omega) (by rcases hpb_hdr with h | h <;> simp [MulsHdr, InRange] <;> omega)]
    rw [Nat.cast_mul, hA0, hB0]
  -- Check sign at sb + 208; negate dst if sgn != 0; restore ra & ret (328..336)
  have h21_mu : mu.getReg .x21 = BitVec.ofNat 64 sb := (hregmu .x21 (by simp [IsCalleeSaved]) (by decide)).trans h21_16
  obtain ⟨e1, re1, hpce1, hme1, hx28_e1, hre1⟩ := step_ld_ex (regions := regions) (s := mu) (idx := 328)
    (addr := sb + 208) (by omega) hpcmu dec_328 (by rw [h21_mu, show (208 : BitVec 12) = BitVec.ofNat 12 208 from rfl, bv64_add_sext12_nat (off := 208) (by decide)]) hs208r.1 hs208r.2.1 hs208r.2.2 (by decide)
  have hsgn_e1 : e1.getReg .x28 = sgn := hx28_e1.trans hsgn_mu
  have hp_bound : |getS s pa L * getS s pb L| < 2 ^ (64 * (2 * L) - 1) := by
    have ha_abs := getS_abs_le (s := s) (ptr := pa) hLpos
    have hb_abs := getS_abs_le (s := s) (ptr := pb) hLpos
    rw [abs_mul]
    calc |getS s pa L| * |getS s pb L|
        ≤ (2 ^ (64 * L - 1) : Int) * 2 ^ (64 * L - 1) := mul_le_mul ha_abs hb_abs (abs_nonneg _) (by positivity)
      _ = 2 ^ ((64 * L - 1) + (64 * L - 1)) := by rw [← pow_add]
      _ < 2 ^ (64 * (2 * L) - 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hS_pre : ∃ sf : State, GuardedRunsLe regions e1 sf (12 + 22 * L) (12 + 22 * L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = mu.getReg r) ∧
      sf.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      MemOnlyIn e1 sf dst (dst + 16 * L) ∧
      getS sf dst (2 * L) = getS s pa L * getS s pb L := by
    have hdst_e1 : rdW e1 (sb + 128) = BitVec.ofNat 64 dst := by simp [rdW, MachineState.getMem, hme1]; exact hdst_s_mu
    have hL_e1 : rdW e1 (sb + 152) = BitVec.ofNat 64 L := by simp [rdW, MachineState.getMem, hme1]; exact hL_s_mu
    have hprod_e1 : (getU e1 dst (2 * L) : Int) = |getS s pa L| * |getS s pb L| := by
      rw [show getU e1 dst (2 * L) = getU mu dst (2 * L) from getU_congr fun j _ => by simp [rdW, MachineState.getMem, hme1], hprod_U]
    have hsgn_spec : (sgn = 0#64 → getS s pa L * getS s pb L = |getS s pa L| * |getS s pb L|) ∧
        (sgn ≠ 0#64 → getS s pa L * getS s pb L = -(|getS s pa L| * |getS s pb L|)) := by
      constructor
      · intro h0; dsimp [sgn] at h0
        by_cases ha : 0 ≤ getS s pa L <;> by_cases hb : 0 ≤ getS s pb L <;> simp [ha, hb] at h0 ⊢
        · rw [abs_of_nonneg ha, abs_of_nonneg hb]
        · rw [abs_of_neg (by omega), abs_of_neg (by omega)]; ring
      · intro hne; dsimp [sgn] at hne
        by_cases ha : 0 ≤ getS s pa L <;> by_cases hb : 0 ≤ getS s pb L <;> simp [ha, hb] at hne ⊢
        · rw [abs_of_nonneg ha, abs_of_neg (by omega)]; ring
        · rw [abs_of_neg (by omega), abs_of_nonneg hb]; ring
    obtain ⟨sf, rf, hpcf, hregf, hraf, hmemf, hSf⟩ :=
      bi_mul_s_epilogue (e1 := e1) (sgn := sgn) (aVal := getS s pa L) (bVal := getS s pb L)
        hdst hhdr hdst_hdr hLpos hL hret hpce1 hsgn_e1
        ((hre1 .x21 (by decide)).trans h21_mu)
        (by simp [rdW, MachineState.getMem, hme1]; exact hra_mu)
        hdst_e1 hL_e1 hprod_e1 hp_bound hsgn_spec
    exact ⟨sf, rf, hpcf, fun r hr hne => (hregf r hr hne).trans (hre1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (hne rfl).elim | decide)),
      hraf, hmemf, hSf⟩
  obtain ⟨sf, rf, hpcf, hregf, hraf, hmemf, hSf⟩ := hS_pre
  have r_save := (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7
  have r_save2 := (((((((r_save.thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14).thenDo r15
  refine ⟨sf, ((((GuardedRunsLe.of_exact r_save2).thenDo r16).thenDo rmu).thenDo (GuardedRunsLe.of_exact re1)).thenDo rf
      |>.mono (by omega) (by simp only [instructionCycles]; omega),
    hpcf,
    fun r hr => by
      by_cases h1 : r = .x1
      · subst h1; exact hraf.trans hra.symm
      · exact (hregf r hr h1).trans ((hregmu r hr h1).trans ((hreg16 r hr h1).trans ((hr15 r).trans (hk14 r hr)))),
    (hmem_s15.mono fun a h => Or.inr (Or.inl h)).trans
      ((hmem16.mono fun a h => Or.inr (Or.inr (by
          have hTpos : 0 < T := lt_of_lt_of_le hLpos hLT
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1, by omega⟩
          · exact ⟨by omega, by omega⟩))).trans
        ((hmemmu.mono fun a h => h.elim Or.inl (fun h2 => Or.inr (Or.inl (h2.elim (fun he => Or.inr (Or.inl he)) (fun hr => Or.inr (Or.inr (Or.inl hr))))))).trans
          ((MemExcept.of_mem_eq hme1 _).trans (MemExcept.of_memOnlyIn hmemf fun a h1 h2 => Or.inl ⟨h1, h2⟩)))),
    hSf⟩

/-- Wrapper instantiating `run_bi_mul_s_gen` with the kernel's own scratch stride `T = L`. -/
theorem run_bi_mul_s {regions : MemoryRegions} {s : State} {dst pa pb L sb tb ret : Nat}
    (hdst : BufOk regions dst (2 * L) true) (hpa : BufOk regions pa L false) (hpb : BufOk regions pb L false)
    (hsa : BufOk regions (tb + 9 * (8 * L)) L true)
    (hsb : BufOk regions (tb + 10 * (8 * L)) L true)
    (hhdr : HdrOk regions sb)
    (hLpos : 0 < L) (hL : L < 2 ^ 59) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hsa_dst : dst + 16 * L ≤ tb + 9 * (8 * L) ∨ tb + 11 * (8 * L) ≤ dst)
    (hsa_a : tb + 9 * (8 * L) + 8 * L ≤ pa ∨ pa + 8 * L ≤ tb + 9 * (8 * L))
    (hsb_b : tb + 10 * (8 * L) + 8 * L ≤ pb ∨ pb + 8 * L ≤ tb + 10 * (8 * L))
    (hsa_b : tb + 9 * (8 * L) + 8 * L ≤ pb ∨ pb + 8 * L ≤ tb + 9 * (8 * L))
    (hsa_hdr : tb + 9 * (8 * L) + 8 * L ≤ sb ∨ sb + 256 ≤ tb + 9 * (8 * L))
    (hsb_hdr : tb + 10 * (8 * L) + 8 * L ≤ sb ∨ sb + 256 ≤ tb + 10 * (8 * L))
    (hdst_hdr : dst + 16 * L ≤ sb ∨ sb + 256 ≤ dst)
    (hpa_hdr : pa + 8 * L ≤ sb ∨ sb + 256 ≤ pa)
    (hpb_hdr : pb + 8 * L ≤ sb ∨ sb + 256 ≤ pb)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bi_mul_s))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pa)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 pb)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 L)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb) :
    ∃ s' : State, GuardedRunsLe regions s s' (101 + 56 * L + L * (13 + 17 * L)) (101 + 56 * L + L * (13 + 17 * L)) ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      MemExcept s s' (fun a => InRange a dst (dst + 16 * L) ∨ MulsHdr sb a ∨
        InRange a (tb + 9 * (8 * L)) (tb + 11 * (8 * L))) ∧
      getS s' dst (2 * L) = getS s pa L * getS s pb L :=
  run_bi_mul_s_gen hdst hpa hpb (le_refl L) (by omega) hsa hsb hhdr hLpos hL hret hsa_dst hsa_a hsb_b
    hsa_b hsa_hdr hsb_hdr hdst_hdr hpa_hdr hpb_hdr hpc hra hx10 hx11 hx12 hx13 hx18 hx21 hx22

end HermiteSVP.Gen
