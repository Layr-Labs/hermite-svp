import Submission.EnumBase
import Submission.BigIntOps2

/-!
# Shared `exact_rhs` Part 1 (`2790..2848 → 2849`)

Split from `EnumCommon.lean` so Part 1 (`erhs_setup` + `erhs_part1`) and Part 2
(`EnumCommon2.lean`) compile 100% in parallel.
-/

set_option autoImplicit false

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

private theorem getU_split_double1 (s : State) (addr L : Nat) :
    getU s addr (2 * L) = getU s addr L + getU s (addr + 8 * L) L * 2 ^ (64 * L) := by
  unfold getU
  rw [show 2 * L = L + L by ring, Finset.sum_range_add, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show addr + 8 * (L + i) = addr + 8 * L + 8 * i by ring,
      show 64 * (L + i) = 64 * i + 64 * L by ring, pow_add, mul_assoc]

private theorem getU_emod_eq_getS_emod1 (s : State) (addr N : Nat) :
    (getU s addr N : Int) % (2 ^ (64 * N) : Int) =
      getS s addr N % (2 ^ (64 * N) : Int) := by
  unfold getS
  dsimp only
  split_ifs
  · rfl
  · push_cast; rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod]

/-- Setup phase of `exact_rhs` (`2790..2819 → 2820`): saves `ra` to `sb+432`,
computes `pPtr` → `sb+448` and `dmulPtr` → `sb+440`, and lands at `lbl_erhs_go` (`2820`). -/
theorem erhs_setup {regions : MemoryRegions}
    {mBase eBase k L sb tb j ret isDual : Nat}
    (hL30 : L = 30) (hk33 : k ≤ 33) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hdual_b : isDual = 0 ∨ isDual = 1)
    (hj_k : j < k) (hprimal_lt : isDual = 0 → j + 1 ≤ k)
    (hm : BufOk regions mBase (k * (k + 1) / 2 * L) false)
    (he : BufOk regions eBase ((5 * k + 1) * L) false)
    (htb : BufOk regions tb (47 * L) true)
    (hhdr : AepsHdrOk regions sb)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_exact_rhs))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 isDual)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 eBase)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 mBase)
    (h408 : rdW s (sb + 408) = BitVec.ofNat 64 j) :
    let pPtr := eAddr eBase k L 4 (if isDual = 0 then j + 1 else j)
    let dmulPtr := if isDual = 0 then tb + 44 * (8 * L) else triAddr mBase L j j
    ∃ g0 : State,
      GuardedRunsLe regions s g0 33 33 ∧
      g0.pc = BitVec.ofNat 64 (4096 + 4 * lbl_erhs_go) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → g0.getReg r = s.getReg r) ∧
      MemExcept s g0 (fun a => a = sb + 432 ∨ a = sb + 440 ∨ a = sb + 448) ∧
      rdW g0 (sb + 432) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      rdW g0 (sb + 440) = BitVec.ofNat 64 dmulPtr ∧
      rdW g0 (sb + 448) = BitVec.ofNat 64 pPtr := by
  intro pPtr dmulPtr
  have hh_lt := hhdr.lt_pow64
  have htb_lt : tb + 47 * (8 * L) ≤ 2 ^ 64 := by
    have := htb.lt_pow64; rw [show 47 * (8 * L) = 8 * (47 * L) by ring]; exact this
  have hm_lt : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by
    have := hm.lt_pow64; rw [show k * (k + 1) / 2 * (8 * L) = 8 * (k * (k + 1) / 2 * L) by ring]; exact this
  have he_lt : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by
    have := he.lt_pow64; rw [show (5 * k + 1) * (8 * L) = 8 * ((5 * k + 1) * L) by ring]; exact this
  have h408r := hhdr.slot (off := 51) (by decide)
  have h432w := hhdr.slot (off := 54) (by decide)
  have h440w := hhdr.slot (off := 55) (by decide)
  have h448w := hhdr.slot (off := 56) (by decide)
  -- 2790: SD x21 x1 432
  obtain ⟨s1, r1, hpc1, hwr1, hfr1, hr1⟩ := step_sd_ex (regions := regions) (s := s) (idx := 2790) (addr := sb + 432) (by omega) hpc dec_2790
    (by rw [hx21, show (432 : BitVec 12) = BitVec.ofNat 12 432 from rfl, bv64_add_sext12_nat (off := 432) (by decide)]) h432w.1 h432w.2.1 h432w.2.2.1
  rcases hdual_b with rfl | rfl
  · -- Primal (2791..2804 → 2820)
    have hj1_le := hprimal_lt rfl
    have hp_le := eAddr_le_end (eBase := eBase) (L := L) (by omega : (4 < 5 ∧ j + 1 < k) ∨ (4 = 4 ∧ j + 1 = k))
    obtain ⟨p1, rp1, hpcp1, hmp1, hrp1⟩ := step_br_ex (regions := regions) (s := s1) (idx := 2791) (target := 2792) (by omega) hpc1 dec_2791 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [(hr1 .x10).trans hx10, getReg_x0]; simp only [hpc1]; exact congrArg s1.setPC (pc_add4 2791))
    obtain ⟨p2, rp2, hpcp2, hmp2, hx5_p2, hrp2⟩ := step_ld_ex (regions := regions) (s := p1) (idx := 2792) (addr := sb + 408) (by omega) hpcp1 dec_2792
      (by rw [(hrp1 .x21).trans ((hr1 .x21).trans hx21), show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
    obtain ⟨p3, rp3, hpcp3, hmp3, hx5_p3, hrp3⟩ := step_alu_ex (regions := regions) (s := p2) (idx := 2793) (rd := .x5) (val := BitVec.ofNat 64 (j + 1)) (by omega) hpcp2 dec_2793 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx5_p2]
          have h408_p1 : rdW p1 (sb + 408) = rdW s (sb + 408) := by
            simp only [rdW, MachineState.getMem, hmp1]; exact hfr1 (sb + 408) (by omega) (by omega)
          rw [h408_p1, h408, sext12_one, bv64_add]) (by decide)
    obtain ⟨p4, rp4, hpcp4, hmp4, hx28_p4, hrp4⟩ := step_alu_ex (regions := regions) (s := p3) (idx := 2794) (rd := .x28) (val := 4#64) (by omega) hpcp3 dec_2794 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
    obtain ⟨p5, rp5, hpcp5, hmp5, hx28_p5, hrp5⟩ := step_alu_ex (regions := regions) (s := p4) (idx := 2795) (rd := .x28) (val := BitVec.ofNat 64 (4 * k)) (by omega) hpcp4 dec_2795 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx28_p4, (hrp4 .x8 (by decide)).trans ((hrp3 .x8 (by decide)).trans ((hrp2 .x8 (by decide)).trans ((hrp1 .x8).trans ((hr1 .x8).trans hx8)))), show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨p6, rp6, hpcp6, hmp6, hx28_p6, hrp6⟩ := step_alu_ex (regions := regions) (s := p5) (idx := 2796) (rd := .x28) (val := BitVec.ofNat 64 (4 * k + (j + 1))) (by omega) hpcp5 dec_2796 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx28_p5, (hrp5 .x5 (by decide)).trans ((hrp4 .x5 (by decide)).trans hx5_p3), bv64_add]) (by decide)
    obtain ⟨p7, rp7, hpcp7, hmp7, hx28_p7, hrp7⟩ := step_alu_ex (regions := regions) (s := p6) (idx := 2797) (rd := .x28) (val := BitVec.ofNat 64 ((4 * k + (j + 1)) * (8 * L))) (by omega) hpcp6 dec_2797 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx28_p6, (hrp6 .x18 (by decide)).trans ((hrp5 .x18 (by decide)).trans ((hrp4 .x18 (by decide)).trans ((hrp3 .x18 (by decide)).trans ((hrp2 .x18 (by decide)).trans ((hrp1 .x18).trans ((hr1 .x18).trans hx18)))))), ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨p8, rp8, hpcp8, hmp8, hx6_p8, hrp8⟩ := step_alu_ex (regions := regions) (s := p7) (idx := 2798) (rd := .x6) (val := BitVec.ofNat 64 pPtr) (by omega) hpcp7 dec_2798 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hrp7 .x23 (by decide)).trans ((hrp6 .x23 (by decide)).trans ((hrp5 .x23 (by decide)).trans ((hrp4 .x23 (by decide)).trans ((hrp3 .x23 (by decide)).trans ((hrp2 .x23 (by decide)).trans ((hrp1 .x23).trans ((hr1 .x23).trans hx23))))))), hx28_p7, bv64_add]; simp only [pPtr, eAddr, ite_true]) (by decide)
    obtain ⟨p9, rp9, hpcp9, hwrp9, hfrp9, hrp9⟩ := step_sd_ex (regions := regions) (s := p8) (idx := 2799) (addr := sb + 448) (by omega) hpcp8 dec_2799
      (by rw [(hrp8 .x21 (by decide)).trans ((hrp7 .x21 (by decide)).trans ((hrp6 .x21 (by decide)).trans ((hrp5 .x21 (by decide)).trans ((hrp4 .x21 (by decide)).trans ((hrp3 .x21 (by decide)).trans ((hrp2 .x21 (by decide)).trans ((hrp1 .x21).trans ((hr1 .x21).trans hx21)))))))), show (448 : BitVec 12) = BitVec.ofNat 12 448 from rfl, bv64_add_sext12_nat (off := 448) (by decide)]) h448w.1 h448w.2.1 h448w.2.2.1
    obtain ⟨p10, rp10, hpcp10, hmp10, hx6_p10, hrp10⟩ := step_alu_ex (regions := regions) (s := p9) (idx := 2800) (rd := .x6) (val := 44#64) (by omega) hpcp9 dec_2800 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
    obtain ⟨p11, rp11, hpcp11, hmp11, hx6_p11, hrp11⟩ := step_alu_ex (regions := regions) (s := p10) (idx := 2801) (rd := .x6) (val := BitVec.ofNat 64 (44 * (8 * L))) (by omega) hpcp10 dec_2801 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx6_p10, (hrp10 .x18 (by decide)).trans ((hrp9 .x18).trans ((hrp8 .x18 (by decide)).trans ((hrp7 .x18 (by decide)).trans ((hrp6 .x18 (by decide)).trans ((hrp5 .x18 (by decide)).trans ((hrp4 .x18 (by decide)).trans ((hrp3 .x18 (by decide)).trans ((hrp2 .x18 (by decide)).trans ((hrp1 .x18).trans ((hr1 .x18).trans hx18)))))))))), show (44#64 : BitVec 64) = BitVec.ofNat 64 44 from rfl, ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨p12, rp12, hpcp12, hmp12, hx6_p12, hrp12⟩ := step_alu_ex (regions := regions) (s := p11) (idx := 2802) (rd := .x6) (val := BitVec.ofNat 64 dmulPtr) (by omega) hpcp11 dec_2802 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hrp11 .x22 (by decide)).trans ((hrp10 .x22 (by decide)).trans ((hrp9 .x22).trans ((hrp8 .x22 (by decide)).trans ((hrp7 .x22 (by decide)).trans ((hrp6 .x22 (by decide)).trans ((hrp5 .x22 (by decide)).trans ((hrp4 .x22 (by decide)).trans ((hrp3 .x22 (by decide)).trans ((hrp2 .x22 (by decide)).trans ((hrp1 .x22).trans ((hr1 .x22).trans hx22))))))))))), hx6_p11, bv64_add]; simp only [dmulPtr, ite_true]) (by decide)
    obtain ⟨p13, rp13, hpcp13, hwrp13, hfrp13, hrp13⟩ := step_sd_ex (regions := regions) (s := p12) (idx := 2803) (addr := sb + 440) (by omega) hpcp12 dec_2803
      (by rw [(hrp12 .x21 (by decide)).trans ((hrp11 .x21 (by decide)).trans ((hrp10 .x21 (by decide)).trans ((hrp9 .x21).trans ((hrp8 .x21 (by decide)).trans ((hrp7 .x21 (by decide)).trans ((hrp6 .x21 (by decide)).trans ((hrp5 .x21 (by decide)).trans ((hrp4 .x21 (by decide)).trans ((hrp3 .x21 (by decide)).trans ((hrp2 .x21 (by decide)).trans ((hrp1 .x21).trans ((hr1 .x21).trans hx21)))))))))))), show (440 : BitVec 12) = BitVec.ofNat 12 440 from rfl, bv64_add_sext12_nat (off := 440) (by decide)]) h440w.1 h440w.2.1 h440w.2.2.1
    obtain ⟨p14, rp14, hpcp14, hmp14, hrp14⟩ := step_j_ex (regions := regions) (s := p13) (idx := 2804) (target := lbl_erhs_go) (by omega) hpcp13 dec_2804 (pc_jal_fwd (idx := 2804) (target := lbl_erhs_go) (off := 64) (by decide) (by decide))
    have r_p := (((((((((((((r1.thenDo rp1).thenDo rp2).thenDo rp3).thenDo rp4).thenDo rp5).thenDo rp6).thenDo rp7).thenDo rp8).thenDo rp9).thenDo rp10).thenDo rp11).thenDo rp12).thenDo rp13).thenDo rp14
    refine ⟨p14, (GuardedRunsLe.of_exact r_p).mono (by omega) (by simp only [instructionCycles]; omega), hpcp14,
      fun r hr h1 => by
        have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
        exact (hrp14 r).trans ((hrp13 r).trans ((hrp12 r hn.2.1).trans ((hrp11 r hn.2.1).trans ((hrp10 r hn.2.1).trans ((hrp9 r).trans ((hrp8 r hn.2.1).trans ((hrp7 r hn.2.2).trans ((hrp6 r hn.2.2).trans ((hrp5 r hn.2.2).trans ((hrp4 r hn.2.2).trans ((hrp3 r hn.1).trans ((hrp2 r hn.1).trans ((hrp1 r).trans (hr1 r)))))))))))))),
      fun a ha hnot => by
        change rdW p14 a = rdW s a
        simp only [not_or] at hnot
        have h13 : rdW p14 a = rdW p13 a := by simp only [rdW, MachineState.getMem, hmp14]
        have h12 : rdW p13 a = rdW p12 a := hfrp13 a ha (by omega)
        have h9 : rdW p12 a = rdW p9 a := by simp only [rdW, MachineState.getMem, hmp12, hmp11, hmp10]
        have h8 : rdW p9 a = rdW p8 a := hfrp9 a ha (by omega)
        have h1' : rdW p8 a = rdW s1 a := by simp only [rdW, MachineState.getMem, hmp8, hmp7, hmp6, hmp5, hmp4, hmp3, hmp2, hmp1]
        rw [h13, h12, h9, h8, h1']; exact hfr1 a ha (by omega),
      by change rdW p14 (sb + 432) = _
         rw [show rdW p14 (sb + 432) = rdW p13 (sb + 432) by simp only [rdW, MachineState.getMem, hmp14],
             hfrp13 (sb + 432) (by omega) (by omega),
             show rdW p12 (sb + 432) = rdW p9 (sb + 432) by simp only [rdW, MachineState.getMem, hmp12, hmp11, hmp10],
             hfrp9 (sb + 432) (by omega) (by omega),
             show rdW p8 (sb + 432) = rdW s1 (sb + 432) by simp only [rdW, MachineState.getMem, hmp8, hmp7, hmp6, hmp5, hmp4, hmp3, hmp2, hmp1],
             hwr1, hra],
      by change rdW p14 (sb + 440) = _
         rw [show rdW p14 (sb + 440) = rdW p13 (sb + 440) by simp only [rdW, MachineState.getMem, hmp14], hwrp13, hx6_p12],
      by change rdW p14 (sb + 448) = _
         rw [show rdW p14 (sb + 448) = rdW p13 (sb + 448) by simp only [rdW, MachineState.getMem, hmp14],
             hfrp13 (sb + 448) (by omega) (by omega),
             show rdW p12 (sb + 448) = rdW p9 (sb + 448) by simp only [rdW, MachineState.getMem, hmp12, hmp11, hmp10],
             hwrp9, hx6_p8]⟩
  · -- Dual (2791 → 2805..2819 → 2820)
    have hp_le := eAddr_le_end (eBase := eBase) (L := L) (Or.inl ⟨(by decide : 4 < 5), hj_k⟩)
    have htri_le := triAddr_le_end (mBase := mBase) (L := L) hj_k le_rfl
    obtain ⟨d1, rd1, hpcd1, hmd1, hrd1⟩ := step_br_ex (regions := regions) (s := s1) (idx := 2791) (target := lbl_erhs_dual) (by omega) hpc1 dec_2791 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [(hr1 .x10).trans hx10, getReg_x0]; simp only [hpc1]
          rw [show (56 : BitVec 13) = BitVec.ofNat 13 56 from rfl]
          exact congrArg s1.setPC (pc_branch_fwd (idx := 2791) (target := lbl_erhs_dual) (off := 56) (by decide) (by decide)))
    obtain ⟨d2, rd2, hpcd2, hmd2, hx5_d2, hrd2⟩ := step_ld_ex (regions := regions) (s := d1) (idx := 2805) (addr := sb + 408) (by omega) hpcd1 dec_2805
      (by rw [(hrd1 .x21).trans ((hr1 .x21).trans hx21), show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
    have h5_d2 : d2.getReg .x5 = BitVec.ofNat 64 j := hx5_d2.trans (by
      change rdW d1 (sb + 408) = BitVec.ofNat 64 j
      rw [show rdW d1 (sb + 408) = rdW s1 (sb + 408) by simp only [rdW, MachineState.getMem, hmd1],
          hfr1 (sb + 408) (by omega) (by omega), h408])
    obtain ⟨d3, rd3, hpcd3, hmd3, hx28_d3, hrd3⟩ := step_alu_ex (regions := regions) (s := d2) (idx := 2806) (rd := .x28) (val := 4#64) (by omega) hpcd2 dec_2806 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
    obtain ⟨d4, rd4, hpcd4, hmd4, hx28_d4, hrd4⟩ := step_alu_ex (regions := regions) (s := d3) (idx := 2807) (rd := .x28) (val := BitVec.ofNat 64 (4 * k)) (by omega) hpcd3 dec_2807 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx28_d3, (hrd3 .x8 (by decide)).trans ((hrd2 .x8 (by decide)).trans ((hrd1 .x8).trans ((hr1 .x8).trans hx8))), show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨d5, rd5, hpcd5, hmd5, hx28_d5, hrd5⟩ := step_alu_ex (regions := regions) (s := d4) (idx := 2808) (rd := .x28) (val := BitVec.ofNat 64 (4 * k + j)) (by omega) hpcd4 dec_2808 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx28_d4, (hrd4 .x5 (by decide)).trans ((hrd3 .x5 (by decide)).trans h5_d2), bv64_add]) (by decide)
    obtain ⟨d6, rd6, hpcd6, hmd6, hx28_d6, hrd6⟩ := step_alu_ex (regions := regions) (s := d5) (idx := 2809) (rd := .x28) (val := BitVec.ofNat 64 ((4 * k + j) * (8 * L))) (by omega) hpcd5 dec_2809 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx28_d5, (hrd5 .x18 (by decide)).trans ((hrd4 .x18 (by decide)).trans ((hrd3 .x18 (by decide)).trans ((hrd2 .x18 (by decide)).trans ((hrd1 .x18).trans ((hr1 .x18).trans hx18))))), ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨d7, rd7, hpcd7, hmd7, hx6_d7, hrd7⟩ := step_alu_ex (regions := regions) (s := d6) (idx := 2810) (rd := .x6) (val := BitVec.ofNat 64 pPtr) (by omega) hpcd6 dec_2810 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hrd6 .x23 (by decide)).trans ((hrd5 .x23 (by decide)).trans ((hrd4 .x23 (by decide)).trans ((hrd3 .x23 (by decide)).trans ((hrd2 .x23 (by decide)).trans ((hrd1 .x23).trans ((hr1 .x23).trans hx23)))))), hx28_d6, bv64_add]; simp only [pPtr, eAddr, show (1 : Nat) ≠ 0 by decide, ite_false]) (by decide)
    obtain ⟨d8, rd8, hpcd8, hwrd8, hfrd8, hrd8⟩ := step_sd_ex (regions := regions) (s := d7) (idx := 2811) (addr := sb + 448) (by omega) hpcd7 dec_2811
      (by rw [(hrd7 .x21 (by decide)).trans ((hrd6 .x21 (by decide)).trans ((hrd5 .x21 (by decide)).trans ((hrd4 .x21 (by decide)).trans ((hrd3 .x21 (by decide)).trans ((hrd2 .x21 (by decide)).trans ((hrd1 .x21).trans ((hr1 .x21).trans hx21))))))), show (448 : BitVec 12) = BitVec.ofNat 12 448 from rfl, bv64_add_sext12_nat (off := 448) (by decide)]) h448w.1 h448w.2.1 h448w.2.2.1
    obtain ⟨d9, rd9, hpcd9, hmd9, hx5_d9, hrd9⟩ := step_ld_ex (regions := regions) (s := d8) (idx := 2812) (addr := sb + 408) (by omega) hpcd8 dec_2812
      (by rw [(hrd8 .x21).trans ((hrd7 .x21 (by decide)).trans ((hrd6 .x21 (by decide)).trans ((hrd5 .x21 (by decide)).trans ((hrd4 .x21 (by decide)).trans ((hrd3 .x21 (by decide)).trans ((hrd2 .x21 (by decide)).trans ((hrd1 .x21).trans ((hr1 .x21).trans hx21)))))))), show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
    have h5_d9 : d9.getReg .x5 = BitVec.ofNat 64 j := hx5_d9.trans (by
      change rdW d8 (sb + 408) = BitVec.ofNat 64 j
      rw [hfrd8 (sb + 408) (by omega) (by omega),
          show rdW d7 (sb + 408) = rdW s1 (sb + 408) by simp only [rdW, MachineState.getMem, hmd7, hmd6, hmd5, hmd4, hmd3, hmd2, hmd1],
          hfr1 (sb + 408) (by omega) (by omega), h408])
    obtain ⟨d10, rd10, hpcd10, hmd10, hx28_d10, hrd10⟩ := step_alu_ex (regions := regions) (s := d9) (idx := 2813) (rd := .x28) (val := BitVec.ofNat 64 (j + 1)) (by omega) hpcd9 dec_2813 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [h5_d9, sext12_one, bv64_add]) (by decide)
    obtain ⟨d11, rd11, hpcd11, hmd11, hx28_d11, hrd11⟩ := step_alu_ex (regions := regions) (s := d10) (idx := 2814) (rd := .x28) (val := BitVec.ofNat 64 (j * (j + 1))) (by omega) hpcd10 dec_2814 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hrd10 .x5 (by decide)).trans h5_d9, hx28_d10, ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨d12, rd12, hpcd12, hmd12, hx28_d12, hrd12⟩ := step_alu_ex (regions := regions) (s := d11) (idx := 2815) (rd := .x28) (val := BitVec.ofNat 64 (j * (j + 1) / 2)) (by omega) hpcd11 dec_2815 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx28_d11]
          have hjj : j * (j + 1) < 2 ^ 64 := by
            have : j * (j + 1) ≤ 33 * 34 := Nat.mul_le_mul (by omega) (by omega)
            omega
          have hjj2 : j * (j + 1) / 2 < 2 ^ 64 := by omega
          have hshr : BitVec.ofNat 64 (j * (j + 1)) >>> (1 : BitVec 6).toNat = BitVec.ofNat 64 (j * (j + 1) / 2) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ushiftRight, bv64_toNat_eq hjj, bv64_toNat_eq hjj2,
                show (1 : BitVec 6).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow, pow_one]
          rw [hshr]) (by decide)
    obtain ⟨d13, rd13, hpcd13, hmd13, hx28_d13, hrd13⟩ := step_alu_ex (regions := regions) (s := d12) (idx := 2816) (rd := .x28) (val := BitVec.ofNat 64 (j * (j + 1) / 2 + j)) (by omega) hpcd12 dec_2816 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx28_d12, (hrd12 .x5 (by decide)).trans ((hrd11 .x5 (by decide)).trans ((hrd10 .x5 (by decide)).trans h5_d9)), bv64_add]) (by decide)
    obtain ⟨d14, rd14, hpcd14, hmd14, hx28_d14, hrd14⟩ := step_alu_ex (regions := regions) (s := d13) (idx := 2817) (rd := .x28) (val := BitVec.ofNat 64 ((j * (j + 1) / 2 + j) * (8 * L))) (by omega) hpcd13 dec_2817 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx28_d13, (hrd13 .x18 (by decide)).trans ((hrd12 .x18 (by decide)).trans ((hrd11 .x18 (by decide)).trans ((hrd10 .x18 (by decide)).trans ((hrd9 .x18 (by decide)).trans ((hrd8 .x18).trans ((hrd7 .x18 (by decide)).trans ((hrd6 .x18 (by decide)).trans ((hrd5 .x18 (by decide)).trans ((hrd4 .x18 (by decide)).trans ((hrd3 .x18 (by decide)).trans ((hrd2 .x18 (by decide)).trans ((hrd1 .x18).trans ((hr1 .x18).trans hx18))))))))))))), ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨d15, rd15, hpcd15, hmd15, hx6_d15, hrd15⟩ := step_alu_ex (regions := regions) (s := d14) (idx := 2818) (rd := .x6) (val := BitVec.ofNat 64 dmulPtr) (by omega) hpcd14 dec_2818 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hrd14 .x24 (by decide)).trans ((hrd13 .x24 (by decide)).trans ((hrd12 .x24 (by decide)).trans ((hrd11 .x24 (by decide)).trans ((hrd10 .x24 (by decide)).trans ((hrd9 .x24 (by decide)).trans ((hrd8 .x24).trans ((hrd7 .x24 (by decide)).trans ((hrd6 .x24 (by decide)).trans ((hrd5 .x24 (by decide)).trans ((hrd4 .x24 (by decide)).trans ((hrd3 .x24 (by decide)).trans ((hrd2 .x24 (by decide)).trans ((hrd1 .x24).trans ((hr1 .x24).trans hx24)))))))))))))), hx28_d14, bv64_add]; simp only [dmulPtr, triAddr, triIdx, show (1 : Nat) ≠ 0 by decide, ite_false]) (by decide)
    obtain ⟨d16, rd16, hpcd16, hwrd16, hfrd16, hrd16⟩ := step_sd_ex (regions := regions) (s := d15) (idx := 2819) (addr := sb + 440) (by omega) hpcd15 dec_2819
      (by rw [(hrd15 .x21 (by decide)).trans ((hrd14 .x21 (by decide)).trans ((hrd13 .x21 (by decide)).trans ((hrd12 .x21 (by decide)).trans ((hrd11 .x21 (by decide)).trans ((hrd10 .x21 (by decide)).trans ((hrd9 .x21 (by decide)).trans ((hrd8 .x21).trans ((hrd7 .x21 (by decide)).trans ((hrd6 .x21 (by decide)).trans ((hrd5 .x21 (by decide)).trans ((hrd4 .x21 (by decide)).trans ((hrd3 .x21 (by decide)).trans ((hrd2 .x21 (by decide)).trans ((hrd1 .x21).trans ((hr1 .x21).trans hx21))))))))))))))), show (440 : BitVec 12) = BitVec.ofNat 12 440 from rfl, bv64_add_sext12_nat (off := 440) (by decide)]) h440w.1 h440w.2.1 h440w.2.2.1
    have r_d := (((((((((((((((r1.thenDo rd1).thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6).thenDo rd7).thenDo rd8).thenDo rd9).thenDo rd10).thenDo rd11).thenDo rd12).thenDo rd13).thenDo rd14).thenDo rd15).thenDo rd16
    refine ⟨d16, (GuardedRunsLe.of_exact r_d).mono (by omega) (by simp only [instructionCycles]; omega), hpcd16,
      fun r hr h1 => by
        have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
        exact (hrd16 r).trans ((hrd15 r hn.2.1).trans ((hrd14 r hn.2.2).trans ((hrd13 r hn.2.2).trans ((hrd12 r hn.2.2).trans ((hrd11 r hn.2.2).trans ((hrd10 r hn.2.2).trans ((hrd9 r hn.1).trans ((hrd8 r).trans ((hrd7 r hn.2.1).trans ((hrd6 r hn.2.2).trans ((hrd5 r hn.2.2).trans ((hrd4 r hn.2.2).trans ((hrd3 r hn.2.2).trans ((hrd2 r hn.1).trans ((hrd1 r).trans (hr1 r)))))))))))))))),
      fun a ha hnot => by
        change rdW d16 a = rdW s a
        simp only [not_or] at hnot
        rw [hfrd16 a ha (by omega),
            show rdW d15 a = rdW d8 a by simp only [rdW, MachineState.getMem, hmd15, hmd14, hmd13, hmd12, hmd11, hmd10, hmd9],
            hfrd8 a ha (by omega),
            show rdW d7 a = rdW s1 a by simp only [rdW, MachineState.getMem, hmd7, hmd6, hmd5, hmd4, hmd3, hmd2, hmd1]]
        exact hfr1 a ha (by omega),
      by change rdW d16 (sb + 432) = _
         rw [hfrd16 (sb + 432) (by omega) (by omega),
             show rdW d15 (sb + 432) = rdW d8 (sb + 432) by simp only [rdW, MachineState.getMem, hmd15, hmd14, hmd13, hmd12, hmd11, hmd10, hmd9],
             hfrd8 (sb + 432) (by omega) (by omega),
             show rdW d7 (sb + 432) = rdW s1 (sb + 432) by simp only [rdW, MachineState.getMem, hmd7, hmd6, hmd5, hmd4, hmd3, hmd2, hmd1],
             hwr1, hra],
      by change rdW d16 (sb + 440) = _; rw [hwrd16, hx6_d15],
      by change rdW d16 (sb + 448) = _
         rw [hfrd16 (sb + 448) (by omega) (by omega),
             show rdW d15 (sb + 448) = rdW d8 (sb + 448) by simp only [rdW, MachineState.getMem, hmd15, hmd14, hmd13, hmd12, hmd11, hmd10, hmd9],
             hwrd8, hx6_d7]⟩

set_option maxHeartbeats 1200000 in
/-- First half of `exact_rhs` (`2820..2848 → 2849`):
runs `bi_sdiv_pos`, `bi_sub`, and `bi_mul_s` to compute `tb[20..21] := (N / dref - P) * dmul`
and `tb[6] := N % dref`. -/
theorem erhs_part1 {regions : MemoryRegions}
    {L sb tb pPtr dmulPtr drefPtr : Nat}
    {N dref P dmul : Int}
    (hL30 : L = 30)
    (htb : BufOk regions tb (47 * L) true)
    (hhdr : AepsHdrOk regions sb)
    (hp_buf : BufOk regions pPtr L false)
    (hdmul_buf : BufOk regions dmulPtr L false)
    (hdref_buf : BufOk regions drefPtr L false)
    (htb_hdr : tb + 47 * (8 * L) ≤ sb ∨ sb + 512 ≤ tb)
    (hp_tb : pPtr + 8 * L ≤ tb ∨ tb + 47 * (8 * L) ≤ pPtr)
    (hp_sb : pPtr + 8 * L ≤ sb ∨ sb + 512 ≤ pPtr)
    (hdmul_tb : dmulPtr + 8 * L ≤ tb ∨ tb + 26 * (8 * L) ≤ dmulPtr)
    (hdmul_sb : dmulPtr + 8 * L ≤ sb ∨ sb + 512 ≤ dmulPtr)
    (hdref_tb : drefPtr + 8 * L ≤ tb ∨ tb + 26 * (8 * L) ≤ drefPtr)
    (hdref_sb : drefPtr + 8 * L ≤ sb ∨ sb + 512 ≤ drefPtr)
    (hdref_pos : 0 < dref) (hdref_lt : dref < 2 ^ (64 * L - 1))
    (hN_nn : 0 ≤ N) (hN_lt : N < 2 ^ (64 * (2 * L) - 1))
    (hfit_q : |N / dref - P| < 2 ^ (64 * L - 1))
    {g0 : State}
    (hpcg0 : g0.pc = BitVec.ofNat 64 (4096 + 4 * lbl_erhs_go))
    (hx9 : g0.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : g0.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx21 : g0.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : g0.getReg .x22 = BitVec.ofNat 64 tb)
    (h312 : rdW g0 (sb + 312) = BitVec.ofNat 64 drefPtr)
    (h440 : rdW g0 (sb + 440) = BitVec.ofNat 64 dmulPtr)
    (h448 : rdW g0 (sb + 448) = BitVec.ofNat 64 pPtr)
    (hN_g0 : getS g0 (tb + 33 * (8 * L)) (2 * L) = N)
    (hP_g0 : getS g0 pPtr L = P)
    (hdmul_g0 : getS g0 dmulPtr L = dmul)
    (hdref_g0 : getS g0 drefPtr L = dref) :
    ∃ sm1 : State,
      GuardedRunsLe regions g0 sm1
        (45 + (180 + 180 * (2 * L) + 128 * (2 * L) * (76 + 40 * (2 * L))) +
          (4 + 15 * L) + (120 + 64 * L + L * (13 + 21 * L)))
        (45 + (180 + 180 * (2 * L) + 128 * (2 * L) * (76 + 40 * (2 * L))) +
          (4 + 15 * L) + (120 + 64 * L + L * (13 + 21 * L))) ∧
      sm1.pc = BitVec.ofNat 64 (4096 + 4 * 2849) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sm1.getReg r = g0.getReg r) ∧
      MemExcept g0 sm1 (fun a =>
        (InRange a tb (tb + 13 * (8 * L)) ∨ InRange a (tb + 20 * (8 * L)) (tb + 26 * (8 * L))) ∨
        a = sb + 24 ∨ a = sb + 32 ∨ a = sb + 40 ∨ a = sb + 48 ∨ a = sb + 56 ∨
        InRange a (sb + 128) (sb + 236) ∨ a = sb + 248) ∧
      getS sm1 (tb + 20 * (8 * L)) (2 * L) = (N / dref - P) * dmul ∧
      getS sm1 (tb + 6 * (8 * L)) L = N % dref := by
  have hh_lt := hhdr.lt_pow64
  have htb_lt : tb + 47 * (8 * L) ≤ 2 ^ 64 := by
    have := htb.lt_pow64; rw [show 47 * (8 * L) = 8 * (47 * L) by ring]; exact this
  have hp_lt64 : pPtr + 8 * L ≤ 2 ^ 64 := by have := hp_buf.lt_pow64; omega
  have hdmul_lt64 : dmulPtr + 8 * L ≤ 2 ^ 64 := by have := hdmul_buf.lt_pow64; omega
  have hdref_lt64 : drefPtr + 8 * L ≤ 2 ^ 64 := by have := hdref_buf.lt_pow64; omega
  have h312r := hhdr.slot (off := 39) (by decide)
  have h440r := hhdr.slot (off := 55) (by decide)
  have h448r := hhdr.slot (off := 56) (by decide)
  have htb_slot : ∀ slot w, slot + w ≤ 47 → BufOk regions (tb + slot * (8 * L)) (w * L) true := fun slot w hw => by
    have h := htb.sub (off := slot * L) (n := w * L) (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right L (by omega))
    rwa [show tb + 8 * (slot * L) = tb + slot * (8 * L) by ring] at h
  -- 1. 2820..2830: bi_sdiv_pos(T_Q=4, T_R=6, T_PROD=33, *drefPtr, 2*L)
  let q : Int := N / dref
  let r : Int := N % dref
  have hr_nn : 0 ≤ r := Int.emod_nonneg N hdref_pos.ne'
  have hr_lt : r < dref := Int.emod_lt_of_pos N hdref_pos
  obtain ⟨a1, ra1, hpca1, hma1, hx10_a1, hra1⟩ := step_alu_ex (regions := regions) (s := g0) (idx := 2820) (rd := .x10) (val := 4#64) (by omega) hpcg0 dec_2820 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx10_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 2821) (rd := .x10) (val := BitVec.ofNat 64 (4 * (8 * L))) (by omega) hpca1 dec_2821 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_a1, (hra1 .x18 (by decide)).trans hx18, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx10_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 2822) (rd := .x10) (val := BitVec.ofNat 64 (tb + 4 * (8 * L))) (by omega) hpca2 dec_2822 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans hx22), hx10_a2, bv64_add]) (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx11_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 2823) (rd := .x11) (val := 6#64) (by omega) hpca3 dec_2823 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  obtain ⟨a5, ra5, hpca5, hma5, hx11_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 2824) (rd := .x11) (val := BitVec.ofNat 64 (6 * (8 * L))) (by omega) hpca4 dec_2824 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_a4, (hra4 .x18 (by decide)).trans ((hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18 (by decide)).trans hx18))), show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨a6, ra6, hpca6, hma6, hx11_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 2825) (rd := .x11) (val := BitVec.ofNat 64 (tb + 6 * (8 * L))) (by omega) hpca5 dec_2825 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra5 .x22 (by decide)).trans ((hra4 .x22 (by decide)).trans ((hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans hx22)))), hx11_a5, bv64_add]) (by decide)
  obtain ⟨a7, ra7, hpca7, hma7, hx12_a7, hra7⟩ := step_alu_ex (regions := regions) (s := a6) (idx := 2826) (rd := .x12) (val := 33#64) (by omega) hpca6 dec_2826 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  obtain ⟨a8, ra8, hpca8, hma8, hx12_a8, hra8⟩ := step_alu_ex (regions := regions) (s := a7) (idx := 2827) (rd := .x12) (val := BitVec.ofNat 64 (33 * (8 * L))) (by omega) hpca7 dec_2827 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_a7, (hra7 .x18 (by decide)).trans ((hra6 .x18 (by decide)).trans ((hra5 .x18 (by decide)).trans ((hra4 .x18 (by decide)).trans ((hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18 (by decide)).trans hx18)))))), show (33#64 : BitVec 64) = BitVec.ofNat 64 33 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨a9, ra9, hpca9, hma9, hx12_a9, hra9⟩ := step_alu_ex (regions := regions) (s := a8) (idx := 2828) (rd := .x12) (val := BitVec.ofNat 64 (tb + 33 * (8 * L))) (by omega) hpca8 dec_2828 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra8 .x22 (by decide)).trans ((hra7 .x22 (by decide)).trans ((hra6 .x22 (by decide)).trans ((hra5 .x22 (by decide)).trans ((hra4 .x22 (by decide)).trans ((hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans hx22))))))), hx12_a8, bv64_add]) (by decide)
  obtain ⟨a10, ra10, hpca10, hma10, hx13_a10, hra10⟩ := step_ld_ex (regions := regions) (s := a9) (idx := 2829) (addr := sb + 312) (by omega) hpca9 dec_2829
    (by rw [(hra9 .x21 (by decide)).trans ((hra8 .x21 (by decide)).trans ((hra7 .x21 (by decide)).trans ((hra6 .x21 (by decide)).trans ((hra5 .x21 (by decide)).trans ((hra4 .x21 (by decide)).trans ((hra3 .x21 (by decide)).trans ((hra2 .x21 (by decide)).trans ((hra1 .x21 (by decide)).trans hx21)))))))), show (312 : BitVec 12) = BitVec.ofNat 12 312 from rfl, bv64_add_sext12_nat (off := 312) (by decide)]) h312r.1 h312r.2.1 h312r.2.2.2 (by decide)
  obtain ⟨a11, ra11, hpca11, hma11, hx1_a11, hra11⟩ := step_jal_ex (regions := regions) (s := a10) (idx := 2830) (target := lbl_bi_sdiv_pos) (by omega) hpca10 dec_2830 (pc_jal_bwd (off := 2087544) (by decide) (by decide) (by omega) (by decide)) (by decide)
  have hma11_g0 : a11.mem = g0.mem := hma11.trans (hma10.trans (hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))))))
  have h13_dref : a11.getReg .x13 = BitVec.ofNat 64 drefPtr := by
    rw [(hra11 .x13 (by decide)).trans hx13_a10, show rdW a9 (sb + 312) = rdW g0 (sb + 312) by simp only [rdW, MachineState.getMem, hma9, hma8, hma7, hma6, hma5, hma4, hma3, hma2, hma1], h312]
  have hpr_buf : BufOk regions (tb + 6 * (8 * L)) (L + 1) true :=
    (htb.sub (off := 6 * L) (n := L + 1) (by omega)) |> fun h => by
      rwa [show tb + 8 * (6 * L) = tb + 6 * (8 * L) by ring] at h
  have hsc_buf : BufOk regions (tb + 11 * (8 * L)) (2 * L) true := htb_slot 11 2 (by decide)
  obtain ⟨sdv, rsdv, hpcsdv, hregsdv, hmemsdv, hq_sdv, hr_sdv⟩ :=
    run_bi_sdiv_pos (regions := regions) (s := a11)
      (htb_slot 4 2 (by decide)) hpr_buf (htb_slot 33 2 (by decide)).toRead hdref_buf hsc_buf
      hhdr.toHdrOk (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (hdref_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
      (Or.inl (by omega)) (hdref_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
      (hdref_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (hdref_sb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (by rw [show getS a11 drefPtr L = getS g0 drefPtr L from getS_congr fun _ _ => by simp only [rdW, MachineState.getMem, hma11_g0], hdref_g0]; exact hdref_pos)
      (by rw [show getS a11 (tb + 33 * (8 * L)) (2 * L) = getS g0 (tb + 33 * (8 * L)) (2 * L) from getS_congr fun _ _ => by simp only [rdW, MachineState.getMem, hma11_g0], hN_g0]; have : (0 : Int) < 2 ^ (64 * (2 * L) - 1) := pow_pos (by norm_num) _; omega)
      hpca11 hx1_a11
      ((hra11 .x10 (by decide)).trans ((hra10 .x10 (by decide)).trans ((hra9 .x10 (by decide)).trans ((hra8 .x10 (by decide)).trans ((hra7 .x10 (by decide)).trans ((hra6 .x10 (by decide)).trans ((hra5 .x10 (by decide)).trans ((hra4 .x10 (by decide)).trans hx10_a3))))))))
      ((hra11 .x11 (by decide)).trans ((hra10 .x11 (by decide)).trans ((hra9 .x11 (by decide)).trans ((hra8 .x11 (by decide)).trans ((hra7 .x11 (by decide)).trans hx11_a6)))))
      ((hra11 .x12 (by decide)).trans ((hra10 .x12 (by decide)).trans hx12_a9))
      h13_dref
      ((hra11 .x18 (by decide)).trans ((hra10 .x18 (by decide)).trans ((hra9 .x18 (by decide)).trans ((hra8 .x18 (by decide)).trans ((hra7 .x18 (by decide)).trans ((hra6 .x18 (by decide)).trans ((hra5 .x18 (by decide)).trans ((hra4 .x18 (by decide)).trans ((hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18 (by decide)).trans hx18)))))))))))
      ((hra11 .x9 (by decide)).trans ((hra10 .x9 (by decide)).trans ((hra9 .x9 (by decide)).trans ((hra8 .x9 (by decide)).trans ((hra7 .x9 (by decide)).trans ((hra6 .x9 (by decide)).trans ((hra5 .x9 (by decide)).trans ((hra4 .x9 (by decide)).trans ((hra3 .x9 (by decide)).trans ((hra2 .x9 (by decide)).trans ((hra1 .x9 (by decide)).trans hx9)))))))))))
      ((hra11 .x21 (by decide)).trans ((hra10 .x21 (by decide)).trans ((hra9 .x21 (by decide)).trans ((hra8 .x21 (by decide)).trans ((hra7 .x21 (by decide)).trans ((hra6 .x21 (by decide)).trans ((hra5 .x21 (by decide)).trans ((hra4 .x21 (by decide)).trans ((hra3 .x21 (by decide)).trans ((hra2 .x21 (by decide)).trans ((hra1 .x21 (by decide)).trans hx21)))))))))))
      ((hra11 .x22 (by decide)).trans ((hra10 .x22 (by decide)).trans ((hra9 .x22 (by decide)).trans ((hra8 .x22 (by decide)).trans ((hra7 .x22 (by decide)).trans ((hra6 .x22 (by decide)).trans ((hra5 .x22 (by decide)).trans ((hra4 .x22 (by decide)).trans ((hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans hx22)))))))))))
  have hcs_sdv : ∀ r, IsCalleeSaved r → r ≠ .x1 → sdv.getReg r = g0.getReg r := fun r hr h1 => by
    have hn : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregsdv r hr).trans ((hra11 r h1).trans ((hra10 r hn.2.2.2).trans ((hra9 r hn.2.2.1).trans ((hra8 r hn.2.2.1).trans ((hra7 r hn.2.2.1).trans ((hra6 r hn.2.1).trans ((hra5 r hn.2.1).trans ((hra4 r hn.2.1).trans ((hra3 r hn.1).trans ((hra2 r hn.1).trans (hra1 r hn.1)))))))))))
  have hmem_sdv : MemExcept g0 sdv (fun a =>
      (InRange a tb (tb + 13 * (8 * L)) ∨ InRange a (tb + 20 * (8 * L)) (tb + 26 * (8 * L))) ∨
      a = sb + 24 ∨ a = sb + 32 ∨ a = sb + 40 ∨ a = sb + 48 ∨ a = sb + 56 ∨
      InRange a (sb + 128) (sb + 236) ∨ a = sb + 248) :=
    (MemExcept.of_mem_eq hma11_g0 _).trans (hmemsdv.mono fun a ha => by
      rcases ha with h|h|h|h
      · exact Or.inl (Or.inl (by simp only [InRange] at h ⊢; omega))
      · exact Or.inl (Or.inl (by simp only [InRange] at h ⊢; omega))
      · simp only [SdivHdr, InRange] at h ⊢; omega
      · exact Or.inl (Or.inl (by simp only [InRange] at h ⊢; omega)))
  have hN_a11 : getS a11 (tb + 33 * (8 * L)) (2 * L) = N :=
    (getS_congr fun _ _ => by simp only [rdW, MachineState.getMem, hma11_g0]).trans hN_g0
  have hdref_a11 : getS a11 drefPtr L = dref :=
    (getS_congr fun _ _ => by simp only [rdW, MachineState.getMem, hma11_g0]).trans hdref_g0
  have hr_sdv_nn : 0 ≤ getS sdv (tb + 6 * (8 * L)) (L + 1) := hr_sdv.2.1 (by rw [hN_a11]; exact hN_nn)
  have hr_sdv_lt : getS sdv (tb + 6 * (8 * L)) (L + 1) < dref := by
    have h1 := hr_sdv.1; rw [hdref_a11] at h1; exact (abs_lt.mp h1).2
  have hq_sdv_eq : getS sdv (tb + 4 * (8 * L)) (2 * L) = q := by
    have hdiv : N = dref * getS sdv (tb + 4 * (8 * L)) (2 * L) + getS sdv (tb + 6 * (8 * L)) (L + 1) := by
      simpa only [hN_a11, hdref_a11] using hq_sdv
    change getS sdv (tb + 4 * (8 * L)) (2 * L) = N / dref
    rw [hdiv, Int.mul_add_ediv_left _ _ hdref_pos.ne', Int.ediv_eq_zero_of_lt hr_sdv_nn hr_sdv_lt, add_zero]
  have hr_sdv_eq : getS sdv (tb + 6 * (8 * L)) (L + 1) = r := by
    have hdiv : N = dref * getS sdv (tb + 4 * (8 * L)) (2 * L) + getS sdv (tb + 6 * (8 * L)) (L + 1) := by
      simpa only [hN_a11, hdref_a11] using hq_sdv
    change getS sdv (tb + 6 * (8 * L)) (L + 1) = N % dref
    rw [hdiv, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hr_sdv_nn hr_sdv_lt]
  -- 2. 2831..2839: bi_sub(tb[24], T_Q=4, *pPtr, L)
  obtain ⟨b1, rb1, hpcb1, hmb1, hx10_b1, hrb1⟩ := step_alu_ex (regions := regions) (s := sdv) (idx := 2831) (rd := .x10) (val := 24#64) (by omega) hpcsdv dec_2831 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  obtain ⟨b2, rb2, hpcb2, hmb2, hx10_b2, hrb2⟩ := step_alu_ex (regions := regions) (s := b1) (idx := 2832) (rd := .x10) (val := BitVec.ofNat 64 (24 * (8 * L))) (by omega) hpcb1 dec_2832 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_b1, (hrb1 .x18 (by decide)).trans ((hcs_sdv .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18), show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨b3, rb3, hpcb3, hmb3, hx10_b3, hrb3⟩ := step_alu_ex (regions := regions) (s := b2) (idx := 2833) (rd := .x10) (val := BitVec.ofNat 64 (tb + 24 * (8 * L))) (by omega) hpcb2 dec_2833 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb2 .x22 (by decide)).trans ((hrb1 .x22 (by decide)).trans ((hcs_sdv .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_b2, bv64_add]) (by decide)
  obtain ⟨b4, rb4, hpcb4, hmb4, hx11_b4, hrb4⟩ := step_alu_ex (regions := regions) (s := b3) (idx := 2834) (rd := .x11) (val := 4#64) (by omega) hpcb3 dec_2834 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  obtain ⟨b5, rb5, hpcb5, hmb5, hx11_b5, hrb5⟩ := step_alu_ex (regions := regions) (s := b4) (idx := 2835) (rd := .x11) (val := BitVec.ofNat 64 (4 * (8 * L))) (by omega) hpcb4 dec_2835 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_b4, (hrb4 .x18 (by decide)).trans ((hrb3 .x18 (by decide)).trans ((hrb2 .x18 (by decide)).trans ((hrb1 .x18 (by decide)).trans ((hcs_sdv .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)))), show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨b6, rb6, hpcb6, hmb6, hx11_b6, hrb6⟩ := step_alu_ex (regions := regions) (s := b5) (idx := 2836) (rd := .x11) (val := BitVec.ofNat 64 (tb + 4 * (8 * L))) (by omega) hpcb5 dec_2836 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb5 .x22 (by decide)).trans ((hrb4 .x22 (by decide)).trans ((hrb3 .x22 (by decide)).trans ((hrb2 .x22 (by decide)).trans ((hrb1 .x22 (by decide)).trans ((hcs_sdv .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22))))), hx11_b5, bv64_add]) (by decide)
  obtain ⟨b7, rb7, hpcb7, hmb7, hx12_b7, hrb7⟩ := step_ld_ex (regions := regions) (s := b6) (idx := 2837) (addr := sb + 448) (by omega) hpcb6 dec_2837
    (by rw [(hrb6 .x21 (by decide)).trans ((hrb5 .x21 (by decide)).trans ((hrb4 .x21 (by decide)).trans ((hrb3 .x21 (by decide)).trans ((hrb2 .x21 (by decide)).trans ((hrb1 .x21 (by decide)).trans ((hcs_sdv .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)))))), show (448 : BitVec 12) = BitVec.ofNat 12 448 from rfl, bv64_add_sext12_nat (off := 448) (by decide)]) h448r.1 h448r.2.1 h448r.2.2.2 (by decide)
  obtain ⟨b8, rb8, hpcb8, hmb8, hx13_b8, hrb8⟩ := step_alu_ex (regions := regions) (s := b7) (idx := 2838) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcb7 dec_2838 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb7 .x9 (by decide)).trans ((hrb6 .x9 (by decide)).trans ((hrb5 .x9 (by decide)).trans ((hrb4 .x9 (by decide)).trans ((hrb3 .x9 (by decide)).trans ((hrb2 .x9 (by decide)).trans ((hrb1 .x9 (by decide)).trans ((hcs_sdv .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨b9, rb9, hpcb9, hmb9, hx1_b9, hrb9⟩ := step_jal_ex (regions := regions) (s := b8) (idx := 2839) (target := lbl_bi_sub) (by omega) hpcb8 dec_2839 (pc_jal_bwd (off := 2086400) (by decide) (by decide) (by omega) (by decide)) (by decide)
  have hmb9_sdv : b9.mem = sdv.mem := hmb9.trans (hmb8.trans (hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1)))))))
  have h448_b9 : rdW b6 (sb + 448) = BitVec.ofNat 64 pPtr := by
    simp only [rdW, MachineState.getMem, hmb6, hmb5, hmb4, hmb3, hmb2, hmb1]
    change rdW sdv (sb + 448) = BitVec.ofNat 64 pPtr
    rw [hmem_sdv (sb + 448) (by omega) (by rcases htb_hdr with h|h <;> simp only [InRange] <;> omega), h448]
  obtain ⟨ssub, rsub, hpcssub, hregssub, hmemssub, hU_sub⟩ :=
    run_bi_sub (by simpa using htb_slot 24 1 (by decide)) (by simpa using (htb_slot 4 1 (by decide)).toRead) hp_buf
      (Or.inr (Or.inr (by omega))) (Or.inr (by rcases hp_tb with h|h <;> omega))
      (by omega) (by omega) hpcb9 hx1_b9
      ((hrb9 .x10 (by decide)).trans ((hrb8 .x10 (by decide)).trans ((hrb7 .x10 (by decide)).trans ((hrb6 .x10 (by decide)).trans ((hrb5 .x10 (by decide)).trans ((hrb4 .x10 (by decide)).trans hx10_b3))))))
      ((hrb9 .x11 (by decide)).trans ((hrb8 .x11 (by decide)).trans ((hrb7 .x11 (by decide)).trans hx11_b6)))
      ((hrb9 .x12 (by decide)).trans ((hrb8 .x12 (by decide)).trans (hx12_b7.trans h448_b9)))
      ((hrb9 .x13 (by decide)).trans hx13_b8)
  have hcs_sub : ∀ r, IsCalleeSaved r → r ≠ .x1 → ssub.getReg r = g0.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregssub r hn.1).trans ((hrb9 r h1).trans ((hrb8 r hn.2.2.2.2).trans ((hrb7 r hn.2.2.2.1).trans ((hrb6 r hn.2.2.1).trans ((hrb5 r hn.2.2.1).trans ((hrb4 r hn.2.2.1).trans ((hrb3 r hn.2.1).trans ((hrb2 r hn.2.1).trans ((hrb1 r hn.2.1).trans (hcs_sdv r hr h1))))))))))
  have hqp_val : getS ssub (tb + 24 * (8 * L)) L = q - P := by
    have hq_lo_eq : getS b9 (tb + 4 * (8 * L)) L % (2 ^ (64 * L) : Int) = q % (2 ^ (64 * L) : Int) := by
      have h1 := getU_emod_eq_getS_emod1 b9 (tb + 4 * (8 * L)) L
      have h2 : getU b9 (tb + 4 * (8 * L)) L = getU sdv (tb + 4 * (8 * L)) (2 * L) % 2 ^ (64 * L) := by
        rw [show getU b9 (tb + 4 * (8 * L)) L = getU sdv (tb + 4 * (8 * L)) L from
          getU_congr fun _ _ => by simp only [rdW, MachineState.getMem, hmb9_sdv]]
        rw [getU_split_double1 sdv (tb + 4 * (8 * L)) L, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (getU_lt sdv _ L)]
      have h3 := getU_emod_eq_getS_emod1 sdv (tb + 4 * (8 * L)) (2 * L)
      have hdvd : (2 ^ (64 * L) : Int) ∣ (2 ^ (64 * (2 * L)) : Int) := by
        rw [show 64 * (2 * L) = 64 * L + 64 * L by ring, pow_add]; exact dvd_mul_right _ _
      rw [← h1, h2, Int.natCast_emod]
      push_cast
      rw [Int.emod_emod]
      have h3' := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
        (Int.dvd_iff_emod_eq_zero.mp (dvd_trans hdvd (Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h3))))
      rw [h3', hq_sdv_eq]
    have hP_b9 : getS b9 pPtr L = P := (getS_congr fun l hl => by
      rw [show rdW b9 (pPtr + 8 * l) = rdW sdv (pPtr + 8 * l) by simp only [rdW, MachineState.getMem, hmb9_sdv],
          hmem_sdv (pPtr + 8 * l) (by omega) (by rcases hp_tb with h|h <;> rcases hp_sb with h2|h2 <;> simp only [InRange] <;> omega)]).trans hP_g0
    have hP_u : (getU b9 pPtr L : Int) % (2 ^ (64 * L) : Int) = P % (2 ^ (64 * L) : Int) := by
      rw [getU_emod_eq_getS_emod1, hP_b9]
    have hq_u : (getU b9 (tb + 4 * (8 * L)) L : Int) % (2 ^ (64 * L) : Int) = q % (2 ^ (64 * L) : Int) := by
      rw [getU_emod_eq_getS_emod1, hq_lo_eq]
    have hfit := abs_lt.mp hfit_q
    exact getS_eq_val_of_getU (by omega) (by omega) (by omega) (by
      have hmod1 : (getU ssub (tb + 24 * (8 * L)) L : Int) % (2 ^ (64 * L) : Int) =
          ((getU b9 (tb + 4 * (8 * L)) L : Int) - (getU b9 pPtr L : Int)) % (2 ^ (64 * L) : Int) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hU_sub
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
      rw [hmod1, Int.sub_emod, hq_u, hP_u, ← Int.sub_emod])
  -- 3. 2840..2848: bi_mul_s(tb[20], tb[24], *dmulPtr, L)
  obtain ⟨c1, rc1, hpcc1, hmc1, hx10_c1, hrc1⟩ := step_alu_ex (regions := regions) (s := ssub) (idx := 2840) (rd := .x10) (val := 20#64) (by omega) hpcssub dec_2840 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx10_c2, hrc2⟩ := step_alu_ex (regions := regions) (s := c1) (idx := 2841) (rd := .x10) (val := BitVec.ofNat 64 (20 * (8 * L))) (by omega) hpcc1 dec_2841 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_c1, (hrc1 .x18 (by decide)).trans ((hcs_sub .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18), show (20#64 : BitVec 64) = BitVec.ofNat 64 20 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx10_c3, hrc3⟩ := step_alu_ex (regions := regions) (s := c2) (idx := 2842) (rd := .x10) (val := BitVec.ofNat 64 (tb + 20 * (8 * L))) (by omega) hpcc2 dec_2842 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans ((hcs_sub .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_c2, bv64_add]) (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx11_c4, hrc4⟩ := step_alu_ex (regions := regions) (s := c3) (idx := 2843) (rd := .x11) (val := 24#64) (by omega) hpcc3 dec_2843 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  obtain ⟨c5, rc5, hpcc5, hmc5, hx11_c5, hrc5⟩ := step_alu_ex (regions := regions) (s := c4) (idx := 2844) (rd := .x11) (val := BitVec.ofNat 64 (24 * (8 * L))) (by omega) hpcc4 dec_2844 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_c4, (hrc4 .x18 (by decide)).trans ((hrc3 .x18 (by decide)).trans ((hrc2 .x18 (by decide)).trans ((hrc1 .x18 (by decide)).trans ((hcs_sub .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)))), show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨c6, rc6, hpcc6, hmc6, hx11_c6, hrc6⟩ := step_alu_ex (regions := regions) (s := c5) (idx := 2845) (rd := .x11) (val := BitVec.ofNat 64 (tb + 24 * (8 * L))) (by omega) hpcc5 dec_2845 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc5 .x22 (by decide)).trans ((hrc4 .x22 (by decide)).trans ((hrc3 .x22 (by decide)).trans ((hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans ((hcs_sub .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22))))), hx11_c5, bv64_add]) (by decide)
  obtain ⟨c7, rc7, hpcc7, hmc7, hx12_c7, hrc7⟩ := step_ld_ex (regions := regions) (s := c6) (idx := 2846) (addr := sb + 440) (by omega) hpcc6 dec_2846
    (by rw [(hrc6 .x21 (by decide)).trans ((hrc5 .x21 (by decide)).trans ((hrc4 .x21 (by decide)).trans ((hrc3 .x21 (by decide)).trans ((hrc2 .x21 (by decide)).trans ((hrc1 .x21 (by decide)).trans ((hcs_sub .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)))))), show (440 : BitVec 12) = BitVec.ofNat 12 440 from rfl, bv64_add_sext12_nat (off := 440) (by decide)]) h440r.1 h440r.2.1 h440r.2.2.2 (by decide)
  obtain ⟨c8, rc8, hpcc8, hmc8, hx13_c8, hrc8⟩ := step_alu_ex (regions := regions) (s := c7) (idx := 2847) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcc7 dec_2847 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc7 .x9 (by decide)).trans ((hrc6 .x9 (by decide)).trans ((hrc5 .x9 (by decide)).trans ((hrc4 .x9 (by decide)).trans ((hrc3 .x9 (by decide)).trans ((hrc2 .x9 (by decide)).trans ((hrc1 .x9 (by decide)).trans ((hcs_sub .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨c9, rc9, hpcc9, hmc9, hx1_c9, hrc9⟩ := step_jal_ex (regions := regions) (s := c8) (idx := 2848) (target := lbl_bi_mul_s) (by omega) hpcc8 dec_2848 (pc_jal_bwd (off := 2086836) (by decide) (by decide) (by omega) (by decide)) (by decide)
  have hmc9_sub : c9.mem = ssub.mem := hmc9.trans (hmc8.trans (hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1)))))))
  have h440_c9 : rdW c6 (sb + 440) = BitVec.ofNat 64 dmulPtr := by
    simp only [rdW, MachineState.getMem, hmc6, hmc5, hmc4, hmc3, hmc2, hmc1]
    change rdW ssub (sb + 440) = BitVec.ofNat 64 dmulPtr
    rw [hmemssub (sb + 440) (by omega) (by rcases htb_hdr with h|h <;> omega),
        show rdW b9 (sb + 440) = rdW sdv (sb + 440) by simp only [rdW, MachineState.getMem, hmb9_sdv],
        hmem_sdv (sb + 440) (by omega) (by rcases htb_hdr with h|h <;> simp only [InRange] <;> omega), h440]
  obtain ⟨sm1, rm1, hpcsm1, hregsm1, hmemsm1, hS_sm1⟩ :=
    run_bi_mul_s (regions := regions) (s := c9)
      (htb_slot 20 2 (by decide)) (by simpa using (htb_slot 24 1 (by decide)).toRead) hdmul_buf
      (by simpa using htb_slot 9 1 (by decide)) (by simpa using htb_slot 10 1 (by decide))
      hhdr.toHdrOk (by omega) (by omega) (by omega)
      (Or.inr (by omega)) (Or.inl (by omega))
      (hdmul_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
      (hdmul_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (hdmul_sb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      hpcc9 hx1_c9
      ((hrc9 .x10 (by decide)).trans ((hrc8 .x10 (by decide)).trans ((hrc7 .x10 (by decide)).trans ((hrc6 .x10 (by decide)).trans ((hrc5 .x10 (by decide)).trans ((hrc4 .x10 (by decide)).trans hx10_c3))))))
      ((hrc9 .x11 (by decide)).trans ((hrc8 .x11 (by decide)).trans ((hrc7 .x11 (by decide)).trans hx11_c6)))
      ((hrc9 .x12 (by decide)).trans ((hrc8 .x12 (by decide)).trans (hx12_c7.trans h440_c9)))
      ((hrc9 .x13 (by decide)).trans hx13_c8)
      ((hrc9 .x18 (by decide)).trans ((hrc8 .x18 (by decide)).trans ((hrc7 .x18 (by decide)).trans ((hrc6 .x18 (by decide)).trans ((hrc5 .x18 (by decide)).trans ((hrc4 .x18 (by decide)).trans ((hrc3 .x18 (by decide)).trans ((hrc2 .x18 (by decide)).trans ((hrc1 .x18 (by decide)).trans ((hcs_sub .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18))))))))))
      ((hrc9 .x21 (by decide)).trans ((hrc8 .x21 (by decide)).trans ((hrc7 .x21 (by decide)).trans ((hrc6 .x21 (by decide)).trans ((hrc5 .x21 (by decide)).trans ((hrc4 .x21 (by decide)).trans ((hrc3 .x21 (by decide)).trans ((hrc2 .x21 (by decide)).trans ((hrc1 .x21 (by decide)).trans ((hcs_sub .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21))))))))))
      ((hrc9 .x22 (by decide)).trans ((hrc8 .x22 (by decide)).trans ((hrc7 .x22 (by decide)).trans ((hrc6 .x22 (by decide)).trans ((hrc5 .x22 (by decide)).trans ((hrc4 .x22 (by decide)).trans ((hrc3 .x22 (by decide)).trans ((hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans ((hcs_sub .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22))))))))))
  have hcs_sm1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → sm1.getReg r = g0.getReg r := fun r hr h1 => by
    have hn : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregsm1 r hr).trans ((hrc9 r h1).trans ((hrc8 r hn.2.2.2).trans ((hrc7 r hn.2.2.1).trans ((hrc6 r hn.2.1).trans ((hrc5 r hn.2.1).trans ((hrc4 r hn.2.1).trans ((hrc3 r hn.1).trans ((hrc2 r hn.1).trans ((hrc1 r hn.1).trans (hcs_sub r hr h1))))))))))
  have hmem_g0_sm1 : MemExcept g0 sm1 (fun a =>
      (InRange a tb (tb + 13 * (8 * L)) ∨ InRange a (tb + 20 * (8 * L)) (tb + 26 * (8 * L))) ∨
      a = sb + 24 ∨ a = sb + 32 ∨ a = sb + 40 ∨ a = sb + 48 ∨ a = sb + 56 ∨
      InRange a (sb + 128) (sb + 236) ∨ a = sb + 248) :=
    hmem_sdv.trans ((MemExcept.of_mem_eq hmb9_sdv _).trans
      ((MemExcept.of_memOnlyIn hmemssub fun a h1 h2 => Or.inl (Or.inr ⟨by omega, by omega⟩)).trans
      ((MemExcept.of_mem_eq hmc9_sub _).trans (hmemsm1.mono fun a ha => by
        rcases ha with h|h|h
        · exact Or.inl (Or.inr (by simp only [InRange] at h ⊢; omega))
        · simp only [MulsHdr, InRange] at h ⊢; omega
        · exact Or.inl (Or.inl (by simp only [InRange] at h ⊢; omega))))))
  have hqm_val : getS sm1 (tb + 20 * (8 * L)) (2 * L) = (q - P) * dmul := by
    rw [hS_sm1,
        show getS c9 (tb + 24 * (8 * L)) L = q - P from (getS_congr fun _ _ => by simp only [rdW, MachineState.getMem, hmc9_sub]).trans hqp_val,
        show getS c9 dmulPtr L = dmul from (getS_congr fun l hl => by
          rw [show rdW c9 (dmulPtr + 8 * l) = rdW ssub (dmulPtr + 8 * l) by simp only [rdW, MachineState.getMem, hmc9_sub],
              hmemssub (dmulPtr + 8 * l) (by omega) (by rcases hdmul_tb with h|h <;> omega),
              show rdW b9 (dmulPtr + 8 * l) = rdW sdv (dmulPtr + 8 * l) by simp only [rdW, MachineState.getMem, hmb9_sdv],
              hmem_sdv (dmulPtr + 8 * l) (by omega) (by rcases hdmul_tb with h|h <;> rcases hdmul_sb with h2|h2 <;> simp only [InRange] <;> omega)]).trans hdmul_g0]
  have hr_sm1 : getS sm1 (tb + 6 * (8 * L)) L = r := by
    have hr_sdv_L : getS sdv (tb + 6 * (8 * L)) L = r := by
      have hsplit : getU sdv (tb + 6 * (8 * L)) (L + 1) =
          getU sdv (tb + 6 * (8 * L)) L + (rdW sdv (tb + 6 * (8 * L) + 8 * L)).toNat * 2 ^ (64 * L) := by
        simp only [getU, Finset.sum_range_succ]
      have h1 : (getU sdv (tb + 6 * (8 * L)) L : Int) % (2 ^ (64 * L) : Int) =
          (getU sdv (tb + 6 * (8 * L)) (L + 1) : Int) % (2 ^ (64 * L) : Int) := by
        rw [hsplit]; push_cast; rw [Int.add_mul_emod_self_right]
      have h2 := getU_emod_eq_getS_emod1 sdv (tb + 6 * (8 * L)) (L + 1)
      have hdvd : (2 ^ (64 * L) : Int) ∣ (2 ^ (64 * (L + 1)) : Int) := by
        rw [show 64 * (L + 1) = 64 * L + 64 by ring, pow_add]; exact dvd_mul_right _ _
      have h2' : (getU sdv (tb + 6 * (8 * L)) (L + 1) : Int) % (2 ^ (64 * L) : Int) =
          getS sdv (tb + 6 * (8 * L)) (L + 1) % (2 ^ (64 * L) : Int) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
          (Int.dvd_iff_emod_eq_zero.mp (dvd_trans hdvd (Int.dvd_iff_emod_eq_zero.mpr
            (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h2))))
      have hr_mod : (getU sdv (tb + 6 * (8 * L)) L : Int) % (2 ^ (64 * L) : Int) = r % (2 ^ (64 * L) : Int) := by
        rw [h1, h2', hr_sdv_eq]
      have hr_hi : r < 2 ^ (64 * L - 1) := lt_trans hr_lt hdref_lt
      exact getS_eq_val_of_getU (by omega) (by have : (0 : Int) < 2 ^ (64 * L - 1) := pow_pos (by norm_num) _; omega) hr_hi (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hr_mod)
    refine (getS_congr fun l hl => ?_).trans hr_sdv_L
    rw [hmemsm1 (tb + 6 * (8 * L) + 8 * l) (by omega) (by rcases htb_hdr with h|h <;> simp only [MulsHdr, InRange] <;> omega),
        show rdW c9 (tb + 6 * (8 * L) + 8 * l) = rdW ssub (tb + 6 * (8 * L) + 8 * l) by simp only [rdW, MachineState.getMem, hmc9_sub],
        hmemssub (tb + 6 * (8 * L) + 8 * l) (by omega) (by omega),
        show rdW b9 (tb + 6 * (8 * L) + 8 * l) = rdW sdv (tb + 6 * (8 * L) + 8 * l) by simp only [rdW, MachineState.getMem, hmb9_sdv]]
  have r_p1 :=
    (GuardedRunsLe.of_exact ((((((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9).thenDo ra10).thenDo ra11))
      |>.thenDo rsdv
      |>.thenDo (GuardedRunsLe.of_exact ((((((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7).thenDo rb8).thenDo rb9))
      |>.thenDo rsub
      |>.thenDo (GuardedRunsLe.of_exact ((((((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rc6).thenDo rc7).thenDo rc8).thenDo rc9))
      |>.thenDo rm1
  refine ⟨sm1, r_p1.mono (by rw [hL30]; omega) (by rw [hL30]; simp only [instructionCycles]; omega), hpcsm1, hcs_sm1, hmem_g0_sm1, hqm_val, hr_sm1⟩

end HermiteSVP.Gen
