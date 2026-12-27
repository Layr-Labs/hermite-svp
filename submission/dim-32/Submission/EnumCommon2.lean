import Submission.EnumBase
import Submission.BigIntOps2

/-!
# Shared `exact_rhs` Part 2 (`2849..2872 → ret`)

Split from `EnumCommon.lean` with ZERO dependency on `EnumCommon1.lean` so Part 1
and Part 2 compile 100% in parallel.
-/

set_option autoImplicit false

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

private theorem getU_emod_eq_getS_emod2 (s : State) (addr N : Nat) :
    (getU s addr N : Int) % (2 ^ (64 * N) : Int) =
      getS s addr N % (2 ^ (64 * N) : Int) := by
  unfold getS
  dsimp only
  split_ifs
  · rfl
  · push_cast; rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod]

set_option maxHeartbeats 1200000 in
/-- Second half of `exact_rhs` (`2849..2872 → ret`):
runs `bi_mul_s(tb[0], tb[6], *dmulPtr, L)`, `bi_cdiv_pos(tb[4], tb[0], *drefPtr, L)`,
`bi_add(tb[20], tb[20], tb[4], 2*L)`, restores `ra` from `sb+432`, and returns. -/
theorem erhs_part2 {regions : MemoryRegions}
    {L sb tb dmulPtr drefPtr ret : Nat}
    {N dref P dmul : Int}
    (hL30 : L = 30) (hret : 4096 + 4 * ret < 2 ^ 64)
    (htb : BufOk regions tb (47 * L) true)
    (hhdr : AepsHdrOk regions sb)
    (hdmul_buf : BufOk regions dmulPtr L false)
    (hdref_buf : BufOk regions drefPtr L false)
    (htb_hdr : tb + 47 * (8 * L) ≤ sb ∨ sb + 512 ≤ tb)
    (hdmul_tb : dmulPtr + 8 * L ≤ tb ∨ tb + 26 * (8 * L) ≤ dmulPtr)
    (hdmul_sb : dmulPtr + 8 * L ≤ sb ∨ sb + 512 ≤ dmulPtr)
    (hdref_tb : drefPtr + 8 * L ≤ tb ∨ tb + 26 * (8 * L) ≤ drefPtr)
    (hdref_sb : drefPtr + 8 * L ≤ sb ∨ sb + 512 ≤ drefPtr)
    (hdref_pos : 0 < dref)
    (hdmul_pos : 0 < dmul)
    (hfit_rm : N % dref * dmul < 2 ^ (64 * (2 * L) - 1) - 1)
    (hfit_res : |((N - P * dref) * dmul + dref - 1) / dref| < 2 ^ (64 * (2 * L) - 1))
    {sm1 : State}
    (hpcsm1 : sm1.pc = BitVec.ofNat 64 (4096 + 4 * 2849))
    (hx9 : sm1.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : sm1.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx21 : sm1.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : sm1.getReg .x22 = BitVec.ofNat 64 tb)
    (h312 : rdW sm1 (sb + 312) = BitVec.ofNat 64 drefPtr)
    (h432 : rdW sm1 (sb + 432) = BitVec.ofNat 64 (4096 + 4 * ret))
    (h440 : rdW sm1 (sb + 440) = BitVec.ofNat 64 dmulPtr)
    (hqm_val : getS sm1 (tb + 20 * (8 * L)) (2 * L) = (N / dref - P) * dmul)
    (hr_sm1 : getS sm1 (tb + 6 * (8 * L)) L = N % dref)
    (hdmul_sm1 : getS sm1 dmulPtr L = dmul)
    (hdref_sm1 : getS sm1 drefPtr L = dref) :
    ∃ sf : State,
      GuardedRunsLe regions sm1 sf
        (42 + (120 + 64 * L + L * (13 + 21 * L)) +
          (180 + 180 * L + 128 * L * (76 + 40 * L)) + (4 + 15 * (2 * L)))
        (42 + (120 + 64 * L + L * (13 + 21 * L)) +
          (180 + 180 * L + 128 * L * (76 + 40 * L)) + (4 + 15 * (2 * L))) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = sm1.getReg r) ∧
      MemExcept sm1 sf (fun a =>
        (InRange a tb (tb + 13 * (8 * L)) ∨ InRange a (tb + 20 * (8 * L)) (tb + 26 * (8 * L))) ∨
        a = sb + 24 ∨ a = sb + 32 ∨ a = sb + 40 ∨ a = sb + 48 ∨ a = sb + 56 ∨
        InRange a (sb + 128) (sb + 236) ∨ a = sb + 248) ∧
      getS sf (tb + 20 * (8 * L)) (2 * L) = ((N - P * dref) * dmul + dref - 1) / dref := by
  have hh_lt := hhdr.lt_pow64
  have htb_lt : tb + 47 * (8 * L) ≤ 2 ^ 64 := by
    have := htb.lt_pow64; rw [show 47 * (8 * L) = 8 * (47 * L) by ring]; exact this
  have hdmul_lt64 : dmulPtr + 8 * L ≤ 2 ^ 64 := by have := hdmul_buf.lt_pow64; omega
  have hdref_lt64 : drefPtr + 8 * L ≤ 2 ^ 64 := by have := hdref_buf.lt_pow64; omega
  have h312r := hhdr.slot (off := 39) (by decide)
  have h432r := hhdr.slot (off := 54) (by decide)
  have h440r := hhdr.slot (off := 55) (by decide)
  have htb_slot : ∀ slot w, slot + w ≤ 47 → BufOk regions (tb + slot * (8 * L)) (w * L) true := fun slot w hw => by
    have h := htb.sub (off := slot * L) (n := w * L) (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right L (by omega))
    rwa [show tb + 8 * (slot * L) = tb + slot * (8 * L) by ring] at h
  have hpr_buf : BufOk regions (tb + 6 * (8 * L)) (L + 1) true :=
    (htb.sub (off := 6 * L) (n := L + 1) (by omega)) |> fun h => by
      rwa [show tb + 8 * (6 * L) = tb + 6 * (8 * L) by ring] at h
  have hsc_buf : BufOk regions (tb + 11 * (8 * L)) (2 * L) true := htb_slot 11 2 (by decide)
  let q : Int := N / dref
  let r : Int := N % dref
  have hr_nn : 0 ≤ r := Int.emod_nonneg N hdref_pos.ne'
  -- 4. 2849..2855: bi_mul_s(tb[0], T_R=6, *dmulPtr, L)
  obtain ⟨m1, rm1', hpcm1, hmm1, hx10_m1, hrm1⟩ := step_alu_ex (regions := regions) (s := sm1) (idx := 2849) (rd := .x10) (val := BitVec.ofNat 64 tb) (by omega) hpcsm1 dec_2849 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx22, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨m2, rm2', hpcm2, hmm2, hx11_m2, hrm2⟩ := step_alu_ex (regions := regions) (s := m1) (idx := 2850) (rd := .x11) (val := 6#64) (by omega) hpcm1 dec_2850 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  obtain ⟨m3, rm3', hpcm3, hmm3, hx11_m3, hrm3⟩ := step_alu_ex (regions := regions) (s := m2) (idx := 2851) (rd := .x11) (val := BitVec.ofNat 64 (6 * (8 * L))) (by omega) hpcm2 dec_2851 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_m2, (hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans hx18), show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨m4, rm4', hpcm4, hmm4, hx11_m4, hrm4⟩ := step_alu_ex (regions := regions) (s := m3) (idx := 2852) (rd := .x11) (val := BitVec.ofNat 64 (tb + 6 * (8 * L))) (by omega) hpcm3 dec_2852 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans hx22)), hx11_m3, bv64_add]) (by decide)
  obtain ⟨m5, rm5', hpcm5, hmm5, hx12_m5, hrm5⟩ := step_ld_ex (regions := regions) (s := m4) (idx := 2853) (addr := sb + 440) (by omega) hpcm4 dec_2853
    (by rw [(hrm4 .x21 (by decide)).trans ((hrm3 .x21 (by decide)).trans ((hrm2 .x21 (by decide)).trans ((hrm1 .x21 (by decide)).trans hx21))), show (440 : BitVec 12) = BitVec.ofNat 12 440 from rfl, bv64_add_sext12_nat (off := 440) (by decide)]) h440r.1 h440r.2.1 h440r.2.2.2 (by decide)
  obtain ⟨m6, rm6', hpcm6, hmm6, hx13_m6, hrm6⟩ := step_alu_ex (regions := regions) (s := m5) (idx := 2854) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcm5 dec_2854 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm5 .x9 (by decide)).trans ((hrm4 .x9 (by decide)).trans ((hrm3 .x9 (by decide)).trans ((hrm2 .x9 (by decide)).trans ((hrm1 .x9 (by decide)).trans hx9)))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨m7, rm7', hpcm7, hmm7, hx1_m7, hrm7⟩ := step_jal_ex (regions := regions) (s := m6) (idx := 2855) (target := lbl_bi_mul_s) (by omega) hpcm6 dec_2855 (pc_jal_bwd (off := 2086808) (by decide) (by decide) (by omega) (by decide)) (by decide)
  have hmm7_sm1 : m7.mem = sm1.mem := hmm7.trans (hmm6.trans (hmm5.trans (hmm4.trans (hmm3.trans (hmm2.trans hmm1)))))
  have h440_m7 : rdW m4 (sb + 440) = BitVec.ofNat 64 dmulPtr := by
    simp only [rdW, MachineState.getMem, hmm4, hmm3, hmm2, hmm1]; exact h440
  obtain ⟨sm2, rm2_b, hpcsm2, hregsm2, hmemsm2, hS_sm2⟩ :=
    run_bi_mul_s (regions := regions) (s := m7)
      (htb_slot 0 2 (by decide)) (by simpa using (htb_slot 6 1 (by decide)).toRead) hdmul_buf
      (by simpa using htb_slot 9 1 (by decide)) (by simpa using htb_slot 10 1 (by decide))
      hhdr.toHdrOk (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inr (by omega))
      (hdmul_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
      (hdmul_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (hdmul_sb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      hpcm7 hx1_m7
      ((hrm7 .x10 (by decide)).trans ((hrm6 .x10 (by decide)).trans ((hrm5 .x10 (by decide)).trans ((hrm4 .x10 (by decide)).trans ((hrm3 .x10 (by decide)).trans ((hrm2 .x10 (by decide)).trans (by simpa using hx10_m1)))))))
      ((hrm7 .x11 (by decide)).trans ((hrm6 .x11 (by decide)).trans ((hrm5 .x11 (by decide)).trans hx11_m4)))
      ((hrm7 .x12 (by decide)).trans ((hrm6 .x12 (by decide)).trans (hx12_m5.trans h440_m7)))
      ((hrm7 .x13 (by decide)).trans hx13_m6)
      ((hrm7 .x18 (by decide)).trans ((hrm6 .x18 (by decide)).trans ((hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans hx18)))))))
      ((hrm7 .x21 (by decide)).trans ((hrm6 .x21 (by decide)).trans ((hrm5 .x21 (by decide)).trans ((hrm4 .x21 (by decide)).trans ((hrm3 .x21 (by decide)).trans ((hrm2 .x21 (by decide)).trans ((hrm1 .x21 (by decide)).trans hx21)))))))
      ((hrm7 .x22 (by decide)).trans ((hrm6 .x22 (by decide)).trans ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans hx22)))))))
  have hcs_sm2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → sm2.getReg r = sm1.getReg r := fun r hr h1 => by
    have hn : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregsm2 r hr).trans ((hrm7 r h1).trans ((hrm6 r hn.2.2.2).trans ((hrm5 r hn.2.2.1).trans ((hrm4 r hn.2.1).trans ((hrm3 r hn.2.1).trans ((hrm2 r hn.2.1).trans (hrm1 r hn.1)))))))
  -- 5. 2856..2861: bi_cdiv_pos(T_Q=4, tb[0], *drefPtr, L)
  obtain ⟨d1', rd1', hpcd1', hmd1', hx10_d1', hrd1'⟩ := step_alu_ex (regions := regions) (s := sm2) (idx := 2856) (rd := .x10) (val := 4#64) (by omega) hpcsm2 dec_2856 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  obtain ⟨d2', rd2', hpcd2', hmd2', hx10_d2', hrd2'⟩ := step_alu_ex (regions := regions) (s := d1') (idx := 2857) (rd := .x10) (val := BitVec.ofNat 64 (4 * (8 * L))) (by omega) hpcd1' dec_2857 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_d1', (hrd1' .x18 (by decide)).trans ((hcs_sm2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18), show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨d3', rd3', hpcd3', hmd3', hx10_d3', hrd3'⟩ := step_alu_ex (regions := regions) (s := d2') (idx := 2858) (rd := .x10) (val := BitVec.ofNat 64 (tb + 4 * (8 * L))) (by omega) hpcd2' dec_2858 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrd2' .x22 (by decide)).trans ((hrd1' .x22 (by decide)).trans ((hcs_sm2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_d2', bv64_add]) (by decide)
  obtain ⟨d4', rd4', hpcd4', hmd4', hx11_d4', hrd4'⟩ := step_alu_ex (regions := regions) (s := d3') (idx := 2859) (rd := .x11) (val := BitVec.ofNat 64 tb) (by omega) hpcd3' dec_2859 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrd3' .x22 (by decide)).trans ((hrd2' .x22 (by decide)).trans ((hrd1' .x22 (by decide)).trans ((hcs_sm2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨d5', rd5', hpcd5', hmd5', hx12_d5', hrd5'⟩ := step_ld_ex (regions := regions) (s := d4') (idx := 2860) (addr := sb + 312) (by omega) hpcd4' dec_2860
    (by rw [(hrd4' .x21 (by decide)).trans ((hrd3' .x21 (by decide)).trans ((hrd2' .x21 (by decide)).trans ((hrd1' .x21 (by decide)).trans ((hcs_sm2 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)))), show (312 : BitVec 12) = BitVec.ofNat 12 312 from rfl, bv64_add_sext12_nat (off := 312) (by decide)]) h312r.1 h312r.2.1 h312r.2.2.2 (by decide)
  obtain ⟨d6', rd6', hpcd6', hmd6', hx1_d6', hrd6'⟩ := step_jal_ex (regions := regions) (s := d5') (idx := 2861) (target := lbl_bi_cdiv_pos) (by omega) hpcd5' dec_2861 (pc_jal_bwd (off := 2087608) (by decide) (by decide) (by omega) (by decide)) (by decide)
  have hmd6_sm2 : d6'.mem = sm2.mem := hmd6'.trans (hmd5'.trans (hmd4'.trans (hmd3'.trans (hmd2'.trans hmd1'))))
  have h312_d6 : rdW d4' (sb + 312) = BitVec.ofNat 64 drefPtr := by
    simp only [rdW, MachineState.getMem, hmd4', hmd3', hmd2', hmd1']
    change rdW sm2 (sb + 312) = BitVec.ofNat 64 drefPtr
    rw [hmemsm2 (sb + 312) (by omega) (by rcases htb_hdr with h|h <;> simp only [InRange, MulsHdr] <;> omega),
        show rdW m7 (sb + 312) = rdW sm1 (sb + 312) by simp only [rdW, MachineState.getMem, hmm7_sm1], h312]
  have hr_m7 : getS m7 (tb + 6 * (8 * L)) L = r :=
    (getS_congr fun _ _ => by simp only [rdW, MachineState.getMem, hmm7_sm1]).trans hr_sm1
  have hdmul_m7 : getS m7 dmulPtr L = dmul :=
    (getS_congr fun _ _ => by simp only [rdW, MachineState.getMem, hmm7_sm1]).trans hdmul_sm1
  have hrm_sm2 : getS sm2 tb (2 * L) = r * dmul := by
    simpa only [Nat.zero_mul, Nat.add_zero] using (show getS sm2 (tb + 0 * (8 * L)) (2 * L) = r * dmul by
      rw [hS_sm2, hr_m7, hdmul_m7])
  have hdref_d6 : getS d6' drefPtr L = dref := by
    refine (getS_congr fun l hl => ?_).trans hdref_sm1
    rw [show rdW d6' (drefPtr + 8 * l) = rdW sm2 (drefPtr + 8 * l) by simp only [rdW, MachineState.getMem, hmd6_sm2],
        hmemsm2 (drefPtr + 8 * l) (by omega) (by rcases hdref_tb with h|h <;> rcases hdref_sb with h2|h2 <;> simp only [InRange, MulsHdr] <;> omega),
        show rdW m7 (drefPtr + 8 * l) = rdW sm1 (drefPtr + 8 * l) by simp only [rdW, MachineState.getMem, hmm7_sm1]]
  have hrm_d6 : getS d6' tb (2 * L) = r * dmul :=
    (getS_congr fun _ _ => by simp only [rdW, MachineState.getMem, hmd6_sm2]).trans hrm_sm2
  obtain ⟨scd, rcd, hpcscd, hregscd, hmemscd, hcd_lo, hcd_hi⟩ :=
    run_bi_cdiv_pos (regions := regions) (s := d6')
      (htb_slot 4 2 (by decide)) (by simpa using (htb_slot 0 2 (by decide)).toRead) hdref_buf hpr_buf hsc_buf
      hhdr.toHdrOk (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inr (by omega)) (hdref_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
      (Or.inr (by omega)) (hdref_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
      (hdref_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (hdref_sb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (by rw [hdref_d6]; exact hdref_pos)
      (by rw [hrm_d6]
          have hrm_nn : 0 ≤ r * dmul := mul_nonneg hr_nn hdmul_pos.le
          have hpow : (0 : Int) < 2 ^ (64 * (2 * L) - 1) := pow_pos (by norm_num) _
          linarith only [hrm_nn, hpow])
      (by rw [hrm_d6]; exact hfit_rm)
      hpcd6' hx1_d6'
      ((hrd6' .x10 (by decide)).trans ((hrd5' .x10 (by decide)).trans ((hrd4' .x10 (by decide)).trans hx10_d3')))
      ((hrd6' .x11 (by decide)).trans ((hrd5' .x11 (by decide)).trans (by simpa using hx11_d4')))
      ((hrd6' .x12 (by decide)).trans (hx12_d5'.trans h312_d6))
      ((hrd6' .x9 (by decide)).trans ((hrd5' .x9 (by decide)).trans ((hrd4' .x9 (by decide)).trans ((hrd3' .x9 (by decide)).trans ((hrd2' .x9 (by decide)).trans ((hrd1' .x9 (by decide)).trans ((hcs_sm2 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)))))))
      ((hrd6' .x18 (by decide)).trans ((hrd5' .x18 (by decide)).trans ((hrd4' .x18 (by decide)).trans ((hrd3' .x18 (by decide)).trans ((hrd2' .x18 (by decide)).trans ((hrd1' .x18 (by decide)).trans ((hcs_sm2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)))))))
      ((hrd6' .x21 (by decide)).trans ((hrd5' .x21 (by decide)).trans ((hrd4' .x21 (by decide)).trans ((hrd3' .x21 (by decide)).trans ((hrd2' .x21 (by decide)).trans ((hrd1' .x21 (by decide)).trans ((hcs_sm2 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)))))))
      ((hrd6' .x22 (by decide)).trans ((hrd5' .x22 (by decide)).trans ((hrd4' .x22 (by decide)).trans ((hrd3' .x22 (by decide)).trans ((hrd2' .x22 (by decide)).trans ((hrd1' .x22 (by decide)).trans ((hcs_sm2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)))))))
  have hS_cd : getS scd (tb + 4 * (8 * L)) (2 * L) = (r * dmul + dref - 1) / dref := by
    rw [hdref_d6, hrm_d6] at hcd_lo hcd_hi
    have hmod := Int.emod_add_mul_ediv (r * dmul + dref - 1) dref
    have h1 := Int.emod_nonneg (r * dmul + dref - 1) (by omega : dref ≠ 0)
    have h2 := Int.emod_lt_of_pos (r * dmul + dref - 1) hdref_pos
    nlinarith only [hcd_lo, hcd_hi, hmod, h1, h2, hdref_pos]
  have hcs_cd : ∀ r, IsCalleeSaved r → r ≠ .x1 → scd.getReg r = sm1.getReg r := fun r hr h1 => by
    have hn : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregscd r hr).trans ((hrd6' r h1).trans ((hrd5' r hn.2.2).trans ((hrd4' r hn.2.1).trans ((hrd3' r hn.1).trans ((hrd2' r hn.1).trans ((hrd1' r hn.1).trans (hcs_sm2 r hr h1)))))))
  -- 6. 2862..2870: bi_add(tb[20], tb[20], T_Q=4, 2*L)
  obtain ⟨e1, re1, hpce1, hme1, hx10_e1, hre1⟩ := step_alu_ex (regions := regions) (s := scd) (idx := 2862) (rd := .x10) (val := 20#64) (by omega) hpcscd dec_2862 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx10_e2, hre2⟩ := step_alu_ex (regions := regions) (s := e1) (idx := 2863) (rd := .x10) (val := BitVec.ofNat 64 (20 * (8 * L))) (by omega) hpce1 dec_2863 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_e1, (hre1 .x18 (by decide)).trans ((hcs_cd .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18), show (20#64 : BitVec 64) = BitVec.ofNat 64 20 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨e3, re3, hpce3, hme3, hx10_e3, hre3⟩ := step_alu_ex (regions := regions) (s := e2) (idx := 2864) (rd := .x10) (val := BitVec.ofNat 64 (tb + 20 * (8 * L))) (by omega) hpce2 dec_2864 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre2 .x22 (by decide)).trans ((hre1 .x22 (by decide)).trans ((hcs_cd .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_e2, bv64_add]) (by decide)
  obtain ⟨e4, re4, hpce4, hme4, hx11_e4, hre4⟩ := step_alu_ex (regions := regions) (s := e3) (idx := 2865) (rd := .x11) (val := BitVec.ofNat 64 (tb + 20 * (8 * L))) (by omega) hpce3 dec_2865 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_e3, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨e5, re5, hpce5, hme5, hx12_e5, hre5⟩ := step_alu_ex (regions := regions) (s := e4) (idx := 2866) (rd := .x12) (val := 4#64) (by omega) hpce4 dec_2866 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  obtain ⟨e6, re6, hpce6, hme6, hx12_e6, hre6⟩ := step_alu_ex (regions := regions) (s := e5) (idx := 2867) (rd := .x12) (val := BitVec.ofNat 64 (4 * (8 * L))) (by omega) hpce5 dec_2867 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_e5, (hre5 .x18 (by decide)).trans ((hre4 .x18 (by decide)).trans ((hre3 .x18 (by decide)).trans ((hre2 .x18 (by decide)).trans ((hre1 .x18 (by decide)).trans ((hcs_cd .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18))))), show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨e7, re7, hpce7, hme7, hx12_e7, hre7⟩ := step_alu_ex (regions := regions) (s := e6) (idx := 2868) (rd := .x12) (val := BitVec.ofNat 64 (tb + 4 * (8 * L))) (by omega) hpce6 dec_2868 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre6 .x22 (by decide)).trans ((hre5 .x22 (by decide)).trans ((hre4 .x22 (by decide)).trans ((hre3 .x22 (by decide)).trans ((hre2 .x22 (by decide)).trans ((hre1 .x22 (by decide)).trans ((hcs_cd .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)))))), hx12_e6, bv64_add]) (by decide)
  obtain ⟨e8, re8, hpce8, hme8, hx13_e8, hre8⟩ := step_alu_ex (regions := regions) (s := e7) (idx := 2869) (rd := .x13) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpce7 dec_2869 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre7 .x9 (by decide)).trans ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hcs_cd .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))))))), hL30]; exact congrArg (fun v => (e7.setReg .x13 v).setPC (e7.pc + 4)) (by decide)) (by decide)
  obtain ⟨e9, re9, hpce9, hme9, hx1_e9, hre9⟩ := step_jal_ex (regions := regions) (s := e8) (idx := 2870) (target := lbl_bi_add) (by omega) hpce8 dec_2870 (pc_jal_bwd (off := 2086204) (by decide) (by decide) (by omega) (by decide)) (by decide)
  have hme9_scd : e9.mem = scd.mem := hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))))))
  obtain ⟨sadd, radd, hpcsadd, hregsadd, hmemsadd, hU_add⟩ :=
    run_bi_add (regions := regions) (s := e9)
      (htb_slot 20 2 (by decide)) (htb_slot 20 2 (by decide)).toRead (htb_slot 4 2 (by decide)).toRead
      (Or.inl rfl) (Or.inr (Or.inr (by omega))) (by omega) (by omega) hpce9 hx1_e9
      ((hre9 .x10 (by decide)).trans ((hre8 .x10 (by decide)).trans ((hre7 .x10 (by decide)).trans ((hre6 .x10 (by decide)).trans ((hre5 .x10 (by decide)).trans ((hre4 .x10 (by decide)).trans hx10_e3))))))
      ((hre9 .x11 (by decide)).trans ((hre8 .x11 (by decide)).trans ((hre7 .x11 (by decide)).trans ((hre6 .x11 (by decide)).trans ((hre5 .x11 (by decide)).trans hx11_e4)))))
      ((hre9 .x12 (by decide)).trans ((hre8 .x12 (by decide)).trans hx12_e7))
      ((hre9 .x13 (by decide)).trans hx13_e8)
  have hcs_add : ∀ r, IsCalleeSaved r → r ≠ .x1 → sadd.getReg r = sm1.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregsadd r hn.1).trans ((hre9 r h1).trans ((hre8 r hn.2.2.2.2).trans ((hre7 r hn.2.2.2.1).trans ((hre6 r hn.2.2.2.1).trans ((hre5 r hn.2.2.2.1).trans ((hre4 r hn.2.2.1).trans ((hre3 r hn.2.1).trans ((hre2 r hn.2.1).trans ((hre1 r hn.2.1).trans (hcs_cd r hr h1))))))))))
  -- 7. 2871..2872: restore ra from sb+432 and return
  have hmem_sm1_add : MemExcept sm1 sadd (fun a =>
      (InRange a tb (tb + 13 * (8 * L)) ∨ InRange a (tb + 20 * (8 * L)) (tb + 26 * (8 * L))) ∨
      a = sb + 24 ∨ a = sb + 32 ∨ a = sb + 40 ∨ a = sb + 48 ∨ a = sb + 56 ∨
      InRange a (sb + 128) (sb + 236) ∨ a = sb + 248) :=
    (MemExcept.of_mem_eq hmm7_sm1 _).trans ((hmemsm2.mono fun a ha => by
      rcases ha with h|h|h
      · exact Or.inl (Or.inl ⟨by have := h.1; omega, by have := h.2; omega⟩)
      · rcases h with rfl|rfl|h|rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by have := h.2; omega⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
      · exact Or.inl (Or.inl ⟨by have := h.1; omega, by have := h.2; omega⟩)).trans
      ((MemExcept.of_mem_eq hmd6_sm2 _).trans ((hmemscd.mono fun a ha => by
        rcases ha with h|h|h|h|h|h
        · exact Or.inl (Or.inl ⟨by have := h.1; omega, by have := h.2; omega⟩)
        · exact Or.inl (Or.inl ⟨by have := h.1; omega, by have := h.2; omega⟩)
        · rcases h with rfl|rfl|h
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by have := h.2; omega⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
        · exact Or.inl (Or.inl ⟨by have := h.1; omega, by have := h.2; omega⟩)).trans
      ((MemExcept.of_mem_eq hme9_scd _).trans (MemExcept.of_memOnlyIn hmemsadd fun a h1 h2 => Or.inl (Or.inr ⟨by omega, by omega⟩))))))
  have h432_add : rdW sadd (sb + 432) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hmem_sm1_add (sb + 432) (by omega) (by rcases htb_hdr with h|h <;> simp only [InRange] <;> omega), h432]
  obtain ⟨z1, rz1, hpcz1, hmz1, hx1_z1, hrz1⟩ := step_ld_ex (regions := regions) (s := sadd) (idx := 2871) (addr := sb + 432) (by omega) hpcsadd dec_2871
    (by rw [(hcs_add .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21, show (432 : BitVec 12) = BitVec.ofNat 12 432 from rfl, bv64_add_sext12_nat (off := 432) (by decide)]) h432r.1 h432r.2.1 h432r.2.2.2 (by decide)
  obtain ⟨sf, rz2, hpcsf, hmz2, hrz2⟩ := step_ret_ex (regions := regions) (s := z1) (idx := 2872) (target := ret) (by omega) hpcz1 dec_2872 (hx1_z1.trans h432_add) hret
  have hmsf_add : sf.mem = sadd.mem := hmz2.trans hmz1
  have r_p2 :=
    (GuardedRunsLe.of_exact ((((((rm1'.thenDo rm2').thenDo rm3').thenDo rm4').thenDo rm5').thenDo rm6').thenDo rm7'))
      |>.thenDo rm2_b
      |>.thenDo (GuardedRunsLe.of_exact (((((rd1'.thenDo rd2').thenDo rd3').thenDo rd4').thenDo rd5').thenDo rd6'))
      |>.thenDo rcd
      |>.thenDo (GuardedRunsLe.of_exact ((((((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo re8).thenDo re9))
      |>.thenDo radd
      |>.thenDo (GuardedRunsLe.of_exact (rz1.thenDo rz2))
  have hS_add : getS sadd (tb + 20 * (8 * L)) (2 * L) = ((N - P * dref) * dmul + dref - 1) / dref := by
    have h20 : getS e9 (tb + 20 * (8 * L)) (2 * L) = (q - P) * dmul :=
      (getS_congr fun _ _ => by simp only [rdW, MachineState.getMem, hme9_scd]).trans
      ((getS_congr fun l hl => hmemscd _ (by omega) (by rcases htb_hdr with h|h <;> simp only [CdivMod, SdivHdr, InRange] <;> omega)).trans
      ((getS_congr fun _ _ => by simp only [rdW, MachineState.getMem, hmd6_sm2]).trans
      ((getS_congr fun l hl => hmemsm2 _ (by omega) (by rcases htb_hdr with h|h <;> simp only [MulsHdr, InRange] <;> omega)).trans
      ((getS_congr fun _ _ => by simp only [rdW, MachineState.getMem, hmm7_sm1]).trans hqm_val))))
    have h4 : getS e9 (tb + 4 * (8 * L)) (2 * L) = (r * dmul + dref - 1) / dref :=
      (getS_congr fun _ _ => by simp only [rdW, MachineState.getMem, hme9_scd]).trans hS_cd
    have h20_u : (getU e9 (tb + 20 * (8 * L)) (2 * L) : Int) % (2 ^ (64 * (2 * L)) : Int) =
        ((q - P) * dmul) % (2 ^ (64 * (2 * L)) : Int) := by
      rw [getU_emod_eq_getS_emod2, h20]
    have h4_u : (getU e9 (tb + 4 * (8 * L)) (2 * L) : Int) % (2 ^ (64 * (2 * L)) : Int) =
        ((r * dmul + dref - 1) / dref) % (2 ^ (64 * (2 * L)) : Int) := by
      rw [getU_emod_eq_getS_emod2, h4]
    have hfit := abs_lt.mp hfit_res
    refine getS_eq_val_of_getU (by omega) hfit.1.le hfit.2 ?_
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
    rw [hU_add, Int.natCast_emod]
    push_cast
    rw [Int.emod_emod, Int.add_emod, h20_u, h4_u, ← Int.add_emod, exact_rhs_id hdref_pos]
  refine ⟨sf, r_p2.mono (by omega) (by simp only [instructionCycles]; omega), hpcsf,
    fun r hr h1 => (hrz2 r).trans ((hrz1 r h1).trans (hcs_add r hr h1)),
    hmem_sm1_add.trans (MemExcept.of_mem_eq hmsf_add _),
    by rw [show getS sf (tb + 20 * (8 * L)) (2 * L) = getS sadd (tb + 20 * (8 * L)) (2 * L) from
             getS_congr fun _ _ => by simp only [rdW, MachineState.getMem, hmsf_add], hS_add]⟩

end HermiteSVP.Gen
