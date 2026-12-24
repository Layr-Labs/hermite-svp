import Submission.PrimalEnumCore

set_option autoImplicit false

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-! ## 6. `pe_try` (`1568..1743`, split into `part1` `1568..1651` and `part2` `1652..1743`) -/

/-- `pe_try_part1` (`1568..1651`): computes `num = d_{j+1}*x[j] + sj`, stores `num^2` (`2*L`)
in `tb[22]`, and loads `d_j` (`L`) into `tb[44]`. -/
theorem pe_try_part1 {regions : MemoryRegions} {bBase mBase eBase k L sb tb a c j : Nat}
    {B : Fin k → Fin k → Int} {x : Nat → Int}
    (ctx : PrimalEnumCtx regions bBase mBase eBase k L sb tb a c B)
    (hj_lo : a ≤ j) (hj_hi : j < c)
    (hfit_sj : ∀ m, j + 1 ≤ m → m ≤ c → |peSjSum B x j (j + 1) m| < (2 ^ (64 * L - 1) : Int))
    (hfit_term : ∀ m, j + 1 ≤ m → m < c → |minorB (gramMat B) j m j * x m| < (2 ^ (64 * L - 1) : Int))
    (hfit_dx : |bD (gramMat B) (j + 1) * x j| < (2 ^ (64 * L - 1) : Int))
    (hfit_num : |bD (gramMat B) (j + 1) * x j + peSjSum B x j (j + 1) c| < (2 ^ (64 * L - 1) : Int))
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1568))
    (hinv : PrimalEnumInv ctx s)
    (h408 : rdW s (sb + 408) = BitVec.ofNat 64 j)
    (hx : ∀ m, j ≤ m → m < c → peReadE s eBase k L 0 m = x m) :
    let num : Int := bD (gramMat B) (j + 1) * x j + peSjSum B x j (j + 1) c
    ∃ sf : State,
      GuardedRunsLe regions s sf (120 + (c - (j + 1)) * cPeSjStep L + (120 + 64 * L + L * (13 + 21 * L)) * 2 + (4 + 15 * L) + 2 * (3 + 8 * L))
        (120 + (c - (j + 1)) * cPeSjStep L + (120 + 64 * L + L * (13 + 21 * L)) * 2 + (4 + 15 * L) + 2 * (3 + 8 * L)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1652) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (PrimalEnumLoopMod eBase k L sb tb) ∧
      (∀ u, u < k → peReadE sf eBase k L 0 u = peReadE s eBase k L 0 u) ∧
      (∀ u, u < k → peReadE sf eBase k L 1 u = peReadE s eBase k L 1 u) ∧
      (∀ u, u < k → peReadE sf eBase k L 3 u = peReadE s eBase k L 3 u) ∧
      (∀ u, u ≤ k → peReadE sf eBase k L 4 u = peReadE s eBase k L 4 u) ∧
      getS sf (tb + 28 * (8 * L)) L = getS s (tb + 28 * (8 * L)) L ∧
      getS sf (tb + 28 * (8 * L)) (2 * L) = getS s (tb + 28 * (8 * L)) (2 * L) ∧
      getS sf (tb + 16 * (8 * L)) L = getS s (tb + 16 * (8 * L)) L ∧
      rdW sf (sb + 408) = BitVec.ofNat 64 j ∧
      getS sf (tb + 22 * (8 * L)) (2 * L) = num * num ∧
      getS sf (tb + 44 * (8 * L)) L = bD (gramMat B) j := by
  intro num
  have hjk : j < k := lt_of_lt_of_le hj_hi ctx.hck
  have hL30 := ctx.hL30; have hk33 := ctx.hk33; have hdet := ctx.hdet
  have hh_lt := ctx.hhdr.lt_pow64
  have htb_lt : tb + 47 * (8 * L) ≤ 2 ^ 64 := by have := ctx.htb.lt_pow64; nlinarith
  have hm_lt : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by have := ctx.hm.lt_pow64; nlinarith
  have he_lt : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by have := ctx.he.lt_pow64; nlinarith
  have h408r := ctx.hhdr.slot (off := 51) (by decide)
  have h424w := ctx.hhdr.slot (off := 53) (by decide)
  -- 1568..1572: bi_zero(tb[19], L)
  obtain ⟨z1, rz1, hpcz1, hmz1, hx10_z1, hrz1⟩ := step_alu_ex (regions := regions) (s := s) (idx := 1568) (rd := .x10) (val := 19#64) (by omega) hpc dec_1568 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨z2, rz2, hpcz2, hmz2, hx10_z2, hrz2⟩ := step_alu_ex (regions := regions) (s := z1) (idx := 1569) (rd := .x10) (val := BitVec.ofNat 64 19 * BitVec.ofNat 64 (8 * L)) (by omega) hpcz1 dec_1569 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_z1, (hrz1 .x18 (by decide)).trans hinv.2.2.1]) (by decide)
  obtain ⟨z3, rz3, hpcz3, hmz3, hx10_z3, hrz3⟩ := step_alu_ex (regions := regions) (s := z2) (idx := 1570) (rd := .x10) (val := BitVec.ofNat 64 (tb + 19 * (8 * L))) (by omega) hpcz2 dec_1570 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrz2 .x22 (by decide)).trans ((hrz1 .x22 (by decide)).trans hinv.2.2.2.2.2.1), hx10_z2, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨z4, rz4, hpcz4, hmz4, hx11_z4, hrz4⟩ := step_alu_ex (regions := regions) (s := z3) (idx := 1571) (rd := .x11) (val := BitVec.ofNat 64 L) (by omega) hpcz3 dec_1571 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrz3 .x9 (by decide)).trans ((hrz2 .x9 (by decide)).trans ((hrz1 .x9 (by decide)).trans hinv.2.1)), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨z5, rz5, hpcz5, hmz5, hx1_z5, hrz5⟩ := step_jal_ex (regions := regions) (s := z4) (idx := 1572) (target := lbl_bi_zero) (by omega) hpcz4 dec_1572 (pc_jal_bwd (off := 2091228) (by decide) (by decide) (by omega) (by simp [lbl_bi_zero])) (by decide)
  obtain ⟨bz, rbz, hpcz, hregbz, hmembz, hUbz⟩ :=
    run_bi_zero (pe_slot_buf1 ctx.htb (slot := 19) (by omega)) (by omega) (by omega) hpcz5 hx1_z5
      ((hrz5 .x10 (by decide)).trans ((hrz4 .x10 (by decide)).trans hx10_z3))
      ((hrz5 .x11 (by decide)).trans hx11_z4)
  have hcs_bz : ∀ r, IsCalleeSaved r → r ≠ .x1 → bz.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregbz r hn.1).trans ((hrz5 r h1).trans ((hrz4 r hn.2.2).trans ((hrz3 r hn.2.1).trans ((hrz2 r hn.2.1).trans ((hrz1 r hn.2.1).trans rfl)))))
  have hmem_bz_s : MemExcept s bz (PrimalEnumTmpMod L sb tb) :=
    (MemExcept.of_mem_eq (hmz5.trans (hmz4.trans (hmz3.trans (hmz2.trans hmz1)))) _).trans
      (MemExcept.of_memOnlyIn hmembz fun _ h1 h2 => pe_tb_tmpMod0 ctx.htb_hdr (by omega) (by omega) (by simp only [InRange]; omega))
  have hinv_bz := peInv_preserve_tmp ctx hinv hcs_bz hmem_bz_s
  have h408_bz : rdW bz (sb + 408) = BitVec.ofNat 64 j := by
    rw [hmembz.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
        pe_rdW_of_mem_eq (s1 := z5) (s2 := s) (by simp [hmz5, hmz4, hmz3, hmz2, hmz1]), h408]
  -- 1573..1575: sb[424] := j + 1
  obtain ⟨w1, rw1, hpcw1, hmw1, hx5_w1, hrw1⟩ := step_ld_ex (regions := regions) (s := bz) (idx := 1573) (addr := sb + 408) (by omega) hpcz dec_1573 (by rw [hinv_bz.2.2.2.2.1, show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
  obtain ⟨w2, rw2, hpcw2, hmw2, hx5_w2, hrw2⟩ := step_alu_ex (regions := regions) (s := w1) (idx := 1574) (rd := .x5) (val := BitVec.ofNat 64 (j + 1)) (by omega) hpcw1 dec_1574 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_w1, h408_bz, bv64_add_one (by omega)]) (by decide)
  obtain ⟨w3, rw3, hpcw3, hwrw3, hfrw3, hrw3⟩ := step_sd_ex (regions := regions) (s := w2) (idx := 1575) (addr := sb + 424) (by omega) hpcw2 dec_1575 (by rw [(hrw2 .x21 (by decide)).trans ((hrw1 .x21 (by decide)).trans hinv_bz.2.2.2.2.1), show (424 : BitVec 12) = BitVec.ofNat 12 424 from rfl, bv64_add_sext12_nat (off := 424) (by decide)]) h424w.1 h424w.2.1 h424w.2.2.1
  have hcs_w3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → w3.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrw3 r).trans ((hrw2 r hn).trans ((hrw1 r hn).trans (hcs_bz r hr h1)))
  have hmem_w3_s : MemExcept s w3 (PrimalEnumTmpMod L sb tb) :=
    hmem_bz_s.trans (fun addr ha hnot => by
      rw [hfrw3 addr ha (fun h => hnot ⟨Or.inr (by simp [EnumHdr, h]), by omega, by rcases ctx.htb_hdr with h1|h1 <;> (simp only [InRange]; omega)⟩)]
      simp [rdW, MachineState.getMem, hmw2, hmw1])
  have hinv_w3 := peInv_preserve_tmp ctx hinv hcs_w3 hmem_w3_s
  have h408_w3 : rdW w3 (sb + 408) = BitVec.ofNat 64 j := by
    rw [hfrw3 (sb + 408) (by omega) (by omega)]; simp [rdW, MachineState.getMem, hmw2, hmw1]; exact h408_bz
  have hsj0_w3 : getS w3 (tb + 19 * (8 * L)) L = 0 := by
    have hu : getU w3 (tb + 19 * (8 * L)) L = 0 :=
      (getU_congr fun l hl => by
        rw [hfrw3 _ (by omega) (ctx.htb_hdr.elim (fun h => by omega) (fun h => by omega))]
        simp [rdW, MachineState.getMem, hmw2, hmw1]).trans hUbz
    unfold getS; dsimp only; rw [hu]; simp
  -- 1576..1602: pe_sj_loop_2
  obtain ⟨sj, rsj, hpcsj, hcssj, hmemsj, hsj_val⟩ :=
    pe_sj_loop_2 ctx hj_hi (j + 1) le_rfl (by omega) x 0
      (fun m hm1 hm2 => by simpa only [zero_add] using hfit_sj m hm1 hm2)
      w3 hpcw3 hinv_w3 h408_w3 (by rw [hwrw3, hx5_w2]) hsj0_w3
      (fun m hm1 hm2 => by
        have hge := eAddr_ge eBase k L 0 m; have hle := eAddr_le_end (eBase := eBase) (L := L) (bank := 0) (Or.inl ⟨by decide, lt_of_lt_of_le hm2 ctx.hck⟩)
        rw [show peReadE w3 eBase k L 0 m = peReadE s eBase k L 0 m from getS_congr fun l hl => by
          rw [hfrw3 _ (by omega) (ctx.he_hdr.elim (fun h1 => by omega) (fun h1 => by omega)),
              pe_rdW_of_mem_eq (s1 := w2) (s2 := bz) (by simp [hmw2, hmw1]),
              hmembz.rdW_eq (by omega) (ctx.he_tb.elim (fun h1 => Or.inl (by omega)) (fun h1 => Or.inr (by omega))),
              pe_rdW_of_mem_eq (s1 := z5) (s2 := s) (by simp [hmz5, hmz4, hmz3, hmz2, hmz1])]]
        exact hx m (by omega) hm2)
      hfit_term
  have hsj_eq : getS sj (tb + 19 * (8 * L)) L = peSjSum B x j (j + 1) c := by simpa only [zero_add] using hsj_val
  have hcs_sj : ∀ r, IsCalleeSaved r → r ≠ .x1 → sj.getReg r = s.getReg r := fun r hr h1 => (hcssj r hr h1).trans (hcs_w3 r hr h1)
  have hmem_sj_s : MemExcept s sj (PrimalEnumTmpMod L sb tb) :=
    hmem_w3_s.trans (hmemsj.mono fun addr ha => by
      rcases ha with h|h|h|h|h
      · exact pe_tb_tmpMod0 ctx.htb_hdr (by simp only [InRange] at h; omega) (by simp only [InRange] at h; omega) (by simp only [InRange] at h ⊢; omega)
      · exact pe_tb_tmpMod0 ctx.htb_hdr (by simp only [InRange] at h; omega) (by simp only [InRange] at h; omega) (by simp only [InRange] at h ⊢; omega)
      · exact pe_tb_tmpMod0 ctx.htb_hdr (by simp only [InRange] at h; omega) (by simp only [InRange] at h; omega) (by simp only [InRange] at h ⊢; omega)
      · exact ⟨Or.inr (pe_mulsHdr_enumHdr h), by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega, by rcases ctx.htb_hdr with h1|h1 <;> (have ⟨_, _⟩ := pe_mulsHdr_bounds h; simp only [InRange]; omega)⟩
      · exact ⟨Or.inr (by simp [EnumHdr, h]), by omega, by rcases ctx.htb_hdr with h1|h1 <;> (simp only [InRange]; omega)⟩)
  have hinv_sj := peInv_preserve_tmp ctx hinv hcs_sj hmem_sj_s
  have h408_sj : rdW sj (sb + 408) = BitVec.ofNat 64 j :=
    (hmemsj (sb + 408) (by omega) (by rintro (h|h|h|h|h) <;> [exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); (have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega); omega])).trans h408_w3
  -- 1603..1615: tb[0] := M[j][j] * x[j]
  have htri_j_le := triAddr_le_end (mBase := mBase) (L := L) hjk le_rfl
  have htri_j_ge := triAddr_ge mBase L j j
  have he0_le := eAddr_le_end (eBase := eBase) (L := L) (bank := 0) (Or.inl ⟨by decide, hjk⟩)
  have he0_ge := eAddr_ge eBase k L 0 j
  obtain ⟨m1, rm1, hpcm1, hmm1, hx5_m1, hrm1⟩ := step_ld_ex (regions := regions) (s := sj) (idx := 1603) (addr := sb + 408) (by omega) hpcsj dec_1603 (by rw [hinv_sj.2.2.2.2.1, show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
  obtain ⟨m2, rm2, hpcm2, hmm2, hx28_m2, hrm2⟩ := step_alu_ex (regions := regions) (s := m1) (idx := 1604) (rd := .x28) (val := BitVec.ofNat 64 j + 1#64) (by omega) hpcm1 dec_1604 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_m1, h408_sj]; rfl) (by decide)
  obtain ⟨m3, rm3, hpcm3, hmm3, hx28_m3, hrm3⟩ := step_alu_ex (regions := regions) (s := m2) (idx := 1605) (rd := .x28) (val := BitVec.ofNat 64 j * (BitVec.ofNat 64 j + 1#64)) (by omega) hpcm2 dec_1605 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm2 .x5 (by decide)).trans (hx5_m1.trans h408_sj), hx28_m2]) (by decide)
  obtain ⟨m4, rm4, hpcm4, hmm4, hx28_m4, hrm4⟩ := step_alu_ex (regions := regions) (s := m3) (idx := 1606) (rd := .x28) (val := BitVec.ofNat 64 (j * (j + 1) / 2)) (by omega) hpcm3 dec_1606 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m3]; rw [show BitVec.toNat (1 : BitVec 6) = 1 by decide]; congr 2; exact pe_bv64_tri_idx (m := j) (by omega)) (by decide)
  obtain ⟨m5, rm5, hpcm5, hmm5, hx28_m5, hrm5⟩ := step_alu_ex (regions := regions) (s := m4) (idx := 1607) (rd := .x28) (val := BitVec.ofNat 64 (j * (j + 1) / 2) + BitVec.ofNat 64 j) (by omega) hpcm4 dec_1607 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m4, (hrm4 .x5 (by decide)).trans ((hrm3 .x5 (by decide)).trans ((hrm2 .x5 (by decide)).trans (hx5_m1.trans h408_sj)))]) (by decide)
  obtain ⟨m6, rm6, hpcm6, hmm6, hx28_m6, hrm6⟩ := step_alu_ex (regions := regions) (s := m5) (idx := 1608) (rd := .x28) (val := (BitVec.ofNat 64 (j * (j + 1) / 2) + BitVec.ofNat 64 j) * BitVec.ofNat 64 (8 * L)) (by omega) hpcm5 dec_1608 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m5, (hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans hinv_sj.2.2.1))))]) (by decide)
  obtain ⟨m7, rm7, hpcm7, hmm7, hx11_m7, hrm7⟩ := step_alu_ex (regions := regions) (s := m6) (idx := 1609) (rd := .x11) (val := BitVec.ofNat 64 (triAddr mBase L j j)) (by omega) hpcm6 dec_1609 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm6 .x24 (by decide)).trans ((hrm5 .x24 (by decide)).trans ((hrm4 .x24 (by decide)).trans ((hrm3 .x24 (by decide)).trans ((hrm2 .x24 (by decide)).trans ((hrm1 .x24 (by decide)).trans hinv_sj.2.2.2.2.2.2.2.1))))), hx28_m6, pe_bv64_tri_addr (by unfold triAddr triIdx at htri_j_le; omega)]) (by decide)
  obtain ⟨m8, rm8, hpcm8, hmm8, hx5_m8, hrm8⟩ := step_ld_ex (regions := regions) (s := m7) (idx := 1610) (addr := sb + 408) (by omega) hpcm7 dec_1610 (by rw [(hrm7 .x21 (by decide)).trans ((hrm6 .x21 (by decide)).trans ((hrm5 .x21 (by decide)).trans ((hrm4 .x21 (by decide)).trans ((hrm3 .x21 (by decide)).trans ((hrm2 .x21 (by decide)).trans ((hrm1 .x21 (by decide)).trans hinv_sj.2.2.2.2.1)))))), show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
  have hm7_sj : m7.mem = sj.mem := hmm7.trans (hmm6.trans (hmm5.trans (hmm4.trans (hmm3.trans (hmm2.trans hmm1)))))
  obtain ⟨m9, rm9, hpcm9, hmm9, hx28_m9, hrm9⟩ := step_alu_ex (regions := regions) (s := m8) (idx := 1611) (rd := .x28) (val := BitVec.ofNat 64 j * BitVec.ofNat 64 (8 * L)) (by omega) hpcm8 dec_1611 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_m8, pe_rdW_of_mem_eq hm7_sj, h408_sj, (hrm8 .x18 (by decide)).trans ((hrm7 .x18 (by decide)).trans ((hrm6 .x18 (by decide)).trans ((hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans hinv_sj.2.2.1)))))))]) (by decide)
  obtain ⟨m10, rm10, hpcm10, hmm10, hx12_m10, hrm10⟩ := step_alu_ex (regions := regions) (s := m9) (idx := 1612) (rd := .x12) (val := BitVec.ofNat 64 (eAddr eBase k L 0 j)) (by omega) hpcm9 dec_1612 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm9 .x23 (by decide)).trans ((hrm8 .x23 (by decide)).trans ((hrm7 .x23 (by decide)).trans ((hrm6 .x23 (by decide)).trans ((hrm5 .x23 (by decide)).trans ((hrm4 .x23 (by decide)).trans ((hrm3 .x23 (by decide)).trans ((hrm2 .x23 (by decide)).trans ((hrm1 .x23 (by decide)).trans hinv_sj.2.2.2.2.2.2.1)))))))), hx28_m9, pe_bv64_eAddr0_eq (by unfold eAddr at he0_le; simp only [zero_mul, zero_add] at he0_le; omega)]) (by decide)
  obtain ⟨m11, rm11, hpcm11, hmm11, hx10_m11, hrm11⟩ := step_alu_ex (regions := regions) (s := m10) (idx := 1613) (rd := .x10) (val := BitVec.ofNat 64 tb) (by omega) hpcm10 dec_1613 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm10 .x22 (by decide)).trans ((hrm9 .x22 (by decide)).trans ((hrm8 .x22 (by decide)).trans ((hrm7 .x22 (by decide)).trans ((hrm6 .x22 (by decide)).trans ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans hinv_sj.2.2.2.2.2.1))))))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨m12, rm12, hpcm12, hmm12, hx13_m12, hrm12⟩ := step_alu_ex (regions := regions) (s := m11) (idx := 1614) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcm11 dec_1614 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm11 .x9 (by decide)).trans ((hrm10 .x9 (by decide)).trans ((hrm9 .x9 (by decide)).trans ((hrm8 .x9 (by decide)).trans ((hrm7 .x9 (by decide)).trans ((hrm6 .x9 (by decide)).trans ((hrm5 .x9 (by decide)).trans ((hrm4 .x9 (by decide)).trans ((hrm3 .x9 (by decide)).trans ((hrm2 .x9 (by decide)).trans ((hrm1 .x9 (by decide)).trans hinv_sj.2.1)))))))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨m13, rm13, hpcm13, hmm13, hx1_m13, hrm13⟩ := step_jal_ex (regions := regions) (s := m12) (idx := 1615) (target := lbl_bi_mul_s) (by omega) hpcm12 dec_1615 (pc_jal_bwd (off := 2091768) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_s])) (by decide)
  have hmm13_sj : m13.mem = sj.mem := hmm13.trans (hmm12.trans (hmm11.trans (hmm10.trans (hmm9.trans (hmm8.trans hm7_sj)))))
  obtain ⟨pm1, rpm1, hpcpm1, hregpm1, hmempm1, hmulpm1⟩ :=
    run_bi_mul_s (pe_slot0_buf2 ctx.htb)
      (triAddr_buf ctx.hm hjk le_rfl) (eAddr_buf ctx.he (bank := 0) (Or.inl ⟨by decide, hjk⟩)).toRead
      (pe_slot_buf1 ctx.htb (slot := 9) (by omega)) (pe_slot_buf1 ctx.htb (slot := 10) (by omega))
      ctx.hhdr.toHdrOk (by omega) (by omega) (by omega) (Or.inl (by omega))
      (ctx.hm_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
      (ctx.he_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
      (ctx.he_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.hm_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.he_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      hpcm13 hx1_m13
      ((hrm13 .x10 (by decide)).trans ((hrm12 .x10 (by decide)).trans hx10_m11))
      ((hrm13 .x11 (by decide)).trans ((hrm12 .x11 (by decide)).trans ((hrm11 .x11 (by decide)).trans ((hrm10 .x11 (by decide)).trans ((hrm9 .x11 (by decide)).trans ((hrm8 .x11 (by decide)).trans hx11_m7))))))
      ((hrm13 .x12 (by decide)).trans ((hrm12 .x12 (by decide)).trans ((hrm11 .x12 (by decide)).trans hx12_m10)))
      ((hrm13 .x13 (by decide)).trans hx13_m12)
      ((hrm13 .x18 (by decide)).trans ((hrm12 .x18 (by decide)).trans ((hrm11 .x18 (by decide)).trans ((hrm10 .x18 (by decide)).trans ((hrm9 .x18 (by decide)).trans ((hrm8 .x18 (by decide)).trans ((hrm7 .x18 (by decide)).trans ((hrm6 .x18 (by decide)).trans ((hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans hinv_sj.2.2.1)))))))))))))
      ((hrm13 .x21 (by decide)).trans ((hrm12 .x21 (by decide)).trans ((hrm11 .x21 (by decide)).trans ((hrm10 .x21 (by decide)).trans ((hrm9 .x21 (by decide)).trans ((hrm8 .x21 (by decide)).trans ((hrm7 .x21 (by decide)).trans ((hrm6 .x21 (by decide)).trans ((hrm5 .x21 (by decide)).trans ((hrm4 .x21 (by decide)).trans ((hrm3 .x21 (by decide)).trans ((hrm2 .x21 (by decide)).trans ((hrm1 .x21 (by decide)).trans hinv_sj.2.2.2.2.1)))))))))))))
      ((hrm13 .x22 (by decide)).trans ((hrm12 .x22 (by decide)).trans ((hrm11 .x22 (by decide)).trans ((hrm10 .x22 (by decide)).trans ((hrm9 .x22 (by decide)).trans ((hrm8 .x22 (by decide)).trans ((hrm7 .x22 (by decide)).trans ((hrm6 .x22 (by decide)).trans ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans hinv_sj.2.2.2.2.2.1)))))))))))))
  have hdx_pm1 : getS pm1 tb L = bD (gramMat B) (j + 1) * x j := by
    have h2L : getS pm1 tb (2 * L) = bD (gramMat B) (j + 1) * x j := by
      have hx_m13 : getS m13 (eAddr eBase k L 0 j) L = x j := by
        have hge := eAddr_ge eBase k L 0 j
        have hle := eAddr_le_end (eBase := eBase) (L := L) (bank := 0) (Or.inl ⟨by decide, hjk⟩)
        exact (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmm13_sj]).trans
          ((getS_congr fun l hl =>
            hmem_sj_s _ (by omega) (not_tmpMod_eBase ctx.he_tb ctx.he_hdr (by omega) (by omega))).trans (hx j le_rfl hj_hi))
      rw [hmulpm1, (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmm13_sj]).trans ((hinv_sj.2.2.2.2.2.2.2.2.2.2.2.2 j j hjk le_rfl).trans (minorB_diag (gramMat B) hjk)), hx_m13]
    have hb := abs_lt.mp hfit_dx
    exact (pe_getS_trunc_eq (by omega) (by rw [h2L]; omega) (by rw [h2L]; omega)).trans h2L
  have hcs_pm1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → pm1.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregpm1 r hr).trans ((hrm13 r h1).trans ((hrm12 r hn.2.2.2.2.1).trans ((hrm11 r hn.2.1).trans ((hrm10 r hn.2.2.2.1).trans ((hrm9 r hn.2.2.2.2.2).trans ((hrm8 r hn.1).trans ((hrm7 r hn.2.2.1).trans ((hrm6 r hn.2.2.2.2.2).trans ((hrm5 r hn.2.2.2.2.2).trans ((hrm4 r hn.2.2.2.2.2).trans ((hrm3 r hn.2.2.2.2.2).trans ((hrm2 r hn.2.2.2.2.2).trans ((hrm1 r hn.1).trans (hcs_sj r hr h1))))))))))))))
  have hmem_pm1_s : MemExcept s pm1 (PrimalEnumTmpMod L sb tb) :=
    hmem_sj_s.trans ((MemExcept.of_mem_eq hmm13_sj _).trans (hmempm1.mono fun _ ha => pe_muls_tmpMod ctx.htb_hdr (Or.inl ⟨by omega, by omega⟩) ha))
  have hinv_pm1 := peInv_preserve_tmp ctx hinv hcs_pm1 hmem_pm1_s
  -- 1616..1624: tb[17] := tb[0] + tb[19] (num)
  obtain ⟨a1, ra1, hpca1, hma1, hx10_a1, hra1⟩ := step_alu_ex (regions := regions) (s := pm1) (idx := 1616) (rd := .x10) (val := 17#64) (by omega) hpcpm1 dec_1616 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx10_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 1617) (rd := .x10) (val := BitVec.ofNat 64 17 * BitVec.ofNat 64 (8 * L)) (by omega) hpca1 dec_1617 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_a1, (hra1 .x18 (by decide)).trans hinv_pm1.2.2.1]) (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx10_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 1618) (rd := .x10) (val := BitVec.ofNat 64 (tb + 17 * (8 * L))) (by omega) hpca2 dec_1618 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans hinv_pm1.2.2.2.2.2.1), hx10_a2, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx11_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 1619) (rd := .x11) (val := BitVec.ofNat 64 tb) (by omega) hpca3 dec_1619 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans hinv_pm1.2.2.2.2.2.1)), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨a5, ra5, hpca5, hma5, hx12_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 1620) (rd := .x12) (val := 19#64) (by omega) hpca4 dec_1620 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨a6, ra6, hpca6, hma6, hx12_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 1621) (rd := .x12) (val := BitVec.ofNat 64 19 * BitVec.ofNat 64 (8 * L)) (by omega) hpca5 dec_1621 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_a5, (hra5 .x18 (by decide)).trans ((hra4 .x18 (by decide)).trans ((hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18 (by decide)).trans hinv_pm1.2.2.1))))]) (by decide)
  obtain ⟨a7, ra7, hpca7, hma7, hx12_a7, hra7⟩ := step_alu_ex (regions := regions) (s := a6) (idx := 1622) (rd := .x12) (val := BitVec.ofNat 64 (tb + 19 * (8 * L))) (by omega) hpca6 dec_1622 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra6 .x22 (by decide)).trans ((hra5 .x22 (by decide)).trans ((hra4 .x22 (by decide)).trans ((hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans hinv_pm1.2.2.2.2.2.1))))), hx12_a6, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨a8, ra8, hpca8, hma8, hx13_a8, hra8⟩ := step_alu_ex (regions := regions) (s := a7) (idx := 1623) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpca7 dec_1623 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra7 .x9 (by decide)).trans ((hra6 .x9 (by decide)).trans ((hra5 .x9 (by decide)).trans ((hra4 .x9 (by decide)).trans ((hra3 .x9 (by decide)).trans ((hra2 .x9 (by decide)).trans ((hra1 .x9 (by decide)).trans hinv_pm1.2.1)))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨a9, ra9, hpca9, hma9, hx1_a9, hra9⟩ := step_jal_ex (regions := regions) (s := a8) (idx := 1624) (target := lbl_bi_add) (by omega) hpca8 dec_1624 (pc_jal_bwd (off := 2091188) (by decide) (by decide) (by omega) (by simp [lbl_bi_add])) (by decide)
  have hma9_pm1 : a9.mem = pm1.mem := hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))))
  obtain ⟨ad, rad, hpcad, hregad, hmemad, hUad⟩ :=
    run_bi_add (pe_slot_buf1 ctx.htb (slot := 17) (by omega))
      (pe_slot0_buf1 ctx.htb).toRead
      (pe_slot_buf1 ctx.htb (slot := 19) (by omega)).toRead
      (Or.inr (Or.inr (by omega))) (Or.inr (Or.inl (by omega))) (by omega) (by omega) hpca9 hx1_a9
      ((hra9 .x10 (by decide)).trans ((hra8 .x10 (by decide)).trans ((hra7 .x10 (by decide)).trans ((hra6 .x10 (by decide)).trans ((hra5 .x10 (by decide)).trans ((hra4 .x10 (by decide)).trans hx10_a3))))))
      ((hra9 .x11 (by decide)).trans ((hra8 .x11 (by decide)).trans ((hra7 .x11 (by decide)).trans ((hra6 .x11 (by decide)).trans ((hra5 .x11 (by decide)).trans hx11_a4)))))
      ((hra9 .x12 (by decide)).trans ((hra8 .x12 (by decide)).trans hx12_a7))
      ((hra9 .x13 (by decide)).trans hx13_a8)
  have hnum_ad : getS ad (tb + 17 * (8 * L)) L = num := by
    have h0 : getS a9 tb L = bD (gramMat B) (j + 1) * x j := (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hma9_pm1]).trans hdx_pm1
    have h19 : getS a9 (tb + 19 * (8 * L)) L = peSjSum B x j (j + 1) c := by
      rw [show getS a9 _ L = getS sj _ L from getS_congr fun l hl => by
        rw [pe_rdW_of_mem_eq (s1 := a9) (s2 := pm1) (by simp [hma9_pm1]),
            hmempm1 _ (by omega) (by rintro (h|h|h) <;> [simp only [InRange] at h; exact ctx.htb_hdr.elim (fun h1 => by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega) (fun h1 => by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega); simp only [InRange] at h] <;> omega),
            pe_rdW_of_mem_eq (s1 := m13) (s2 := sj) (by simp [hmm13_sj])], hsj_eq]
    have hb := abs_lt.mp hfit_num
    exact (pe_getS_add_eq (by omega) hUad (by rw [h0, h19]; omega) (by rw [h0, h19]; omega)).trans (by rw [h0, h19])
  have hcs_ad : ∀ r, IsCalleeSaved r → r ≠ .x1 → ad.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregad r hn.1).trans ((hra9 r h1).trans ((hra8 r hn.2.2.2.2).trans ((hra7 r hn.2.2.2.1).trans ((hra6 r hn.2.2.2.1).trans ((hra5 r hn.2.2.2.1).trans ((hra4 r hn.2.2.1).trans ((hra3 r hn.2.1).trans ((hra2 r hn.2.1).trans ((hra1 r hn.2.1).trans (hcs_pm1 r hr h1))))))))))
  have hmem_ad_s : MemExcept s ad (PrimalEnumTmpMod L sb tb) :=
    hmem_pm1_s.trans ((MemExcept.of_mem_eq hma9_pm1 _).trans (MemExcept.of_memOnlyIn hmemad fun _ h1 h2 => pe_tb_tmpMod0 ctx.htb_hdr (by omega) (by omega) (by simp only [InRange]; omega)))
  have hinv_ad := peInv_preserve_tmp ctx hinv hcs_ad hmem_ad_s
  -- 1625..1633: tb[22] := tb[17] * tb[17] (num^2)
  obtain ⟨s1, rs1, hpcs1, hms1, hx10_s1, hrs1⟩ := step_alu_ex (regions := regions) (s := ad) (idx := 1625) (rd := .x10) (val := 22#64) (by omega) hpcad dec_1625 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨s2, rs2, hpcs2, hms2, hx10_s2, hrs2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 1626) (rd := .x10) (val := BitVec.ofNat 64 22 * BitVec.ofNat 64 (8 * L)) (by omega) hpcs1 dec_1626 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_s1, (hrs1 .x18 (by decide)).trans hinv_ad.2.2.1]) (by decide)
  obtain ⟨s3, rs3, hpcs3, hms3, hx10_s3, hrs3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 1627) (rd := .x10) (val := BitVec.ofNat 64 (tb + 22 * (8 * L))) (by omega) hpcs2 dec_1627 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrs2 .x22 (by decide)).trans ((hrs1 .x22 (by decide)).trans hinv_ad.2.2.2.2.2.1), hx10_s2, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨s4, rs4, hpcs4, hms4, hx11_s4, hrs4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 1628) (rd := .x11) (val := 17#64) (by omega) hpcs3 dec_1628 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨s5, rs5, hpcs5, hms5, hx11_s5, hrs5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 1629) (rd := .x11) (val := BitVec.ofNat 64 17 * BitVec.ofNat 64 (8 * L)) (by omega) hpcs4 dec_1629 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_s4, (hrs4 .x18 (by decide)).trans ((hrs3 .x18 (by decide)).trans ((hrs2 .x18 (by decide)).trans ((hrs1 .x18 (by decide)).trans hinv_ad.2.2.1)))]) (by decide)
  obtain ⟨s6, rs6, hpcs6, hms6, hx11_s6, hrs6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 1630) (rd := .x11) (val := BitVec.ofNat 64 (tb + 17 * (8 * L))) (by omega) hpcs5 dec_1630 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrs5 .x22 (by decide)).trans ((hrs4 .x22 (by decide)).trans ((hrs3 .x22 (by decide)).trans ((hrs2 .x22 (by decide)).trans ((hrs1 .x22 (by decide)).trans hinv_ad.2.2.2.2.2.1)))), hx11_s5, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨s7, rs7, hpcs7, hms7, hx12_s7, hrs7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 1631) (rd := .x12) (val := BitVec.ofNat 64 (tb + 17 * (8 * L))) (by omega) hpcs6 dec_1631 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_s6, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s8, rs8, hpcs8, hms8, hx13_s8, hrs8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := 1632) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcs7 dec_1632 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrs7 .x9 (by decide)).trans ((hrs6 .x9 (by decide)).trans ((hrs5 .x9 (by decide)).trans ((hrs4 .x9 (by decide)).trans ((hrs3 .x9 (by decide)).trans ((hrs2 .x9 (by decide)).trans ((hrs1 .x9 (by decide)).trans hinv_ad.2.1)))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s9, rs9, hpcs9, hms9, hx1_s9, hrs9⟩ := step_jal_ex (regions := regions) (s := s8) (idx := 1633) (target := lbl_bi_mul_s) (by omega) hpcs8 dec_1633 (pc_jal_bwd (off := 2091696) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_s])) (by decide)
  have hms9_ad : s9.mem = ad.mem := hms9.trans (hms8.trans (hms7.trans (hms6.trans (hms5.trans (hms4.trans (hms3.trans (hms2.trans hms1)))))))
  obtain ⟨pm2, rpm2, hpcpm2, hregpm2, hmempm2, hmulpm2⟩ :=
    run_bi_mul_s (pe_slot_buf ctx.htb (slot := 22) (w := 2) (by omega))
      (pe_slot_buf1 ctx.htb (slot := 17) (by omega)).toRead
      (pe_slot_buf1 ctx.htb (slot := 17) (by omega)).toRead
      (pe_slot_buf1 ctx.htb (slot := 9) (by omega)) (pe_slot_buf1 ctx.htb (slot := 10) (by omega))
      ctx.hhdr.toHdrOk (by omega) (by omega) (by omega)
      (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      hpcs9 hx1_s9
      ((hrs9 .x10 (by decide)).trans ((hrs8 .x10 (by decide)).trans ((hrs7 .x10 (by decide)).trans ((hrs6 .x10 (by decide)).trans ((hrs5 .x10 (by decide)).trans ((hrs4 .x10 (by decide)).trans hx10_s3))))))
      ((hrs9 .x11 (by decide)).trans ((hrs8 .x11 (by decide)).trans ((hrs7 .x11 (by decide)).trans hx11_s6)))
      ((hrs9 .x12 (by decide)).trans ((hrs8 .x12 (by decide)).trans hx12_s7))
      ((hrs9 .x13 (by decide)).trans hx13_s8)
      ((hrs9 .x18 (by decide)).trans ((hrs8 .x18 (by decide)).trans ((hrs7 .x18 (by decide)).trans ((hrs6 .x18 (by decide)).trans ((hrs5 .x18 (by decide)).trans ((hrs4 .x18 (by decide)).trans ((hrs3 .x18 (by decide)).trans ((hrs2 .x18 (by decide)).trans ((hrs1 .x18 (by decide)).trans hinv_ad.2.2.1)))))))))
      ((hrs9 .x21 (by decide)).trans ((hrs8 .x21 (by decide)).trans ((hrs7 .x21 (by decide)).trans ((hrs6 .x21 (by decide)).trans ((hrs5 .x21 (by decide)).trans ((hrs4 .x21 (by decide)).trans ((hrs3 .x21 (by decide)).trans ((hrs2 .x21 (by decide)).trans ((hrs1 .x21 (by decide)).trans hinv_ad.2.2.2.2.1)))))))))
      ((hrs9 .x22 (by decide)).trans ((hrs8 .x22 (by decide)).trans ((hrs7 .x22 (by decide)).trans ((hrs6 .x22 (by decide)).trans ((hrs5 .x22 (by decide)).trans ((hrs4 .x22 (by decide)).trans ((hrs3 .x22 (by decide)).trans ((hrs2 .x22 (by decide)).trans ((hrs1 .x22 (by decide)).trans hinv_ad.2.2.2.2.2.1)))))))))
  have hnsq_pm2 : getS pm2 (tb + 22 * (8 * L)) (2 * L) = num * num := by
    rw [hmulpm2, (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hms9_ad]).trans hnum_ad]
  have hcs_pm2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → pm2.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregpm2 r hr).trans ((hrs9 r h1).trans ((hrs8 r hn.2.2.2).trans ((hrs7 r hn.2.2.1).trans ((hrs6 r hn.2.1).trans ((hrs5 r hn.2.1).trans ((hrs4 r hn.2.1).trans ((hrs3 r hn.1).trans ((hrs2 r hn.1).trans ((hrs1 r hn.1).trans (hcs_ad r hr h1))))))))))
  have hmem_pm2_s : MemExcept s pm2 (PrimalEnumTmpMod L sb tb) :=
    hmem_ad_s.trans ((MemExcept.of_mem_eq hms9_ad _).trans (hmempm2.mono fun _ ha => pe_muls_tmpMod ctx.htb_hdr (Or.inr (Or.inl ⟨by omega, by omega⟩)) ha))
  have hinv_pm2 := peInv_preserve_tmp ctx hinv hcs_pm2 hmem_pm2_s
  have h408_pm2 : rdW pm2 (sb + 408) = BitVec.ofNat 64 j := by
    rw [hmempm2 _ (by omega) (by rintro (h|h|h) <;> [exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); (have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega); exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega)]),
        pe_rdW_of_mem_eq (s1 := s9) (s2 := ad) (by simp [hms9_ad]),
        hmemad.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
        pe_rdW_of_mem_eq (s1 := a9) (s2 := pm1) (by simp [hma9_pm1]),
        hmempm1 _ (by omega) (by rintro (h|h|h) <;> [exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); (have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega); exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega)]),
        pe_rdW_of_mem_eq (s1 := m13) (s2 := sj) (by simp [hmm13_sj]), h408_sj]
  -- 1634..1651: tb[44] := d_j
  obtain ⟨d1, rd1, hpcd1, hmd1, hx5_d1, hrd1⟩ := step_ld_ex (regions := regions) (s := pm2) (idx := 1634) (addr := sb + 408) (by omega) hpcpm2 dec_1634 (by rw [hinv_pm2.2.2.2.2.1, show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
  have hsrc : ∃ d2 : State, GuardedRunsLe regions d1 d2 8 10 ∧
      d2.pc = BitVec.ofNat 64 (4096 + 4 * 1647) ∧ d2.mem = pm2.mem ∧
      d2.getReg .x11 = BitVec.ofNat 64 (if j = 0 then tb + 30 * (8 * L) else triAddr mBase L (j - 1) (j - 1)) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → d2.getReg r = s.getReg r) := by
    by_cases hj0 : j = 0
    · subst hj0
      obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_br_ex (regions := regions) (s := d1) (idx := 1635) (target := 1636) (by omega) hpcd1 dec_1635 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx5_d1, h408_pm2, getReg_x0]; simp [hpcd1, pc_add4])
      obtain ⟨t2, rt2, hpct2, hmt2, hx11_t2, hrt2⟩ := step_alu_ex (regions := regions) (s := t1) (idx := 1636) (rd := .x11) (val := 30#64) (by omega) hpct1 dec_1636 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
      obtain ⟨t3, rt3, hpct3, hmt3, hx11_t3, hrt3⟩ := step_alu_ex (regions := regions) (s := t2) (idx := 1637) (rd := .x11) (val := BitVec.ofNat 64 30 * BitVec.ofNat 64 (8 * L)) (by omega) hpct2 dec_1637 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_t2, (hrt2 .x18 (by decide)).trans ((hrt1 .x18).trans ((hrd1 .x18 (by decide)).trans hinv_pm2.2.2.1))]) (by decide)
      obtain ⟨t4, rt4, hpct4, hmt4, hx11_t4, hrt4⟩ := step_alu_ex (regions := regions) (s := t3) (idx := 1638) (rd := .x11) (val := BitVec.ofNat 64 (tb + 30 * (8 * L))) (by omega) hpct3 dec_1638 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrt3 .x22 (by decide)).trans ((hrt2 .x22 (by decide)).trans ((hrt1 .x22).trans ((hrd1 .x22 (by decide)).trans hinv_pm2.2.2.2.2.2.1))), hx11_t3, ← BitVec.ofNat_mul, bv64_add]) (by decide)
      obtain ⟨t5, rt5, hpct5, hmt5, hrt5⟩ := step_j_ex (regions := regions) (s := t4) (idx := 1639) (target := 1647) (by omega) hpct4 dec_1639 (pc_jal_fwd (off := 32) (by decide) (by decide))
      exact ⟨t5, (GuardedRunsLe.of_exact ((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5)).mono (by omega) (by simp only [instructionCycles]; omega), hpct5,
        hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans hmd1)))),
        by rw [hrt5 .x11, hx11_t4]; rfl,
        fun r hr h1 => by
          have hn : r ≠ .x5 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
          exact (hrt5 r).trans ((hrt4 r hn.2).trans ((hrt3 r hn.2).trans ((hrt2 r hn.2).trans ((hrt1 r).trans ((hrd1 r hn.1).trans (hcs_pm2 r hr h1))))))⟩
    · have hj1 : 1 ≤ j := by omega
      have hne0 : BitVec.ofNat 64 j ≠ 0#64 := fun h => hj0 (by have := congrArg BitVec.toNat h; rw [bv64_toNat_eq (by omega)] at this; simpa using this)
      obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_br_ex (regions := regions) (s := d1) (idx := 1635) (target := 1640) (by omega) hpcd1 dec_1635 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx5_d1, h408_pm2, getReg_x0]; simp only [bne_iff_ne, ne_eq, hne0, not_false_eq_true, ite_true, hpcd1]
            rw [show (20 : BitVec 13) = BitVec.ofNat 13 20 from rfl]
            exact congrArg d1.setPC (pc_branch_fwd (idx := 1635) (target := 1640) (off := 20) (by decide) (by decide)))
      obtain ⟨t2, rt2, hpct2, hmt2, hx28_t2, hrt2⟩ := step_alu_ex (regions := regions) (s := t1) (idx := 1640) (rd := .x28) (val := BitVec.ofNat 64 (j - 1)) (by omega) hpct1 dec_1640 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrt1 .x5).trans (hx5_d1.trans h408_pm2), enum_bv64_add_neg1 hj1 (by omega)]) (by decide)
      obtain ⟨t3, rt3, hpct3, hmt3, hx11_t3, hrt3⟩ := step_alu_ex (regions := regions) (s := t2) (idx := 1641) (rd := .x11) (val := BitVec.ofNat 64 (j - 1) + 1#64) (by omega) hpct2 dec_1641 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_t2]; rfl) (by decide)
      obtain ⟨t4, rt4, hpct4, hmt4, hx11_t4, hrt4⟩ := step_alu_ex (regions := regions) (s := t3) (idx := 1642) (rd := .x11) (val := BitVec.ofNat 64 (j - 1) * (BitVec.ofNat 64 (j - 1) + 1#64)) (by omega) hpct3 dec_1642 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrt3 .x28 (by decide)).trans hx28_t2, hx11_t3]) (by decide)
      obtain ⟨t5, rt5, hpct5, hmt5, hx11_t5, hrt5⟩ := step_alu_ex (regions := regions) (s := t4) (idx := 1643) (rd := .x11) (val := BitVec.ofNat 64 ((j - 1) * j / 2)) (by omega) hpct4 dec_1643 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_t4]; rw [show BitVec.toNat (1 : BitVec 6) = 1 by decide]; congr 2; have := pe_bv64_tri_idx (m := j - 1) (by omega); simpa [show j - 1 + 1 = j by omega] using this) (by decide)
      obtain ⟨t6, rt6, hpct6, hmt6, hx11_t6, hrt6⟩ := step_alu_ex (regions := regions) (s := t5) (idx := 1644) (rd := .x11) (val := BitVec.ofNat 64 ((j - 1) * j / 2) + BitVec.ofNat 64 (j - 1)) (by omega) hpct5 dec_1644 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_t5, (hrt5 .x28 (by decide)).trans ((hrt4 .x28 (by decide)).trans ((hrt3 .x28 (by decide)).trans hx28_t2))]) (by decide)
      obtain ⟨t7, rt7, hpct7, hmt7, hx11_t7, hrt7⟩ := step_alu_ex (regions := regions) (s := t6) (idx := 1645) (rd := .x11) (val := (BitVec.ofNat 64 ((j - 1) * j / 2) + BitVec.ofNat 64 (j - 1)) * BitVec.ofNat 64 (8 * L)) (by omega) hpct6 dec_1645 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_t6, (hrt6 .x18 (by decide)).trans ((hrt5 .x18 (by decide)).trans ((hrt4 .x18 (by decide)).trans ((hrt3 .x18 (by decide)).trans ((hrt2 .x18 (by decide)).trans ((hrt1 .x18).trans ((hrd1 .x18 (by decide)).trans hinv_pm2.2.2.1))))))]) (by decide)
      have htri_jm_le := triAddr_le_end (mBase := mBase) (L := L) (show j - 1 < k by omega) le_rfl
      have htri_jm_ge := triAddr_ge mBase L (j - 1) (j - 1)
      have htri_addr : BitVec.ofNat 64 mBase + (BitVec.ofNat 64 ((j - 1) * j / 2) + BitVec.ofNat 64 (j - 1)) * BitVec.ofNat 64 (8 * L) =
          BitVec.ofNat 64 (triAddr mBase L (j - 1) (j - 1)) := by
        simpa [show j - 1 + 1 = j by omega] using pe_bv64_tri_addr (mBase := mBase) (L := L) (m := j - 1) (j := j - 1) (by unfold triAddr triIdx at htri_jm_le; omega)
      obtain ⟨t8, rt8, hpct8, hmt8, hx11_t8, hrt8⟩ := step_alu_ex (regions := regions) (s := t7) (idx := 1646) (rd := .x11) (val := BitVec.ofNat 64 (triAddr mBase L (j - 1) (j - 1))) (by omega) hpct7 dec_1646 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrt7 .x24 (by decide)).trans ((hrt6 .x24 (by decide)).trans ((hrt5 .x24 (by decide)).trans ((hrt4 .x24 (by decide)).trans ((hrt3 .x24 (by decide)).trans ((hrt2 .x24 (by decide)).trans ((hrt1 .x24).trans ((hrd1 .x24 (by decide)).trans hinv_pm2.2.2.2.2.2.2.2.1))))))), hx11_t7, htri_addr]) (by decide)
      exact ⟨t8, (GuardedRunsLe.of_exact (((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8)).mono (by omega) (by simp only [instructionCycles]; omega), hpct8,
        hmt8.trans (hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans hmd1))))))),
        by rw [hx11_t8, ite_eq_right hj0],
        fun r hr h1 => by
          have hn : r ≠ .x5 ∧ r ≠ .x11 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
          exact (hrt8 r hn.2.1).trans ((hrt7 r hn.2.1).trans ((hrt6 r hn.2.1).trans ((hrt5 r hn.2.1).trans ((hrt4 r hn.2.1).trans ((hrt3 r hn.2.1).trans ((hrt2 r hn.2.2).trans ((hrt1 r).trans ((hrd1 r hn.1).trans (hcs_pm2 r hr h1)))))))))⟩
  obtain ⟨d2, rd2, hpcd2, hmd2_pm2, hx11_d2, hcsd2⟩ := hsrc
  let djAddr := if j = 0 then tb + 30 * (8 * L) else triAddr mBase L (j - 1) (j - 1)
  have h_dj_buf : BufOk regions djAddr L false := by
    dsimp only [djAddr]; split_ifs
    · exact ctx.h_tone
    · exact triAddr_buf ctx.hm (by omega) le_rfl
  have h_dj_disj : tb + 44 * (8 * L) + 8 * L ≤ djAddr ∨ djAddr + 8 * L ≤ tb + 44 * (8 * L) := by
    dsimp only [djAddr]; split_ifs
    · exact Or.inr (by omega)
    · have hle := triAddr_le_end (mBase := mBase) (L := L) (show j - 1 < k by omega) le_rfl
      have hge := triAddr_ge mBase L (j - 1) (j - 1)
      exact ctx.hm_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))
  obtain ⟨e1, re1, hpce1, hme1, hx10_e1, hre1⟩ := step_alu_ex (regions := regions) (s := d2) (idx := 1647) (rd := .x10) (val := 44#64) (by omega) hpcd2 dec_1647 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx10_e2, hre2⟩ := step_alu_ex (regions := regions) (s := e1) (idx := 1648) (rd := .x10) (val := BitVec.ofNat 64 44 * BitVec.ofNat 64 (8 * L)) (by omega) hpce1 dec_1648 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_e1, (hre1 .x18 (by decide)).trans ((hcsd2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)]) (by decide)
  obtain ⟨e3, re3, hpce3, hme3, hx10_e3, hre3⟩ := step_alu_ex (regions := regions) (s := e2) (idx := 1649) (rd := .x10) (val := BitVec.ofNat 64 (tb + 44 * (8 * L))) (by omega) hpce2 dec_1649 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre2 .x22 (by decide)).trans ((hre1 .x22 (by decide)).trans ((hcsd2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)), hx10_e2, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨e4, re4, hpce4, hme4, hx12_e4, hre4⟩ := step_alu_ex (regions := regions) (s := e3) (idx := 1650) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpce3 dec_1650 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hcsd2 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨e5, re5, hpce5, hme5, hx1_e5, hre5⟩ := step_jal_ex (regions := regions) (s := e4) (idx := 1651) (target := lbl_bi_copy) (by omega) hpce4 dec_1651 (pc_jal_bwd (off := 2090944) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hme5_pm2 : e5.mem = pm2.mem := hme5.trans (hme4.trans (hme3.trans (hme2.trans (hme1.trans hmd2_pm2))))
  obtain ⟨cpj, rcpj, hpccpj, hregcpj, hmemcpj, _, hScpj⟩ :=
    run_bi_copy (pe_slot_buf1 ctx.htb (slot := 44) (by omega)) h_dj_buf (Or.inr h_dj_disj) (by omega) (by omega)
      hpce5 hx1_e5
      ((hre5 .x10 (by decide)).trans ((hre4 .x10 (by decide)).trans hx10_e3))
      ((hre5 .x11 (by decide)).trans ((hre4 .x11 (by decide)).trans ((hre3 .x11 (by decide)).trans ((hre2 .x11 (by decide)).trans ((hre1 .x11 (by decide)).trans hx11_d2)))))
      ((hre5 .x12 (by decide)).trans hx12_e4)
  have hdj_cpj : getS cpj (tb + 44 * (8 * L)) L = bD (gramMat B) j := by
    rw [hScpj, show getS e5 djAddr L = getS pm2 djAddr L from getS_congr (fun _ _ => by simp [rdW, MachineState.getMem, hme5_pm2])]
    dsimp only [djAddr]; split_ifs with hj0
    · subst hj0; rw [hinv_pm2.2.2.2.2.2.2.2.2.2.2.2.1, bD_zero]
    · rw [hinv_pm2.2.2.2.2.2.2.2.2.2.2.2.2 (j - 1) (j - 1) (by omega) le_rfl, minorB_diag (gramMat B) (by omega), show j - 1 + 1 = j by omega]
  have hmem_cpj_s : MemExcept s cpj (PrimalEnumTmpMod L sb tb) :=
    hmem_pm2_s.trans ((MemExcept.of_mem_eq hme5_pm2 _).trans (MemExcept.of_memOnlyIn hmemcpj fun _ h1 h2 => pe_tb_tmpMod44 ctx.htb_hdr (by omega) (by omega)))
  have hpres_e : ∀ bank idx, ((bank < 5 ∧ idx < k) ∨ (bank = 4 ∧ idx = k)) →
      peReadE cpj eBase k L bank idx = peReadE s eBase k L bank idx := fun bank idx hidx => by
    have hge := eAddr_ge eBase k L bank idx; have hle := eAddr_le_end (eBase := eBase) (L := L) hidx
    exact getS_congr fun l hl => hmem_cpj_s _ (by omega) (not_tmpMod_eBase ctx.he_tb ctx.he_hdr (by omega) (by omega))
  have r_all := (((((((((((GuardedRunsLe.of_exact ((((rz1.thenDo rz2).thenDo rz3).thenDo rz4).thenDo rz5)).thenDo rbz).thenDo
    (GuardedRunsLe.of_exact ((rw1.thenDo rw2).thenDo rw3))).thenDo rsj).thenDo
    (GuardedRunsLe.of_exact ((((((((((((rm1.thenDo rm2).thenDo rm3).thenDo rm4).thenDo rm5).thenDo rm6).thenDo rm7).thenDo rm8).thenDo rm9).thenDo rm10).thenDo rm11).thenDo rm12).thenDo rm13))).thenDo rpm1).thenDo
    (GuardedRunsLe.of_exact ((((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9))).thenDo rad).thenDo
    (GuardedRunsLe.of_exact ((((((((rs1.thenDo rs2).thenDo rs3).thenDo rs4).thenDo rs5).thenDo rs6).thenDo rs7).thenDo rs8).thenDo rs9))).thenDo rpm2).thenDo
    (GuardedRunsLe.of_exact rd1)).thenDo rd2 |>.thenDo
    (GuardedRunsLe.of_exact ((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5)) |>.thenDo rcpj
  refine ⟨cpj, r_all.mono (by omega) (by simp only [instructionCycles]; omega),
    hpccpj, fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregcpj r hn.1).trans ((hre5 r h1).trans ((hre4 r hn.2.2.2).trans ((hre3 r hn.2.1).trans ((hre2 r hn.2.1).trans ((hre1 r hn.2.1).trans (hcsd2 r hr h1)))))),
    hmem_cpj_s.mono fun _ h => pe_tmpMod_loopMod h,
    fun u hu => hpres_e 0 u (Or.inl ⟨by decide, hu⟩),
    fun u hu => hpres_e 1 u (Or.inl ⟨by decide, hu⟩),
    fun u hu => hpres_e 3 u (Or.inl ⟨by decide, hu⟩),
    fun u hu => hpres_e 4 u (by omega),
    getS_congr fun l hl => hmem_cpj_s _ (by omega) (fun h => not_enumMod_zero_one ctx.he_tb ctx.htb_hdr ⟨by omega, by omega⟩ (pe_tmpMod_loopMod h).1),
    getS_congr fun l hl => hmem_cpj_s _ (by omega) (fun h => not_enumMod_zero_one ctx.he_tb ctx.htb_hdr ⟨by omega, by omega⟩ (pe_tmpMod_loopMod h).1),
    getS_congr fun l hl => hmem_cpj_s _ (by omega) (not_tmpMod_best (by omega) (by omega)),
    by rw [hmemcpj.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
           pe_rdW_of_mem_eq (s1 := e5) (s2 := pm2) (by simp [hme5_pm2]), h408_pm2],
    by rw [show getS cpj _ (2 * L) = getS pm2 _ (2 * L) from getS_congr fun l hl => by
             rw [hmemcpj _ (by omega) (Or.inl (by omega)), pe_rdW_of_mem_eq (s1 := e5) (s2 := pm2) (by simp [hme5_pm2])], hnsq_pm2],
    hdj_cpj⟩

set_option maxHeartbeats 800000 in
/-- `pe_try_part2` (`1652..1743`): computes `pnew = (P[j+1]*d_j + num^2) / d_{j+1}`, stores `P[j]`,
and branches on `pnew * d_a ≥ best * d_j` (`→ 1548`), `j = a` (`→ 1744`), or descend (`→ 1281`). -/
theorem pe_try_part2 {regions : MemoryRegions} {bBase mBase eBase k L sb tb a c j : Nat}
    {B : Fin k → Fin k → Int} {best pjp1 num : Int}
    (ctx : PrimalEnumCtx regions bBase mBase eBase k L sb tb a c B)
    (hj_lo : a ≤ j) (hj_hi : j < c)
    (hpjp1_nn : 0 ≤ pjp1)
    (hbest_pos : 0 < best)
    (hdiv : bD (gramMat B) (j + 1) ∣ pjp1 * bD (gramMat B) j + num * num)
    (hfit_tot : pjp1 * bD (gramMat B) j + num * num < (2 ^ (64 * (2 * L) - 1) : Int))
    (hfit_pnew : (pjp1 * bD (gramMat B) j + num * num) / bD (gramMat B) (j + 1) < (2 ^ (64 * L - 1) : Int))
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1652))
    (hinv : PrimalEnumInv ctx s)
    (h408 : rdW s (sb + 408) = BitVec.ofNat 64 j)
    (hpjp1 : peReadE s eBase k L 4 (j + 1) = pjp1)
    (hnsq : getS s (tb + 22 * (8 * L)) (2 * L) = num * num)
    (hdj : getS s (tb + 44 * (8 * L)) L = bD (gramMat B) j)
    (hbest : getS s (tb + 16 * (8 * L)) L = best) :
    let pnew : Int := (pjp1 * bD (gramMat B) j + num * num) / bD (gramMat B) (j + 1)
    ∃ sf : State,
      GuardedRunsLe regions s sf (100 + 3 * (120 + 64 * L + L * (13 + 21 * L)) +
          (4 + 15 * (2 * L)) + (180 + 180 * L + 128 * L * (76 + 40 * L)) +
          (4 + 10 * L) + (14 + 10 * (2 * L)))
        (100 + 3 * (120 + 64 * L + L * (13 + 21 * L)) +
          (4 + 15 * (2 * L)) + (180 + 180 * L + 128 * L * (76 + 40 * L)) +
          (4 + 10 * L) + (14 + 10 * (2 * L))) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (PrimalEnumLoopMod eBase k L sb tb) ∧
      (∀ u, u < k → peReadE sf eBase k L 0 u = peReadE s eBase k L 0 u) ∧
      (∀ u, u < k → peReadE sf eBase k L 1 u = peReadE s eBase k L 1 u) ∧
      (∀ u, u < k → peReadE sf eBase k L 3 u = peReadE s eBase k L 3 u) ∧
      (∀ u, u ≤ k → u ≠ j → peReadE sf eBase k L 4 u = peReadE s eBase k L 4 u) ∧
      getS sf (tb + 28 * (8 * L)) L = getS s (tb + 28 * (8 * L)) L ∧
      getS sf (tb + 28 * (8 * L)) (2 * L) = getS s (tb + 28 * (8 * L)) (2 * L) ∧
      getS sf (tb + 16 * (8 * L)) L = best ∧
      peReadE sf eBase k L 4 j = pnew ∧
      (best * bD (gramMat B) j ≤ pnew * bD (gramMat B) a →
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 1548) ∧
        rdW sf (sb + 408) = BitVec.ofNat 64 j) ∧
      (pnew * bD (gramMat B) a < best * bD (gramMat B) j → j = a →
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 1744) ∧
        rdW sf (sb + 408) = BitVec.ofNat 64 j) ∧
      (pnew * bD (gramMat B) a < best * bD (gramMat B) j → a < j →
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 1281) ∧
        rdW sf (sb + 408) = BitVec.ofNat 64 (j - 1) ∧
        rdW sf (sb + 416) = 1#64) := by
  intro pnew
  have hjk : j < k := lt_of_lt_of_le hj_hi ctx.hck
  have hp_idx : (4 < 5 ∧ j + 1 < k) ∨ (4 = 4 ∧ j + 1 = k) := by omega
  have hL30 := ctx.hL30; have hk33 := ctx.hk33; have hdet := ctx.hdet
  have hh_lt := ctx.hhdr.lt_pow64
  have htb_lt : tb + 47 * (8 * L) ≤ 2 ^ 64 := by have := ctx.htb.lt_pow64; nlinarith
  have hm_lt : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by have := ctx.hm.lt_pow64; nlinarith
  have he_lt : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by have := ctx.he.lt_pow64; nlinarith
  have h408r := ctx.hhdr.slot (off := 51) (by decide)
  have h408w := ctx.hhdr.slot (off := 51) (by decide)
  have h416w := ctx.hhdr.slot (off := 52) (by decide)
  have h264r := ctx.hhdr.slot (off := 33) (by decide)
  have h312r := ctx.hhdr.slot (off := 39) (by decide)
  have hda_pos : 0 < bD (gramMat B) a := bD_gram_pos B hdet (by omega)
  have hdj_pos : 0 < bD (gramMat B) j := bD_gram_pos B hdet (by omega)
  have hdjp1_pos : 0 < bD (gramMat B) (j + 1) := bD_gram_pos B hdet (by omega)
  have htot_nn : 0 ≤ pjp1 * bD (gramMat B) j + num * num :=
    add_nonneg (mul_nonneg hpjp1_nn hdj_pos.le) (mul_self_nonneg num)
  have hpnew_nn : 0 ≤ pnew := Int.ediv_nonneg htot_nn hdjp1_pos.le
  -- 1652..1666: tb[33] := P[j+1] * tb[44]
  have hp1_ge := eAddr_ge eBase k L 4 (j + 1)
  have hp1_le := eAddr_le_end (eBase := eBase) (L := L) hp_idx
  obtain ⟨m1, rm1, hpcm1, hmm1, hx5_m1, hrm1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1652) (addr := sb + 408) (by omega) hpc dec_1652 (by rw [hinv.2.2.2.2.1, show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
  obtain ⟨m2, rm2, hpcm2, hmm2, hx5_m2, hrm2⟩ := step_alu_ex (regions := regions) (s := m1) (idx := 1653) (rd := .x5) (val := BitVec.ofNat 64 (j + 1)) (by omega) hpcm1 dec_1653 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_m1, h408, bv64_add_one (by omega)]) (by decide)
  obtain ⟨m3, rm3, hpcm3, hmm3, hx28_m3, hrm3⟩ := step_alu_ex (regions := regions) (s := m2) (idx := 1654) (rd := .x28) (val := 4#64) (by omega) hpcm2 dec_1654 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨m4, rm4, hpcm4, hmm4, hx28_m4, hrm4⟩ := step_alu_ex (regions := regions) (s := m3) (idx := 1655) (rd := .x28) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 k) (by omega) hpcm3 dec_1655 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m3, (hrm3 .x8 (by decide)).trans ((hrm2 .x8 (by decide)).trans ((hrm1 .x8 (by decide)).trans hinv.1))]) (by decide)
  obtain ⟨m5, rm5, hpcm5, hmm5, hx28_m5, hrm5⟩ := step_alu_ex (regions := regions) (s := m4) (idx := 1656) (rd := .x28) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 k + BitVec.ofNat 64 (j + 1)) (by omega) hpcm4 dec_1656 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m4, (hrm4 .x5 (by decide)).trans ((hrm3 .x5 (by decide)).trans hx5_m2)]) (by decide)
  obtain ⟨m6, rm6, hpcm6, hmm6, hx28_m6, hrm6⟩ := step_alu_ex (regions := regions) (s := m5) (idx := 1657) (rd := .x28) (val := (BitVec.ofNat 64 4 * BitVec.ofNat 64 k + BitVec.ofNat 64 (j + 1)) * BitVec.ofNat 64 (8 * L)) (by omega) hpcm5 dec_1657 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m5, (hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans hinv.2.2.1))))]) (by decide)
  obtain ⟨m7, rm7, hpcm7, hmm7, hx11_m7, hrm7⟩ := step_alu_ex (regions := regions) (s := m6) (idx := 1658) (rd := .x11) (val := BitVec.ofNat 64 (eAddr eBase k L 4 (j + 1))) (by omega) hpcm6 dec_1658 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm6 .x23 (by decide)).trans ((hrm5 .x23 (by decide)).trans ((hrm4 .x23 (by decide)).trans ((hrm3 .x23 (by decide)).trans ((hrm2 .x23 (by decide)).trans ((hrm1 .x23 (by decide)).trans hinv.2.2.2.2.2.2.1))))), hx28_m6, pe_bv64_eAddr_eq (by unfold eAddr at hp1_le; omega)]) (by decide)
  obtain ⟨m8, rm8, hpcm8, hmm8, hx10_m8, hrm8⟩ := step_alu_ex (regions := regions) (s := m7) (idx := 1659) (rd := .x10) (val := 33#64) (by omega) hpcm7 dec_1659 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨m9, rm9, hpcm9, hmm9, hx10_m9, hrm9⟩ := step_alu_ex (regions := regions) (s := m8) (idx := 1660) (rd := .x10) (val := BitVec.ofNat 64 33 * BitVec.ofNat 64 (8 * L)) (by omega) hpcm8 dec_1660 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_m8, (hrm8 .x18 (by decide)).trans ((hrm7 .x18 (by decide)).trans ((hrm6 .x18 (by decide)).trans ((hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans hinv.2.2.1)))))))]) (by decide)
  obtain ⟨m10, rm10, hpcm10, hmm10, hx10_m10, hrm10⟩ := step_alu_ex (regions := regions) (s := m9) (idx := 1661) (rd := .x10) (val := BitVec.ofNat 64 (tb + 33 * (8 * L))) (by omega) hpcm9 dec_1661 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm9 .x22 (by decide)).trans ((hrm8 .x22 (by decide)).trans ((hrm7 .x22 (by decide)).trans ((hrm6 .x22 (by decide)).trans ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans hinv.2.2.2.2.2.1)))))))), hx10_m9, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨m11, rm11, hpcm11, hmm11, hx12_m11, hrm11⟩ := step_alu_ex (regions := regions) (s := m10) (idx := 1662) (rd := .x12) (val := 44#64) (by omega) hpcm10 dec_1662 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨m12, rm12, hpcm12, hmm12, hx12_m12, hrm12⟩ := step_alu_ex (regions := regions) (s := m11) (idx := 1663) (rd := .x12) (val := BitVec.ofNat 64 44 * BitVec.ofNat 64 (8 * L)) (by omega) hpcm11 dec_1663 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_m11, (hrm11 .x18 (by decide)).trans ((hrm10 .x18 (by decide)).trans ((hrm9 .x18 (by decide)).trans ((hrm8 .x18 (by decide)).trans ((hrm7 .x18 (by decide)).trans ((hrm6 .x18 (by decide)).trans ((hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans hinv.2.2.1))))))))))]) (by decide)
  obtain ⟨m13, rm13, hpcm13, hmm13, hx12_m13, hrm13⟩ := step_alu_ex (regions := regions) (s := m12) (idx := 1664) (rd := .x12) (val := BitVec.ofNat 64 (tb + 44 * (8 * L))) (by omega) hpcm12 dec_1664 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm12 .x22 (by decide)).trans ((hrm11 .x22 (by decide)).trans ((hrm10 .x22 (by decide)).trans ((hrm9 .x22 (by decide)).trans ((hrm8 .x22 (by decide)).trans ((hrm7 .x22 (by decide)).trans ((hrm6 .x22 (by decide)).trans ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans hinv.2.2.2.2.2.1))))))))))), hx12_m12, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨m14, rm14, hpcm14, hmm14, hx13_m14, hrm14⟩ := step_alu_ex (regions := regions) (s := m13) (idx := 1665) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcm13 dec_1665 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm13 .x9 (by decide)).trans ((hrm12 .x9 (by decide)).trans ((hrm11 .x9 (by decide)).trans ((hrm10 .x9 (by decide)).trans ((hrm9 .x9 (by decide)).trans ((hrm8 .x9 (by decide)).trans ((hrm7 .x9 (by decide)).trans ((hrm6 .x9 (by decide)).trans ((hrm5 .x9 (by decide)).trans ((hrm4 .x9 (by decide)).trans ((hrm3 .x9 (by decide)).trans ((hrm2 .x9 (by decide)).trans ((hrm1 .x9 (by decide)).trans hinv.2.1)))))))))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨m15, rm15, hpcm15, hmm15, hx1_m15, hrm15⟩ := step_jal_ex (regions := regions) (s := m14) (idx := 1666) (target := lbl_bi_mul_s) (by omega) hpcm14 dec_1666 (pc_jal_bwd (off := 2091564) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_s])) (by decide)
  have hmm15_s : m15.mem = s.mem := hmm15.trans (hmm14.trans (hmm13.trans (hmm12.trans (hmm11.trans (hmm10.trans (hmm9.trans (hmm8.trans (hmm7.trans (hmm6.trans (hmm5.trans (hmm4.trans (hmm3.trans (hmm2.trans hmm1)))))))))))))
  obtain ⟨pm1, rpm1, hpcpm1, hregpm1, hmempm1, hmulpm1⟩ :=
    run_bi_mul_s (pe_slot_buf ctx.htb (slot := 33) (w := 2) (by omega))
      (eAddr_buf ctx.he hp_idx).toRead (pe_slot_buf1 ctx.htb (slot := 44) (by omega)).toRead
      (pe_slot_buf1 ctx.htb (slot := 9) (by omega)) (pe_slot_buf1 ctx.htb (slot := 10) (by omega))
      ctx.hhdr.toHdrOk (by omega) (by omega) (by omega) (Or.inr (by omega))
      (ctx.he_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
      (Or.inl (by omega))
      (Or.inl (by omega))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.he_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      hpcm15 hx1_m15
      ((hrm15 .x10 (by decide)).trans ((hrm14 .x10 (by decide)).trans ((hrm13 .x10 (by decide)).trans ((hrm12 .x10 (by decide)).trans ((hrm11 .x10 (by decide)).trans hx10_m10)))))
      ((hrm15 .x11 (by decide)).trans ((hrm14 .x11 (by decide)).trans ((hrm13 .x11 (by decide)).trans ((hrm12 .x11 (by decide)).trans ((hrm11 .x11 (by decide)).trans ((hrm10 .x11 (by decide)).trans ((hrm9 .x11 (by decide)).trans ((hrm8 .x11 (by decide)).trans hx11_m7))))))))
      ((hrm15 .x12 (by decide)).trans ((hrm14 .x12 (by decide)).trans hx12_m13))
      ((hrm15 .x13 (by decide)).trans hx13_m14)
      ((hrm15 .x18 (by decide)).trans ((hrm14 .x18 (by decide)).trans ((hrm13 .x18 (by decide)).trans ((hrm12 .x18 (by decide)).trans ((hrm11 .x18 (by decide)).trans ((hrm10 .x18 (by decide)).trans ((hrm9 .x18 (by decide)).trans ((hrm8 .x18 (by decide)).trans ((hrm7 .x18 (by decide)).trans ((hrm6 .x18 (by decide)).trans ((hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans hinv.2.2.1)))))))))))))))
      ((hrm15 .x21 (by decide)).trans ((hrm14 .x21 (by decide)).trans ((hrm13 .x21 (by decide)).trans ((hrm12 .x21 (by decide)).trans ((hrm11 .x21 (by decide)).trans ((hrm10 .x21 (by decide)).trans ((hrm9 .x21 (by decide)).trans ((hrm8 .x21 (by decide)).trans ((hrm7 .x21 (by decide)).trans ((hrm6 .x21 (by decide)).trans ((hrm5 .x21 (by decide)).trans ((hrm4 .x21 (by decide)).trans ((hrm3 .x21 (by decide)).trans ((hrm2 .x21 (by decide)).trans ((hrm1 .x21 (by decide)).trans hinv.2.2.2.2.1)))))))))))))))
      ((hrm15 .x22 (by decide)).trans ((hrm14 .x22 (by decide)).trans ((hrm13 .x22 (by decide)).trans ((hrm12 .x22 (by decide)).trans ((hrm11 .x22 (by decide)).trans ((hrm10 .x22 (by decide)).trans ((hrm9 .x22 (by decide)).trans ((hrm8 .x22 (by decide)).trans ((hrm7 .x22 (by decide)).trans ((hrm6 .x22 (by decide)).trans ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans hinv.2.2.2.2.2.1)))))))))))))))
  have h33_pm1 : getS pm1 (tb + 33 * (8 * L)) (2 * L) = pjp1 * bD (gramMat B) j := by
    rw [hmulpm1, (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmm15_s]).trans hpjp1,
        (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmm15_s]).trans hdj]
  have hcs_pm1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → pm1.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregpm1 r hr).trans ((hrm15 r h1).trans ((hrm14 r hn.2.2.2.2.1).trans ((hrm13 r hn.2.2.2.1).trans ((hrm12 r hn.2.2.2.1).trans ((hrm11 r hn.2.2.2.1).trans ((hrm10 r hn.2.1).trans ((hrm9 r hn.2.1).trans ((hrm8 r hn.2.1).trans ((hrm7 r hn.2.2.1).trans ((hrm6 r hn.2.2.2.2.2).trans ((hrm5 r hn.2.2.2.2.2).trans ((hrm4 r hn.2.2.2.2.2).trans ((hrm3 r hn.2.2.2.2.2).trans ((hrm2 r hn.1).trans ((hrm1 r hn.1).trans rfl)))))))))))))))
  have hmem_pm1_s : MemExcept s pm1 (PrimalEnumTmpMod L sb tb) :=
    (MemExcept.of_mem_eq hmm15_s _).trans (hmempm1.mono fun _ ha => pe_muls_tmpMod ctx.htb_hdr (Or.inr (Or.inr ⟨by omega, by omega⟩)) ha)
  have hinv_pm1 := peInv_preserve_tmp ctx hinv hcs_pm1 hmem_pm1_s
  -- 1667..1675: tb[33] := tb[33] + tb[22] (2*L)
  obtain ⟨a1, ra1, hpca1, hma1, hx10_a1, hra1⟩ := step_alu_ex (regions := regions) (s := pm1) (idx := 1667) (rd := .x10) (val := 33#64) (by omega) hpcpm1 dec_1667 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx10_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 1668) (rd := .x10) (val := BitVec.ofNat 64 33 * BitVec.ofNat 64 (8 * L)) (by omega) hpca1 dec_1668 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_a1, (hra1 .x18 (by decide)).trans hinv_pm1.2.2.1]) (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx10_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 1669) (rd := .x10) (val := BitVec.ofNat 64 (tb + 33 * (8 * L))) (by omega) hpca2 dec_1669 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans hinv_pm1.2.2.2.2.2.1), hx10_a2, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx11_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 1670) (rd := .x11) (val := BitVec.ofNat 64 (tb + 33 * (8 * L))) (by omega) hpca3 dec_1670 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_a3, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨a5, ra5, hpca5, hma5, hx12_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 1671) (rd := .x12) (val := 22#64) (by omega) hpca4 dec_1671 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨a6, ra6, hpca6, hma6, hx12_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 1672) (rd := .x12) (val := BitVec.ofNat 64 22 * BitVec.ofNat 64 (8 * L)) (by omega) hpca5 dec_1672 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_a5, (hra5 .x18 (by decide)).trans ((hra4 .x18 (by decide)).trans ((hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18 (by decide)).trans hinv_pm1.2.2.1))))]) (by decide)
  obtain ⟨a7, ra7, hpca7, hma7, hx12_a7, hra7⟩ := step_alu_ex (regions := regions) (s := a6) (idx := 1673) (rd := .x12) (val := BitVec.ofNat 64 (tb + 22 * (8 * L))) (by omega) hpca6 dec_1673 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra6 .x22 (by decide)).trans ((hra5 .x22 (by decide)).trans ((hra4 .x22 (by decide)).trans ((hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans hinv_pm1.2.2.2.2.2.1))))), hx12_a6, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨a8, ra8, hpca8, hma8, hx13_a8, hra8⟩ := step_alu_ex (regions := regions) (s := a7) (idx := 1674) (rd := .x13) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpca7 dec_1674 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra7 .x9 (by decide)).trans ((hra6 .x9 (by decide)).trans ((hra5 .x9 (by decide)).trans ((hra4 .x9 (by decide)).trans ((hra3 .x9 (by decide)).trans ((hra2 .x9 (by decide)).trans ((hra1 .x9 (by decide)).trans hinv_pm1.2.1)))))), (by apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega : BitVec.ofNat 64 L <<< (1 : BitVec 6).toNat = BitVec.ofNat 64 (2 * L))]) (by decide)
  obtain ⟨a9, ra9, hpca9, hma9, hx1_a9, hra9⟩ := step_jal_ex (regions := regions) (s := a8) (idx := 1675) (target := lbl_bi_add) (by omega) hpca8 dec_1675 (pc_jal_bwd (off := 2090984) (by decide) (by decide) (by omega) (by simp [lbl_bi_add])) (by decide)
  have hma9_pm1 : a9.mem = pm1.mem := hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))))
  obtain ⟨ad, rad, hpcad, hregad, hmemad, hUad⟩ :=
    run_bi_add (pe_slot_buf ctx.htb (slot := 33) (w := 2) (by omega))
      (pe_slot_buf ctx.htb (slot := 33) (w := 2) (by omega)).toRead
      (pe_slot_buf ctx.htb (slot := 22) (w := 2) (by omega)).toRead
      (Or.inl rfl) (Or.inr (Or.inr (by omega))) (by omega) (by omega) hpca9 hx1_a9
      ((hra9 .x10 (by decide)).trans ((hra8 .x10 (by decide)).trans ((hra7 .x10 (by decide)).trans ((hra6 .x10 (by decide)).trans ((hra5 .x10 (by decide)).trans ((hra4 .x10 (by decide)).trans hx10_a3))))))
      ((hra9 .x11 (by decide)).trans ((hra8 .x11 (by decide)).trans ((hra7 .x11 (by decide)).trans ((hra6 .x11 (by decide)).trans ((hra5 .x11 (by decide)).trans hx11_a4)))))
      ((hra9 .x12 (by decide)).trans ((hra8 .x12 (by decide)).trans hx12_a7))
      ((hra9 .x13 (by decide)).trans hx13_a8)
  have htot_ad : getS ad (tb + 33 * (8 * L)) (2 * L) = pjp1 * bD (gramMat B) j + num * num := by
    have h33 : getS a9 (tb + 33 * (8 * L)) (2 * L) = pjp1 * bD (gramMat B) j := (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hma9_pm1]).trans h33_pm1
    have h22 : getS a9 (tb + 22 * (8 * L)) (2 * L) = num * num := by
      rw [show getS a9 _ (2 * L) = getS s _ (2 * L) from getS_congr fun l hl => by
        rw [pe_rdW_of_mem_eq (s1 := a9) (s2 := pm1) (by simp [hma9_pm1]),
            hmempm1 _ (by omega) (by rintro (h|h|h) <;> [simp only [InRange] at h; exact ctx.htb_hdr.elim (fun h1 => by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega) (fun h1 => by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega); simp only [InRange] at h] <;> omega),
            pe_rdW_of_mem_eq (s1 := m15) (s2 := s) (by simp [hmm15_s])], hnsq]
    exact (pe_getS_add_eq (by omega) hUad (by rw [h33, h22]; omega) (by rw [h33, h22]; omega)).trans (by rw [h33, h22])
  have hcs_ad : ∀ r, IsCalleeSaved r → r ≠ .x1 → ad.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregad r hn.1).trans ((hra9 r h1).trans ((hra8 r hn.2.2.2.2).trans ((hra7 r hn.2.2.2.1).trans ((hra6 r hn.2.2.2.1).trans ((hra5 r hn.2.2.2.1).trans ((hra4 r hn.2.2.1).trans ((hra3 r hn.2.1).trans ((hra2 r hn.2.1).trans ((hra1 r hn.2.1).trans (hcs_pm1 r hr h1))))))))))
  have hmem_ad_s : MemExcept s ad (PrimalEnumTmpMod L sb tb) :=
    hmem_pm1_s.trans ((MemExcept.of_mem_eq hma9_pm1 _).trans (MemExcept.of_memOnlyIn hmemad fun _ h1 h2 => pe_tb_tmpMod33 ctx.htb_hdr (by omega) (by omega)))
  have hinv_ad := peInv_preserve_tmp ctx hinv hcs_ad hmem_ad_s
  have h408_ad : rdW ad (sb + 408) = BitVec.ofNat 64 j := by
    rw [hmemad.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
        pe_rdW_of_mem_eq (s1 := a9) (s2 := pm1) (by simp [hma9_pm1]),
        hmempm1 _ (by omega) (by rintro (h|h|h) <;> [exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); (have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega); exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega)]),
        pe_rdW_of_mem_eq (s1 := m15) (s2 := s) (by simp [hmm15_s]), h408]
  -- 1676..1692: tb[4] := sdiv_pos(tb[33], M[j][j], tb[6])
  have htri_j_le := triAddr_le_end (mBase := mBase) (L := L) hjk le_rfl
  have htri_j_ge := triAddr_ge mBase L j j
  obtain ⟨d1, rd1, hpcd1, hmd1, hx5_d1, hrd1⟩ := step_ld_ex (regions := regions) (s := ad) (idx := 1676) (addr := sb + 408) (by omega) hpcad dec_1676 (by rw [hinv_ad.2.2.2.2.1, show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
  obtain ⟨d2, rd2, hpcd2, hmd2, hx28_d2, hrd2⟩ := step_alu_ex (regions := regions) (s := d1) (idx := 1677) (rd := .x28) (val := BitVec.ofNat 64 j + 1#64) (by omega) hpcd1 dec_1677 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_d1, h408_ad]; rfl) (by decide)
  obtain ⟨d3, rd3, hpcd3, hmd3, hx28_d3, hrd3⟩ := step_alu_ex (regions := regions) (s := d2) (idx := 1678) (rd := .x28) (val := BitVec.ofNat 64 j * (BitVec.ofNat 64 j + 1#64)) (by omega) hpcd2 dec_1678 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrd2 .x5 (by decide)).trans (hx5_d1.trans h408_ad), hx28_d2]) (by decide)
  obtain ⟨d4, rd4, hpcd4, hmd4, hx28_d4, hrd4⟩ := step_alu_ex (regions := regions) (s := d3) (idx := 1679) (rd := .x28) (val := BitVec.ofNat 64 (j * (j + 1) / 2)) (by omega) hpcd3 dec_1679 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_d3]; rw [show BitVec.toNat (1 : BitVec 6) = 1 by decide]; congr 2; exact pe_bv64_tri_idx (m := j) (by omega)) (by decide)
  obtain ⟨d5, rd5, hpcd5, hmd5, hx28_d5, hrd5⟩ := step_alu_ex (regions := regions) (s := d4) (idx := 1680) (rd := .x28) (val := BitVec.ofNat 64 (j * (j + 1) / 2) + BitVec.ofNat 64 j) (by omega) hpcd4 dec_1680 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_d4, (hrd4 .x5 (by decide)).trans ((hrd3 .x5 (by decide)).trans ((hrd2 .x5 (by decide)).trans (hx5_d1.trans h408_ad)))]) (by decide)
  obtain ⟨d6, rd6, hpcd6, hmd6, hx28_d6, hrd6⟩ := step_alu_ex (regions := regions) (s := d5) (idx := 1681) (rd := .x28) (val := (BitVec.ofNat 64 (j * (j + 1) / 2) + BitVec.ofNat 64 j) * BitVec.ofNat 64 (8 * L)) (by omega) hpcd5 dec_1681 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_d5, (hrd5 .x18 (by decide)).trans ((hrd4 .x18 (by decide)).trans ((hrd3 .x18 (by decide)).trans ((hrd2 .x18 (by decide)).trans ((hrd1 .x18 (by decide)).trans hinv_ad.2.2.1))))]) (by decide)
  obtain ⟨d7, rd7, hpcd7, hmd7, hx13_d7, hrd7⟩ := step_alu_ex (regions := regions) (s := d6) (idx := 1682) (rd := .x13) (val := BitVec.ofNat 64 (triAddr mBase L j j)) (by omega) hpcd6 dec_1682 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrd6 .x24 (by decide)).trans ((hrd5 .x24 (by decide)).trans ((hrd4 .x24 (by decide)).trans ((hrd3 .x24 (by decide)).trans ((hrd2 .x24 (by decide)).trans ((hrd1 .x24 (by decide)).trans hinv_ad.2.2.2.2.2.2.2.1))))), hx28_d6, pe_bv64_tri_addr (by unfold triAddr triIdx at htri_j_le; omega)]) (by decide)
  obtain ⟨d8, rd8, hpcd8, hmd8, hx10_d8, hrd8⟩ := step_alu_ex (regions := regions) (s := d7) (idx := 1683) (rd := .x10) (val := 4#64) (by omega) hpcd7 dec_1683 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨d9, rd9, hpcd9, hmd9, hx10_d9, hrd9⟩ := step_alu_ex (regions := regions) (s := d8) (idx := 1684) (rd := .x10) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 (8 * L)) (by omega) hpcd8 dec_1684 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_d8, (hrd8 .x18 (by decide)).trans ((hrd7 .x18 (by decide)).trans ((hrd6 .x18 (by decide)).trans ((hrd5 .x18 (by decide)).trans ((hrd4 .x18 (by decide)).trans ((hrd3 .x18 (by decide)).trans ((hrd2 .x18 (by decide)).trans ((hrd1 .x18 (by decide)).trans hinv_ad.2.2.1)))))))]) (by decide)
  obtain ⟨d10, rd10, hpcd10, hmd10, hx10_d10, hrd10⟩ := step_alu_ex (regions := regions) (s := d9) (idx := 1685) (rd := .x10) (val := BitVec.ofNat 64 (tb + 4 * (8 * L))) (by omega) hpcd9 dec_1685 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrd9 .x22 (by decide)).trans ((hrd8 .x22 (by decide)).trans ((hrd7 .x22 (by decide)).trans ((hrd6 .x22 (by decide)).trans ((hrd5 .x22 (by decide)).trans ((hrd4 .x22 (by decide)).trans ((hrd3 .x22 (by decide)).trans ((hrd2 .x22 (by decide)).trans ((hrd1 .x22 (by decide)).trans hinv_ad.2.2.2.2.2.1)))))))), hx10_d9, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨d11, rd11, hpcd11, hmd11, hx11_d11, hrd11⟩ := step_alu_ex (regions := regions) (s := d10) (idx := 1686) (rd := .x11) (val := 6#64) (by omega) hpcd10 dec_1686 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨d12, rd12, hpcd12, hmd12, hx11_d12, hrd12⟩ := step_alu_ex (regions := regions) (s := d11) (idx := 1687) (rd := .x11) (val := BitVec.ofNat 64 6 * BitVec.ofNat 64 (8 * L)) (by omega) hpcd11 dec_1687 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_d11, (hrd11 .x18 (by decide)).trans ((hrd10 .x18 (by decide)).trans ((hrd9 .x18 (by decide)).trans ((hrd8 .x18 (by decide)).trans ((hrd7 .x18 (by decide)).trans ((hrd6 .x18 (by decide)).trans ((hrd5 .x18 (by decide)).trans ((hrd4 .x18 (by decide)).trans ((hrd3 .x18 (by decide)).trans ((hrd2 .x18 (by decide)).trans ((hrd1 .x18 (by decide)).trans hinv_ad.2.2.1))))))))))]) (by decide)
  obtain ⟨d13, rd13, hpcd13, hmd13, hx11_d13, hrd13⟩ := step_alu_ex (regions := regions) (s := d12) (idx := 1688) (rd := .x11) (val := BitVec.ofNat 64 (tb + 6 * (8 * L))) (by omega) hpcd12 dec_1688 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrd12 .x22 (by decide)).trans ((hrd11 .x22 (by decide)).trans ((hrd10 .x22 (by decide)).trans ((hrd9 .x22 (by decide)).trans ((hrd8 .x22 (by decide)).trans ((hrd7 .x22 (by decide)).trans ((hrd6 .x22 (by decide)).trans ((hrd5 .x22 (by decide)).trans ((hrd4 .x22 (by decide)).trans ((hrd3 .x22 (by decide)).trans ((hrd2 .x22 (by decide)).trans ((hrd1 .x22 (by decide)).trans hinv_ad.2.2.2.2.2.1))))))))))), hx11_d12, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨d14, rd14, hpcd14, hmd14, hx12_d14, hrd14⟩ := step_alu_ex (regions := regions) (s := d13) (idx := 1689) (rd := .x12) (val := 33#64) (by omega) hpcd13 dec_1689 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨d15, rd15, hpcd15, hmd15, hx12_d15, hrd15⟩ := step_alu_ex (regions := regions) (s := d14) (idx := 1690) (rd := .x12) (val := BitVec.ofNat 64 33 * BitVec.ofNat 64 (8 * L)) (by omega) hpcd14 dec_1690 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_d14, (hrd14 .x18 (by decide)).trans ((hrd13 .x18 (by decide)).trans ((hrd12 .x18 (by decide)).trans ((hrd11 .x18 (by decide)).trans ((hrd10 .x18 (by decide)).trans ((hrd9 .x18 (by decide)).trans ((hrd8 .x18 (by decide)).trans ((hrd7 .x18 (by decide)).trans ((hrd6 .x18 (by decide)).trans ((hrd5 .x18 (by decide)).trans ((hrd4 .x18 (by decide)).trans ((hrd3 .x18 (by decide)).trans ((hrd2 .x18 (by decide)).trans ((hrd1 .x18 (by decide)).trans hinv_ad.2.2.1)))))))))))))]) (by decide)
  obtain ⟨d16, rd16, hpcd16, hmd16, hx12_d16, hrd16⟩ := step_alu_ex (regions := regions) (s := d15) (idx := 1691) (rd := .x12) (val := BitVec.ofNat 64 (tb + 33 * (8 * L))) (by omega) hpcd15 dec_1691 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrd15 .x22 (by decide)).trans ((hrd14 .x22 (by decide)).trans ((hrd13 .x22 (by decide)).trans ((hrd12 .x22 (by decide)).trans ((hrd11 .x22 (by decide)).trans ((hrd10 .x22 (by decide)).trans ((hrd9 .x22 (by decide)).trans ((hrd8 .x22 (by decide)).trans ((hrd7 .x22 (by decide)).trans ((hrd6 .x22 (by decide)).trans ((hrd5 .x22 (by decide)).trans ((hrd4 .x22 (by decide)).trans ((hrd3 .x22 (by decide)).trans ((hrd2 .x22 (by decide)).trans ((hrd1 .x22 (by decide)).trans hinv_ad.2.2.2.2.2.1)))))))))))))), hx12_d15, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨d17, rd17, hpcd17, hmd17, hx1_d17, hrd17⟩ := step_jal_ex (regions := regions) (s := d16) (idx := 1692) (target := lbl_bi_sdiv_pos) (by omega) hpcd16 dec_1692 (pc_jal_bwd (off := 2092096) (by decide) (by decide) (by omega) (by simp [lbl_bi_sdiv_pos])) (by decide)
  have hmd17_ad : d17.mem = ad.mem := hmd17.trans (hmd16.trans (hmd15.trans (hmd14.trans (hmd13.trans (hmd12.trans (hmd11.trans (hmd10.trans (hmd9.trans (hmd8.trans (hmd7.trans (hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans hmd1)))))))))))))))
  have hd_d17 : getS d17 (triAddr mBase L j j) L = bD (gramMat B) (j + 1) :=
    (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmd17_ad]).trans ((hinv_ad.2.2.2.2.2.2.2.2.2.2.2.2 j j hjk le_rfl).trans (minorB_diag (gramMat B) hjk))
  have htot_d17 : getS d17 (tb + 33 * (8 * L)) (2 * L) = pjp1 * bD (gramMat B) j + num * num :=
    (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmd17_ad]).trans htot_ad
  obtain ⟨sd, rsd, hpcsd, hregsd, hmemsd, hdiv_sd, hrem_abs, hrem_nn, _⟩ :=
    run_bi_sdiv_pos (pe_slot_buf ctx.htb (slot := 4) (w := 2) (by omega))
      (pe_slot_buf ctx.htb (slot := 6) (w := 2) (by omega) |>.sub (off := 0) (n := L + 1) (by omega) |> fun h => by simpa using h)
      (pe_slot_buf ctx.htb (slot := 33) (w := 2) (by omega)).toRead
      (triAddr_buf ctx.hm hjk le_rfl)
      (pe_slot_buf ctx.htb (slot := 11) (w := 2) (by omega))
      ctx.hhdr.toHdrOk (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega))
      (ctx.hm_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
      (Or.inl (by omega))
      (ctx.hm_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
      (ctx.hm_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.hm_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (by rw [hd_d17]; exact hdjp1_pos)
      (by rw [htot_d17]; exact lt_of_lt_of_le (neg_lt_zero.mpr (by positivity)) htot_nn)
      hpcd17 hx1_d17
      ((hrd17 .x10 (by decide)).trans ((hrd16 .x10 (by decide)).trans ((hrd15 .x10 (by decide)).trans ((hrd14 .x10 (by decide)).trans ((hrd13 .x10 (by decide)).trans ((hrd12 .x10 (by decide)).trans ((hrd11 .x10 (by decide)).trans hx10_d10)))))))
      ((hrd17 .x11 (by decide)).trans ((hrd16 .x11 (by decide)).trans ((hrd15 .x11 (by decide)).trans ((hrd14 .x11 (by decide)).trans hx11_d13))))
      ((hrd17 .x12 (by decide)).trans hx12_d16)
      ((hrd17 .x13 (by decide)).trans ((hrd16 .x13 (by decide)).trans ((hrd15 .x13 (by decide)).trans ((hrd14 .x13 (by decide)).trans ((hrd13 .x13 (by decide)).trans ((hrd12 .x13 (by decide)).trans ((hrd11 .x13 (by decide)).trans ((hrd10 .x13 (by decide)).trans ((hrd9 .x13 (by decide)).trans ((hrd8 .x13 (by decide)).trans hx13_d7))))))))))
      ((hrd17 .x18 (by decide)).trans ((hrd16 .x18 (by decide)).trans ((hrd15 .x18 (by decide)).trans ((hrd14 .x18 (by decide)).trans ((hrd13 .x18 (by decide)).trans ((hrd12 .x18 (by decide)).trans ((hrd11 .x18 (by decide)).trans ((hrd10 .x18 (by decide)).trans ((hrd9 .x18 (by decide)).trans ((hrd8 .x18 (by decide)).trans ((hrd7 .x18 (by decide)).trans ((hrd6 .x18 (by decide)).trans ((hrd5 .x18 (by decide)).trans ((hrd4 .x18 (by decide)).trans ((hrd3 .x18 (by decide)).trans ((hrd2 .x18 (by decide)).trans ((hrd1 .x18 (by decide)).trans hinv_ad.2.2.1)))))))))))))))))
      ((hrd17 .x9 (by decide)).trans ((hrd16 .x9 (by decide)).trans ((hrd15 .x9 (by decide)).trans ((hrd14 .x9 (by decide)).trans ((hrd13 .x9 (by decide)).trans ((hrd12 .x9 (by decide)).trans ((hrd11 .x9 (by decide)).trans ((hrd10 .x9 (by decide)).trans ((hrd9 .x9 (by decide)).trans ((hrd8 .x9 (by decide)).trans ((hrd7 .x9 (by decide)).trans ((hrd6 .x9 (by decide)).trans ((hrd5 .x9 (by decide)).trans ((hrd4 .x9 (by decide)).trans ((hrd3 .x9 (by decide)).trans ((hrd2 .x9 (by decide)).trans ((hrd1 .x9 (by decide)).trans hinv_ad.2.1)))))))))))))))))
      ((hrd17 .x21 (by decide)).trans ((hrd16 .x21 (by decide)).trans ((hrd15 .x21 (by decide)).trans ((hrd14 .x21 (by decide)).trans ((hrd13 .x21 (by decide)).trans ((hrd12 .x21 (by decide)).trans ((hrd11 .x21 (by decide)).trans ((hrd10 .x21 (by decide)).trans ((hrd9 .x21 (by decide)).trans ((hrd8 .x21 (by decide)).trans ((hrd7 .x21 (by decide)).trans ((hrd6 .x21 (by decide)).trans ((hrd5 .x21 (by decide)).trans ((hrd4 .x21 (by decide)).trans ((hrd3 .x21 (by decide)).trans ((hrd2 .x21 (by decide)).trans ((hrd1 .x21 (by decide)).trans hinv_ad.2.2.2.2.1)))))))))))))))))
      ((hrd17 .x22 (by decide)).trans ((hrd16 .x22 (by decide)).trans ((hrd15 .x22 (by decide)).trans ((hrd14 .x22 (by decide)).trans ((hrd13 .x22 (by decide)).trans ((hrd12 .x22 (by decide)).trans ((hrd11 .x22 (by decide)).trans ((hrd10 .x22 (by decide)).trans ((hrd9 .x22 (by decide)).trans ((hrd8 .x22 (by decide)).trans ((hrd7 .x22 (by decide)).trans ((hrd6 .x22 (by decide)).trans ((hrd5 .x22 (by decide)).trans ((hrd4 .x22 (by decide)).trans ((hrd3 .x22 (by decide)).trans ((hrd2 .x22 (by decide)).trans ((hrd1 .x22 (by decide)).trans hinv_ad.2.2.2.2.2.1)))))))))))))))))
  have hpnew_sd_L : getS sd (tb + 4 * (8 * L)) L = pnew := by
    have h2L : getS sd (tb + 4 * (8 * L)) (2 * L) = pnew := by
      rw [htot_d17, hd_d17] at hdiv_sd
      obtain ⟨q, hq⟩ := hdiv
      have hr0 : getS sd (tb + 6 * (8 * L)) (L + 1) = 0 := by
        have hnn := hrem_nn (by rw [htot_d17]; exact htot_nn)
        have hlt := (abs_lt.mp (by rwa [hd_d17] at hrem_abs)).2
        have heq : bD (gramMat B) (j + 1) * (q - getS sd (tb + 4 * (8 * L)) (2 * L)) = getS sd (tb + 6 * (8 * L)) (L + 1) := by linarith only [hdiv_sd, hq]
        have hq0 : q - getS sd (tb + 4 * (8 * L)) (2 * L) = 0 := by nlinarith only [hdjp1_pos, hnn, hlt, heq]
        rw [hq0, mul_zero] at heq; exact heq.symm
      rw [hr0, add_zero] at hdiv_sd
      dsimp only [pnew]; rw [hq, Int.mul_ediv_cancel_left q hdjp1_pos.ne']
      exact mul_left_cancel₀ hdjp1_pos.ne' (hdiv_sd.symm.trans hq)
    exact (pe_getS_trunc_eq (by omega) (by rw [h2L]; omega) (by rw [h2L]; omega)).trans h2L
  have hcs_sd : ∀ r, IsCalleeSaved r → r ≠ .x1 → sd.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregsd r hr).trans ((hrd17 r h1).trans ((hrd16 r hn.2.2.2.1).trans ((hrd15 r hn.2.2.2.1).trans ((hrd14 r hn.2.2.2.1).trans ((hrd13 r hn.2.2.1).trans ((hrd12 r hn.2.2.1).trans ((hrd11 r hn.2.2.1).trans ((hrd10 r hn.2.1).trans ((hrd9 r hn.2.1).trans ((hrd8 r hn.2.1).trans ((hrd7 r hn.2.2.2.2.1).trans ((hrd6 r hn.2.2.2.2.2).trans ((hrd5 r hn.2.2.2.2.2).trans ((hrd4 r hn.2.2.2.2.2).trans ((hrd3 r hn.2.2.2.2.2).trans ((hrd2 r hn.2.2.2.2.2).trans ((hrd1 r hn.1).trans (hcs_ad r hr h1))))))))))))))))))
  have hmem_sd_s : MemExcept s sd (PrimalEnumTmpMod L sb tb) :=
    hmem_ad_s.trans ((MemExcept.of_mem_eq hmd17_ad _).trans (hmemsd.mono fun _ ha => pe_sdivMod_tmpMod (by omega) ctx.htb_hdr ha))
  have hinv_sd := peInv_preserve_tmp ctx hinv hcs_sd hmem_sd_s
  have h408_sd : rdW sd (sb + 408) = BitVec.ofNat 64 j := by
    rw [hmemsd _ (by omega) (by rintro (h|h|h|h) <;> [exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); (have ⟨_, _⟩ := pe_sdivHdr_bounds h; omega); exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega)]),
        pe_rdW_of_mem_eq (s1 := d17) (s2 := ad) (by simp [hmd17_ad]), h408_ad]
  -- 1693..1703: P[j] := tb[4]
  have hpj_ge := eAddr_ge eBase k L 4 j
  have hpj_le := eAddr_le_end (eBase := eBase) (L := L) (bank := 4) (Or.inl ⟨by decide, hjk⟩)
  obtain ⟨w1, rw1, hpcw1, hmw1, hx5_w1, hrw1⟩ := step_ld_ex (regions := regions) (s := sd) (idx := 1693) (addr := sb + 408) (by omega) hpcsd dec_1693 (by rw [hinv_sd.2.2.2.2.1, show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
  obtain ⟨w2, rw2, hpcw2, hmw2, hx28_w2, hrw2⟩ := step_alu_ex (regions := regions) (s := w1) (idx := 1694) (rd := .x28) (val := 4#64) (by omega) hpcw1 dec_1694 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨w3, rw3, hpcw3, hmw3, hx28_w3, hrw3⟩ := step_alu_ex (regions := regions) (s := w2) (idx := 1695) (rd := .x28) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 k) (by omega) hpcw2 dec_1695 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_w2, (hrw2 .x8 (by decide)).trans ((hrw1 .x8 (by decide)).trans hinv_sd.1)]) (by decide)
  obtain ⟨w4, rw4, hpcw4, hmw4, hx28_w4, hrw4⟩ := step_alu_ex (regions := regions) (s := w3) (idx := 1696) (rd := .x28) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) (by omega) hpcw3 dec_1696 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_w3, (hrw3 .x5 (by decide)).trans ((hrw2 .x5 (by decide)).trans (hx5_w1.trans h408_sd))]) (by decide)
  obtain ⟨w5, rw5, hpcw5, hmw5, hx28_w5, hrw5⟩ := step_alu_ex (regions := regions) (s := w4) (idx := 1697) (rd := .x28) (val := (BitVec.ofNat 64 4 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) * BitVec.ofNat 64 (8 * L)) (by omega) hpcw4 dec_1697 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_w4, (hrw4 .x18 (by decide)).trans ((hrw3 .x18 (by decide)).trans ((hrw2 .x18 (by decide)).trans ((hrw1 .x18 (by decide)).trans hinv_sd.2.2.1)))]) (by decide)
  obtain ⟨w6, rw6, hpcw6, hmw6, hx10_w6, hrw6⟩ := step_alu_ex (regions := regions) (s := w5) (idx := 1698) (rd := .x10) (val := BitVec.ofNat 64 (eAddr eBase k L 4 j)) (by omega) hpcw5 dec_1698 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrw5 .x23 (by decide)).trans ((hrw4 .x23 (by decide)).trans ((hrw3 .x23 (by decide)).trans ((hrw2 .x23 (by decide)).trans ((hrw1 .x23 (by decide)).trans hinv_sd.2.2.2.2.2.2.1)))), hx28_w5, pe_bv64_eAddr_eq (by unfold eAddr at hpj_le; omega)]) (by decide)
  obtain ⟨w7, rw7, hpcw7, hmw7, hx11_w7, hrw7⟩ := step_alu_ex (regions := regions) (s := w6) (idx := 1699) (rd := .x11) (val := 4#64) (by omega) hpcw6 dec_1699 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨w8, rw8, hpcw8, hmw8, hx11_w8, hrw8⟩ := step_alu_ex (regions := regions) (s := w7) (idx := 1700) (rd := .x11) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 (8 * L)) (by omega) hpcw7 dec_1700 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_w7, (hrw7 .x18 (by decide)).trans ((hrw6 .x18 (by decide)).trans ((hrw5 .x18 (by decide)).trans ((hrw4 .x18 (by decide)).trans ((hrw3 .x18 (by decide)).trans ((hrw2 .x18 (by decide)).trans ((hrw1 .x18 (by decide)).trans hinv_sd.2.2.1))))))]) (by decide)
  obtain ⟨w9, rw9, hpcw9, hmw9, hx11_w9, hrw9⟩ := step_alu_ex (regions := regions) (s := w8) (idx := 1701) (rd := .x11) (val := BitVec.ofNat 64 (tb + 4 * (8 * L))) (by omega) hpcw8 dec_1701 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrw8 .x22 (by decide)).trans ((hrw7 .x22 (by decide)).trans ((hrw6 .x22 (by decide)).trans ((hrw5 .x22 (by decide)).trans ((hrw4 .x22 (by decide)).trans ((hrw3 .x22 (by decide)).trans ((hrw2 .x22 (by decide)).trans ((hrw1 .x22 (by decide)).trans hinv_sd.2.2.2.2.2.1))))))), hx11_w8, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨w10, rw10, hpcw10, hmw10, hx12_w10, hrw10⟩ := step_alu_ex (regions := regions) (s := w9) (idx := 1702) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpcw9 dec_1702 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrw9 .x9 (by decide)).trans ((hrw8 .x9 (by decide)).trans ((hrw7 .x9 (by decide)).trans ((hrw6 .x9 (by decide)).trans ((hrw5 .x9 (by decide)).trans ((hrw4 .x9 (by decide)).trans ((hrw3 .x9 (by decide)).trans ((hrw2 .x9 (by decide)).trans ((hrw1 .x9 (by decide)).trans hinv_sd.2.1)))))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨w11, rw11, hpcw11, hmw11, hx1_w11, hrw11⟩ := step_jal_ex (regions := regions) (s := w10) (idx := 1703) (target := lbl_bi_copy) (by omega) hpcw10 dec_1703 (pc_jal_bwd (off := 2090736) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hmw11_sd : w11.mem = sd.mem := hmw11.trans (hmw10.trans (hmw9.trans (hmw8.trans (hmw7.trans (hmw6.trans (hmw5.trans (hmw4.trans (hmw3.trans (hmw2.trans hmw1)))))))))
  obtain ⟨wc, rwc, hpcwc, hregwc, hmemwc, _, hSwc⟩ :=
    run_bi_copy (eAddr_buf ctx.he (Or.inl ⟨by decide, hjk⟩)) (pe_slot_buf1 ctx.htb (slot := 4) (by omega)).toRead
      (ctx.he_tb.elim (fun h => Or.inr (Or.inl (by omega))) (fun h => Or.inr (Or.inr (by omega))))
      (by omega) (by omega) hpcw11 hx1_w11
      ((hrw11 .x10 (by decide)).trans ((hrw10 .x10 (by decide)).trans ((hrw9 .x10 (by decide)).trans ((hrw8 .x10 (by decide)).trans ((hrw7 .x10 (by decide)).trans hx10_w6)))))
      ((hrw11 .x11 (by decide)).trans ((hrw10 .x11 (by decide)).trans hx11_w9))
      ((hrw11 .x12 (by decide)).trans hx12_w10)
  have hpnew_wc : peReadE wc eBase k L 4 j = pnew :=
    hSwc.trans ((getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmw11_sd]).trans hpnew_sd_L)
  have hcs_wc : ∀ r, IsCalleeSaved r → r ≠ .x1 → wc.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregwc r hn.1).trans ((hrw11 r h1).trans ((hrw10 r hn.2.2.2.2.1).trans ((hrw9 r hn.2.2.2.1).trans ((hrw8 r hn.2.2.2.1).trans ((hrw7 r hn.2.2.2.1).trans ((hrw6 r hn.2.2.1).trans ((hrw5 r hn.2.2.2.2.2).trans ((hrw4 r hn.2.2.2.2.2).trans ((hrw3 r hn.2.2.2.2.2).trans ((hrw2 r hn.2.2.2.2.2).trans ((hrw1 r hn.2.1).trans (hcs_sd r hr h1))))))))))))
  have hmem_wc_s : MemExcept s wc (PrimalEnumLoopMod eBase k L sb tb) :=
    (hmem_sd_s.mono fun _ h => pe_tmpMod_loopMod h).trans ((MemExcept.of_mem_eq hmw11_sd _).trans (MemExcept.of_memOnlyIn hmemwc fun _ h1 h2 => ⟨Or.inl ⟨by omega, by omega⟩, ctx.he_hdr.elim (fun h => by omega) (fun h => by omega)⟩))
  have hinv_wc := peInv_preserve ctx hinv hcs_wc hmem_wc_s
  have h408_wc : rdW wc (sb + 408) = BitVec.ofNat 64 j := by
    rw [hmemwc.rdW_eq (by omega) (ctx.he_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
        pe_rdW_of_mem_eq (s1 := w11) (s2 := sd) (by simp [hmw11_sd]), h408_sd]
  -- 1704..1715: tb[20] := P[j] * d_a
  let drefAddr := if a = 0 then tb + 30 * (8 * L) else triAddr mBase L (a - 1) (a - 1)
  have h_dref_buf : BufOk regions drefAddr L false := by
    dsimp only [drefAddr]; split_ifs
    · exact ctx.h_tone
    · exact triAddr_buf ctx.hm (by omega) le_rfl
  have h_dref_sa : tb + 9 * (8 * L) + 8 * L ≤ drefAddr ∨ drefAddr + 8 * L ≤ tb + 9 * (8 * L) := by
    dsimp only [drefAddr]; split_ifs
    · exact Or.inl (by omega)
    · have hle := triAddr_le_end (mBase := mBase) (L := L) (show a - 1 < k by omega) le_rfl
      have hge := triAddr_ge mBase L (a - 1) (a - 1)
      exact ctx.hm_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))
  have h_dref_sb : tb + 10 * (8 * L) + 8 * L ≤ drefAddr ∨ drefAddr + 8 * L ≤ tb + 10 * (8 * L) := by
    dsimp only [drefAddr]; split_ifs
    · exact Or.inl (by omega)
    · have hle := triAddr_le_end (mBase := mBase) (L := L) (show a - 1 < k by omega) le_rfl
      have hge := triAddr_ge mBase L (a - 1) (a - 1)
      exact ctx.hm_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))
  have h_dref_hdr : drefAddr + 8 * L ≤ sb ∨ sb + 256 ≤ drefAddr := by
    dsimp only [drefAddr]; split_ifs
    · exact ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
    · have hle := triAddr_le_end (mBase := mBase) (L := L) (show a - 1 < k by omega) le_rfl
      have hge := triAddr_ge mBase L (a - 1) (a - 1)
      exact ctx.hm_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
  obtain ⟨p1, rp1, hpcp1, hmp1, hx5_p1, hrp1⟩ := step_ld_ex (regions := regions) (s := wc) (idx := 1704) (addr := sb + 408) (by omega) hpcwc dec_1704 (by rw [hinv_wc.2.2.2.2.1, show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
  obtain ⟨p2, rp2, hpcp2, hmp2, hx28_p2, hrp2⟩ := step_alu_ex (regions := regions) (s := p1) (idx := 1705) (rd := .x28) (val := 4#64) (by omega) hpcp1 dec_1705 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨p3, rp3, hpcp3, hmp3, hx28_p3, hrp3⟩ := step_alu_ex (regions := regions) (s := p2) (idx := 1706) (rd := .x28) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 k) (by omega) hpcp2 dec_1706 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_p2, (hrp2 .x8 (by decide)).trans ((hrp1 .x8 (by decide)).trans hinv_wc.1)]) (by decide)
  obtain ⟨p4, rp4, hpcp4, hmp4, hx28_p4, hrp4⟩ := step_alu_ex (regions := regions) (s := p3) (idx := 1707) (rd := .x28) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) (by omega) hpcp3 dec_1707 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_p3, (hrp3 .x5 (by decide)).trans ((hrp2 .x5 (by decide)).trans (hx5_p1.trans h408_wc))]) (by decide)
  obtain ⟨p5, rp5, hpcp5, hmp5, hx28_p5, hrp5⟩ := step_alu_ex (regions := regions) (s := p4) (idx := 1708) (rd := .x28) (val := (BitVec.ofNat 64 4 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) * BitVec.ofNat 64 (8 * L)) (by omega) hpcp4 dec_1708 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_p4, (hrp4 .x18 (by decide)).trans ((hrp3 .x18 (by decide)).trans ((hrp2 .x18 (by decide)).trans ((hrp1 .x18 (by decide)).trans hinv_wc.2.2.1)))]) (by decide)
  obtain ⟨p6, rp6, hpcp6, hmp6, hx11_p6, hrp6⟩ := step_alu_ex (regions := regions) (s := p5) (idx := 1709) (rd := .x11) (val := BitVec.ofNat 64 (eAddr eBase k L 4 j)) (by omega) hpcp5 dec_1709 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrp5 .x23 (by decide)).trans ((hrp4 .x23 (by decide)).trans ((hrp3 .x23 (by decide)).trans ((hrp2 .x23 (by decide)).trans ((hrp1 .x23 (by decide)).trans hinv_wc.2.2.2.2.2.2.1)))), hx28_p5, pe_bv64_eAddr_eq (by unfold eAddr at hpj_le; omega)]) (by decide)
  obtain ⟨p7, rp7, hpcp7, hmp7, hx10_p7, hrp7⟩ := step_alu_ex (regions := regions) (s := p6) (idx := 1710) (rd := .x10) (val := 20#64) (by omega) hpcp6 dec_1710 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨p8, rp8, hpcp8, hmp8, hx10_p8, hrp8⟩ := step_alu_ex (regions := regions) (s := p7) (idx := 1711) (rd := .x10) (val := BitVec.ofNat 64 20 * BitVec.ofNat 64 (8 * L)) (by omega) hpcp7 dec_1711 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_p7, (hrp7 .x18 (by decide)).trans ((hrp6 .x18 (by decide)).trans ((hrp5 .x18 (by decide)).trans ((hrp4 .x18 (by decide)).trans ((hrp3 .x18 (by decide)).trans ((hrp2 .x18 (by decide)).trans ((hrp1 .x18 (by decide)).trans hinv_wc.2.2.1))))))]) (by decide)
  obtain ⟨p9, rp9, hpcp9, hmp9, hx10_p9, hrp9⟩ := step_alu_ex (regions := regions) (s := p8) (idx := 1712) (rd := .x10) (val := BitVec.ofNat 64 (tb + 20 * (8 * L))) (by omega) hpcp8 dec_1712 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrp8 .x22 (by decide)).trans ((hrp7 .x22 (by decide)).trans ((hrp6 .x22 (by decide)).trans ((hrp5 .x22 (by decide)).trans ((hrp4 .x22 (by decide)).trans ((hrp3 .x22 (by decide)).trans ((hrp2 .x22 (by decide)).trans ((hrp1 .x22 (by decide)).trans hinv_wc.2.2.2.2.2.1))))))), hx10_p8, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨p10, rp10, hpcp10, hmp10, hx12_p10, hrp10⟩ := step_ld_ex (regions := regions) (s := p9) (idx := 1713) (addr := sb + 312) (by omega) hpcp9 dec_1713 (by rw [(hrp9 .x21 (by decide)).trans ((hrp8 .x21 (by decide)).trans ((hrp7 .x21 (by decide)).trans ((hrp6 .x21 (by decide)).trans ((hrp5 .x21 (by decide)).trans ((hrp4 .x21 (by decide)).trans ((hrp3 .x21 (by decide)).trans ((hrp2 .x21 (by decide)).trans ((hrp1 .x21 (by decide)).trans hinv_wc.2.2.2.2.1)))))))), show (312 : BitVec 12) = BitVec.ofNat 12 312 from rfl, bv64_add_sext12_nat (off := 312) (by decide)]) h312r.1 h312r.2.1 h312r.2.2.2 (by decide)
  obtain ⟨p11, rp11, hpcp11, hmp11, hx13_p11, hrp11⟩ := step_alu_ex (regions := regions) (s := p10) (idx := 1714) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcp10 dec_1714 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrp10 .x9 (by decide)).trans ((hrp9 .x9 (by decide)).trans ((hrp8 .x9 (by decide)).trans ((hrp7 .x9 (by decide)).trans ((hrp6 .x9 (by decide)).trans ((hrp5 .x9 (by decide)).trans ((hrp4 .x9 (by decide)).trans ((hrp3 .x9 (by decide)).trans ((hrp2 .x9 (by decide)).trans ((hrp1 .x9 (by decide)).trans hinv_wc.2.1))))))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨p12, rp12, hpcp12, hmp12, hx1_p12, hrp12⟩ := step_jal_ex (regions := regions) (s := p11) (idx := 1715) (target := lbl_bi_mul_s) (by omega) hpcp11 dec_1715 (pc_jal_bwd (off := 2091368) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_s])) (by decide)
  have hmp12_wc : p12.mem = wc.mem := hmp12.trans (hmp11.trans (hmp10.trans (hmp9.trans (hmp8.trans (hmp7.trans (hmp6.trans (hmp5.trans (hmp4.trans (hmp3.trans (hmp2.trans hmp1))))))))))
  obtain ⟨pm2, rpm2, hpcpm2, hregpm2, hmempm2, hmulpm2⟩ :=
    run_bi_mul_s (pe_slot_buf ctx.htb (slot := 20) (w := 2) (by omega))
      (eAddr_buf ctx.he (Or.inl ⟨by decide, hjk⟩)).toRead h_dref_buf
      (pe_slot_buf1 ctx.htb (slot := 9) (by omega)) (pe_slot_buf1 ctx.htb (slot := 10) (by omega))
      ctx.hhdr.toHdrOk (by omega) (by omega) (by omega) (Or.inr (by omega))
      (ctx.he_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
      h_dref_sb h_dref_sa
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.he_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      h_dref_hdr hpcp12 hx1_p12
      ((hrp12 .x10 (by decide)).trans ((hrp11 .x10 (by decide)).trans ((hrp10 .x10 (by decide)).trans hx10_p9)))
      ((hrp12 .x11 (by decide)).trans ((hrp11 .x11 (by decide)).trans ((hrp10 .x11 (by decide)).trans ((hrp9 .x11 (by decide)).trans ((hrp8 .x11 (by decide)).trans ((hrp7 .x11 (by decide)).trans hx11_p6))))))
      ((hrp12 .x12 (by decide)).trans ((hrp11 .x12 (by decide)).trans hx12_p10 |>.trans (by rw [pe_rdW_of_mem_eq (s1 := p9) (s2 := wc) (by simp [hmp9, hmp8, hmp7, hmp6, hmp5, hmp4, hmp3, hmp2, hmp1])]; simpa [drefAddr] using hinv_wc.2.2.2.2.2.2.2.2.2.2.1)))
      ((hrp12 .x13 (by decide)).trans hx13_p11)
      ((hrp12 .x18 (by decide)).trans ((hrp11 .x18 (by decide)).trans ((hrp10 .x18 (by decide)).trans ((hrp9 .x18 (by decide)).trans ((hrp8 .x18 (by decide)).trans ((hrp7 .x18 (by decide)).trans ((hrp6 .x18 (by decide)).trans ((hrp5 .x18 (by decide)).trans ((hrp4 .x18 (by decide)).trans ((hrp3 .x18 (by decide)).trans ((hrp2 .x18 (by decide)).trans ((hrp1 .x18 (by decide)).trans hinv_wc.2.2.1))))))))))))
      ((hrp12 .x21 (by decide)).trans ((hrp11 .x21 (by decide)).trans ((hrp10 .x21 (by decide)).trans ((hrp9 .x21 (by decide)).trans ((hrp8 .x21 (by decide)).trans ((hrp7 .x21 (by decide)).trans ((hrp6 .x21 (by decide)).trans ((hrp5 .x21 (by decide)).trans ((hrp4 .x21 (by decide)).trans ((hrp3 .x21 (by decide)).trans ((hrp2 .x21 (by decide)).trans ((hrp1 .x21 (by decide)).trans hinv_wc.2.2.2.2.1))))))))))))
      ((hrp12 .x22 (by decide)).trans ((hrp11 .x22 (by decide)).trans ((hrp10 .x22 (by decide)).trans ((hrp9 .x22 (by decide)).trans ((hrp8 .x22 (by decide)).trans ((hrp7 .x22 (by decide)).trans ((hrp6 .x22 (by decide)).trans ((hrp5 .x22 (by decide)).trans ((hrp4 .x22 (by decide)).trans ((hrp3 .x22 (by decide)).trans ((hrp2 .x22 (by decide)).trans ((hrp1 .x22 (by decide)).trans hinv_wc.2.2.2.2.2.1))))))))))))
  have hlhs_pm2 : getS pm2 (tb + 20 * (8 * L)) (2 * L) = pnew * bD (gramMat B) a := by
    rw [hmulpm2, (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmp12_wc]).trans hpnew_wc,
        show getS p12 drefAddr L = bD (gramMat B) a by
          rw [show getS p12 drefAddr L = getS wc drefAddr L from getS_congr (fun _ _ => by simp [rdW, MachineState.getMem, hmp12_wc])]
          dsimp only [drefAddr]; split_ifs with ha0
          · subst ha0; rw [hinv_wc.2.2.2.2.2.2.2.2.2.2.2.1, bD_zero]
          · rw [hinv_wc.2.2.2.2.2.2.2.2.2.2.2.2 (a - 1) (a - 1) (by omega) le_rfl, minorB_diag (gramMat B) (by omega), show a - 1 + 1 = a by omega]]
  have hcs_pm2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → pm2.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregpm2 r hr).trans ((hrp12 r h1).trans ((hrp11 r hn.2.2.2.2.1).trans ((hrp10 r hn.2.2.2.1).trans ((hrp9 r hn.2.1).trans ((hrp8 r hn.2.1).trans ((hrp7 r hn.2.1).trans ((hrp6 r hn.2.2.1).trans ((hrp5 r hn.2.2.2.2.2).trans ((hrp4 r hn.2.2.2.2.2).trans ((hrp3 r hn.2.2.2.2.2).trans ((hrp2 r hn.2.2.2.2.2).trans ((hrp1 r hn.1).trans (hcs_wc r hr h1)))))))))))))
  have hmem_pm2_s : MemExcept s pm2 (PrimalEnumLoopMod eBase k L sb tb) :=
    hmem_wc_s.trans ((MemExcept.of_mem_eq hmp12_wc _).trans (hmempm2.mono fun _ ha => pe_muls_mod ctx.htb_hdr (Or.inl ⟨by omega, by omega⟩) ha))
  have hinv_pm2 := peInv_preserve ctx hinv hcs_pm2 hmem_pm2_s
  -- 1716..1726: tb[22] := T_BEST(16) * tb[44]
  obtain ⟨b1, rb1, hpcb1, hmb1, hx10_b1, hrb1⟩ := step_alu_ex (regions := regions) (s := pm2) (idx := 1716) (rd := .x10) (val := 22#64) (by omega) hpcpm2 dec_1716 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨b2, rb2, hpcb2, hmb2, hx10_b2, hrb2⟩ := step_alu_ex (regions := regions) (s := b1) (idx := 1717) (rd := .x10) (val := BitVec.ofNat 64 22 * BitVec.ofNat 64 (8 * L)) (by omega) hpcb1 dec_1717 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_b1, (hrb1 .x18 (by decide)).trans hinv_pm2.2.2.1]) (by decide)
  obtain ⟨b3, rb3, hpcb3, hmb3, hx10_b3, hrb3⟩ := step_alu_ex (regions := regions) (s := b2) (idx := 1718) (rd := .x10) (val := BitVec.ofNat 64 (tb + 22 * (8 * L))) (by omega) hpcb2 dec_1718 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb2 .x22 (by decide)).trans ((hrb1 .x22 (by decide)).trans hinv_pm2.2.2.2.2.2.1), hx10_b2, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨b4, rb4, hpcb4, hmb4, hx11_b4, hrb4⟩ := step_alu_ex (regions := regions) (s := b3) (idx := 1719) (rd := .x11) (val := 16#64) (by omega) hpcb3 dec_1719 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨b5, rb5, hpcb5, hmb5, hx11_b5, hrb5⟩ := step_alu_ex (regions := regions) (s := b4) (idx := 1720) (rd := .x11) (val := BitVec.ofNat 64 16 * BitVec.ofNat 64 (8 * L)) (by omega) hpcb4 dec_1720 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_b4, (hrb4 .x18 (by decide)).trans ((hrb3 .x18 (by decide)).trans ((hrb2 .x18 (by decide)).trans ((hrb1 .x18 (by decide)).trans hinv_pm2.2.2.1)))]) (by decide)
  obtain ⟨b6, rb6, hpcb6, hmb6, hx11_b6, hrb6⟩ := step_alu_ex (regions := regions) (s := b5) (idx := 1721) (rd := .x11) (val := BitVec.ofNat 64 (tb + 16 * (8 * L))) (by omega) hpcb5 dec_1721 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb5 .x22 (by decide)).trans ((hrb4 .x22 (by decide)).trans ((hrb3 .x22 (by decide)).trans ((hrb2 .x22 (by decide)).trans ((hrb1 .x22 (by decide)).trans hinv_pm2.2.2.2.2.2.1)))), hx11_b5, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨b7, rb7, hpcb7, hmb7, hx12_b7, hrb7⟩ := step_alu_ex (regions := regions) (s := b6) (idx := 1722) (rd := .x12) (val := 44#64) (by omega) hpcb6 dec_1722 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨b8, rb8, hpcb8, hmb8, hx12_b8, hrb8⟩ := step_alu_ex (regions := regions) (s := b7) (idx := 1723) (rd := .x12) (val := BitVec.ofNat 64 44 * BitVec.ofNat 64 (8 * L)) (by omega) hpcb7 dec_1723 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_b7, (hrb7 .x18 (by decide)).trans ((hrb6 .x18 (by decide)).trans ((hrb5 .x18 (by decide)).trans ((hrb4 .x18 (by decide)).trans ((hrb3 .x18 (by decide)).trans ((hrb2 .x18 (by decide)).trans ((hrb1 .x18 (by decide)).trans hinv_pm2.2.2.1))))))]) (by decide)
  obtain ⟨b9, rb9, hpcb9, hmb9, hx12_b9, hrb9⟩ := step_alu_ex (regions := regions) (s := b8) (idx := 1724) (rd := .x12) (val := BitVec.ofNat 64 (tb + 44 * (8 * L))) (by omega) hpcb8 dec_1724 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb8 .x22 (by decide)).trans ((hrb7 .x22 (by decide)).trans ((hrb6 .x22 (by decide)).trans ((hrb5 .x22 (by decide)).trans ((hrb4 .x22 (by decide)).trans ((hrb3 .x22 (by decide)).trans ((hrb2 .x22 (by decide)).trans ((hrb1 .x22 (by decide)).trans hinv_pm2.2.2.2.2.2.1))))))), hx12_b8, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨b10, rb10, hpcb10, hmb10, hx13_b10, hrb10⟩ := step_alu_ex (regions := regions) (s := b9) (idx := 1725) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcb9 dec_1725 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb9 .x9 (by decide)).trans ((hrb8 .x9 (by decide)).trans ((hrb7 .x9 (by decide)).trans ((hrb6 .x9 (by decide)).trans ((hrb5 .x9 (by decide)).trans ((hrb4 .x9 (by decide)).trans ((hrb3 .x9 (by decide)).trans ((hrb2 .x9 (by decide)).trans ((hrb1 .x9 (by decide)).trans hinv_pm2.2.1)))))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨b11, rb11, hpcb11, hmb11, hx1_b11, hrb11⟩ := step_jal_ex (regions := regions) (s := b10) (idx := 1726) (target := lbl_bi_mul_s) (by omega) hpcb10 dec_1726 (pc_jal_bwd (off := 2091324) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_s])) (by decide)
  have hmb11_pm2 : b11.mem = pm2.mem := hmb11.trans (hmb10.trans (hmb9.trans (hmb8.trans (hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1)))))))))
  obtain ⟨pm3, rpm3, hpcpm3, hregpm3, hmempm3, hmulpm3⟩ :=
    run_bi_mul_s (pe_slot_buf ctx.htb (slot := 22) (w := 2) (by omega))
      (pe_slot_buf1 ctx.htb (slot := 16) (by omega)).toRead
      (pe_slot_buf1 ctx.htb (slot := 44) (by omega)).toRead
      (pe_slot_buf1 ctx.htb (slot := 9) (by omega)) (pe_slot_buf1 ctx.htb (slot := 10) (by omega))
      ctx.hhdr.toHdrOk (by omega) (by omega) (by omega)
      (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      hpcb11 hx1_b11
      ((hrb11 .x10 (by decide)).trans ((hrb10 .x10 (by decide)).trans ((hrb9 .x10 (by decide)).trans ((hrb8 .x10 (by decide)).trans ((hrb7 .x10 (by decide)).trans ((hrb6 .x10 (by decide)).trans ((hrb5 .x10 (by decide)).trans ((hrb4 .x10 (by decide)).trans hx10_b3))))))))
      ((hrb11 .x11 (by decide)).trans ((hrb10 .x11 (by decide)).trans ((hrb9 .x11 (by decide)).trans ((hrb8 .x11 (by decide)).trans ((hrb7 .x11 (by decide)).trans hx11_b6)))))
      ((hrb11 .x12 (by decide)).trans ((hrb10 .x12 (by decide)).trans hx12_b9))
      ((hrb11 .x13 (by decide)).trans hx13_b10)
      ((hrb11 .x18 (by decide)).trans ((hrb10 .x18 (by decide)).trans ((hrb9 .x18 (by decide)).trans ((hrb8 .x18 (by decide)).trans ((hrb7 .x18 (by decide)).trans ((hrb6 .x18 (by decide)).trans ((hrb5 .x18 (by decide)).trans ((hrb4 .x18 (by decide)).trans ((hrb3 .x18 (by decide)).trans ((hrb2 .x18 (by decide)).trans ((hrb1 .x18 (by decide)).trans hinv_pm2.2.2.1)))))))))))
      ((hrb11 .x21 (by decide)).trans ((hrb10 .x21 (by decide)).trans ((hrb9 .x21 (by decide)).trans ((hrb8 .x21 (by decide)).trans ((hrb7 .x21 (by decide)).trans ((hrb6 .x21 (by decide)).trans ((hrb5 .x21 (by decide)).trans ((hrb4 .x21 (by decide)).trans ((hrb3 .x21 (by decide)).trans ((hrb2 .x21 (by decide)).trans ((hrb1 .x21 (by decide)).trans hinv_pm2.2.2.2.2.1)))))))))))
      ((hrb11 .x22 (by decide)).trans ((hrb10 .x22 (by decide)).trans ((hrb9 .x22 (by decide)).trans ((hrb8 .x22 (by decide)).trans ((hrb7 .x22 (by decide)).trans ((hrb6 .x22 (by decide)).trans ((hrb5 .x22 (by decide)).trans ((hrb4 .x22 (by decide)).trans ((hrb3 .x22 (by decide)).trans ((hrb2 .x22 (by decide)).trans ((hrb1 .x22 (by decide)).trans hinv_pm2.2.2.2.2.2.1)))))))))))
  have hnot_tb_slot : ∀ t, (t = 16 ∨ t = 44) → ∀ l, l < L → PrimalEnumLoopMod eBase k L sb tb (tb + t * (8 * L) + 8 * l) := fun _ ht _ _ => ht.elim (fun h => pe_tb_loopMod0 ctx.htb_hdr (by subst h; omega) (by subst h; omega)) (fun h => pe_tb_loopMod44 ctx.htb_hdr (by subst h; omega) (by subst h; omega))
  have hrhs_pm3 : getS pm3 (tb + 22 * (8 * L)) (2 * L) = best * bD (gramMat B) j := by
    rw [hmulpm3,
        show getS b11 (tb + 16 * (8 * L)) L = best from (getS_congr fun l hl => by
          rw [pe_rdW_of_mem_eq (s1 := b11) (s2 := pm2) (by simp [hmb11_pm2]),
              hmempm2 _ (by omega) (by rintro (h|h|h) <;> [simp only [InRange] at h; exact ctx.htb_hdr.elim (fun h1 => by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega) (fun h1 => by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega); simp only [InRange] at h] <;> omega),
              pe_rdW_of_mem_eq (s1 := p12) (s2 := wc) (by simp [hmp12_wc]),
              hmemwc _ (by omega) (ctx.he_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
              pe_rdW_of_mem_eq (s1 := w11) (s2 := sd) (by simp [hmw11_sd]),
              hmemsd _ (by omega) (by rintro (h|h|h|h) <;> [simp only [InRange] at h; simp only [InRange] at h; exact ctx.htb_hdr.elim (fun h1 => by have ⟨_, _⟩ := pe_sdivHdr_bounds h; omega) (fun h1 => by have ⟨_, _⟩ := pe_sdivHdr_bounds h; omega); simp only [InRange] at h] <;> omega),
              pe_rdW_of_mem_eq (s1 := d17) (s2 := ad) (by simp [hmd17_ad]),
              hmemad _ (by omega) (Or.inl (by omega)),
              pe_rdW_of_mem_eq (s1 := a9) (s2 := pm1) (by simp [hma9_pm1]),
              hmempm1 _ (by omega) (by rintro (h|h|h) <;> [simp only [InRange] at h; exact ctx.htb_hdr.elim (fun h1 => by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega) (fun h1 => by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega); simp only [InRange] at h] <;> omega),
              pe_rdW_of_mem_eq (s1 := m15) (s2 := s) (by simp [hmm15_s])]).trans hbest,
        show getS b11 (tb + 44 * (8 * L)) L = bD (gramMat B) j from (getS_congr fun l hl => by
          rw [pe_rdW_of_mem_eq (s1 := b11) (s2 := pm2) (by simp [hmb11_pm2]),
              hmempm2 _ (by omega) (by rintro (h|h|h) <;> [simp only [InRange] at h; exact ctx.htb_hdr.elim (fun h1 => by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega) (fun h1 => by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega); simp only [InRange] at h] <;> omega),
              pe_rdW_of_mem_eq (s1 := p12) (s2 := wc) (by simp [hmp12_wc]),
              hmemwc _ (by omega) (ctx.he_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
              pe_rdW_of_mem_eq (s1 := w11) (s2 := sd) (by simp [hmw11_sd]),
              hmemsd _ (by omega) (by rintro (h|h|h|h) <;> [simp only [InRange] at h; simp only [InRange] at h; exact ctx.htb_hdr.elim (fun h1 => by have ⟨_, _⟩ := pe_sdivHdr_bounds h; omega) (fun h1 => by have ⟨_, _⟩ := pe_sdivHdr_bounds h; omega); simp only [InRange] at h] <;> omega),
              pe_rdW_of_mem_eq (s1 := d17) (s2 := ad) (by simp [hmd17_ad]),
              hmemad _ (by omega) (Or.inr (by omega)),
              pe_rdW_of_mem_eq (s1 := a9) (s2 := pm1) (by simp [hma9_pm1]),
              hmempm1 _ (by omega) (by rintro (h|h|h) <;> [simp only [InRange] at h; exact ctx.htb_hdr.elim (fun h1 => by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega) (fun h1 => by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega); simp only [InRange] at h] <;> omega),
              pe_rdW_of_mem_eq (s1 := m15) (s2 := s) (by simp [hmm15_s])]).trans hdj]
  have hcs_pm3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → pm3.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregpm3 r hr).trans ((hrb11 r h1).trans ((hrb10 r hn.2.2.2).trans ((hrb9 r hn.2.2.1).trans ((hrb8 r hn.2.2.1).trans ((hrb7 r hn.2.2.1).trans ((hrb6 r hn.2.1).trans ((hrb5 r hn.2.1).trans ((hrb4 r hn.2.1).trans ((hrb3 r hn.1).trans ((hrb2 r hn.1).trans ((hrb1 r hn.1).trans (hcs_pm2 r hr h1))))))))))))
  have hmem_pm3_s : MemExcept s pm3 (PrimalEnumLoopMod eBase k L sb tb) :=
    hmem_pm2_s.trans ((MemExcept.of_mem_eq hmb11_pm2 _).trans (hmempm3.mono fun _ ha => pe_muls_mod ctx.htb_hdr (Or.inl ⟨by omega, by omega⟩) ha))
  have hinv_pm3 := peInv_preserve ctx hinv hcs_pm3 hmem_pm3_s
  -- 1727..1735: bi_cmp_s(tb[20], tb[22], 2*L); BGE x10 x0 -> 1548
  obtain ⟨cm1, rcm1, hpccm1, hmcm1, hx10_cm1, hrcm1⟩ := step_alu_ex (regions := regions) (s := pm3) (idx := 1727) (rd := .x10) (val := 20#64) (by omega) hpcpm3 dec_1727 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨cm2, rcm2, hpccm2, hmcm2, hx10_cm2, hrcm2⟩ := step_alu_ex (regions := regions) (s := cm1) (idx := 1728) (rd := .x10) (val := BitVec.ofNat 64 20 * BitVec.ofNat 64 (8 * L)) (by omega) hpccm1 dec_1728 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_cm1, (hrcm1 .x18 (by decide)).trans hinv_pm3.2.2.1]) (by decide)
  obtain ⟨cm3, rcm3, hpccm3, hmcm3, hx10_cm3, hrcm3⟩ := step_alu_ex (regions := regions) (s := cm2) (idx := 1729) (rd := .x10) (val := BitVec.ofNat 64 (tb + 20 * (8 * L))) (by omega) hpccm2 dec_1729 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrcm2 .x22 (by decide)).trans ((hrcm1 .x22 (by decide)).trans hinv_pm3.2.2.2.2.2.1), hx10_cm2, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨cm4, rcm4, hpccm4, hmcm4, hx11_cm4, hrcm4⟩ := step_alu_ex (regions := regions) (s := cm3) (idx := 1730) (rd := .x11) (val := 22#64) (by omega) hpccm3 dec_1730 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨cm5, rcm5, hpccm5, hmcm5, hx11_cm5, hrcm5⟩ := step_alu_ex (regions := regions) (s := cm4) (idx := 1731) (rd := .x11) (val := BitVec.ofNat 64 22 * BitVec.ofNat 64 (8 * L)) (by omega) hpccm4 dec_1731 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_cm4, (hrcm4 .x18 (by decide)).trans ((hrcm3 .x18 (by decide)).trans ((hrcm2 .x18 (by decide)).trans ((hrcm1 .x18 (by decide)).trans hinv_pm3.2.2.1)))]) (by decide)
  obtain ⟨cm6, rcm6, hpccm6, hmcm6, hx11_cm6, hrcm6⟩ := step_alu_ex (regions := regions) (s := cm5) (idx := 1732) (rd := .x11) (val := BitVec.ofNat 64 (tb + 22 * (8 * L))) (by omega) hpccm5 dec_1732 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrcm5 .x22 (by decide)).trans ((hrcm4 .x22 (by decide)).trans ((hrcm3 .x22 (by decide)).trans ((hrcm2 .x22 (by decide)).trans ((hrcm1 .x22 (by decide)).trans hinv_pm3.2.2.2.2.2.1)))), hx11_cm5, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨cm7, rcm7, hpccm7, hmcm7, hx12_cm7, hrcm7⟩ := step_alu_ex (regions := regions) (s := cm6) (idx := 1733) (rd := .x12) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpccm6 dec_1733 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrcm6 .x9 (by decide)).trans ((hrcm5 .x9 (by decide)).trans ((hrcm4 .x9 (by decide)).trans ((hrcm3 .x9 (by decide)).trans ((hrcm2 .x9 (by decide)).trans ((hrcm1 .x9 (by decide)).trans hinv_pm3.2.1))))), (by apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega : BitVec.ofNat 64 L <<< (1 : BitVec 6).toNat = BitVec.ofNat 64 (2 * L))]) (by decide)
  obtain ⟨cm8, rcm8, hpccm8, hmcm8, hx1_cm8, hrcm8⟩ := step_jal_ex (regions := regions) (s := cm7) (idx := 1734) (target := lbl_bi_cmp_s) (by omega) hpccm7 dec_1734 (pc_jal_bwd (off := 2090940) (by decide) (by decide) (by omega) (by simp [lbl_bi_cmp_s])) (by decide)
  have hmcm8_pm3 : cm8.mem = pm3.mem := hmcm8.trans (hmcm7.trans (hmcm6.trans (hmcm5.trans (hmcm4.trans (hmcm3.trans (hmcm2.trans hmcm1))))))
  obtain ⟨cmp, rcmp, hpccmp, hmcmps, hregcmp, hcmp_res⟩ :=
    run_bi_cmp_s (pe_slot_buf ctx.htb (slot := 20) (w := 2) (by omega)).toRead
      (pe_slot_buf ctx.htb (slot := 22) (w := 2) (by omega)).toRead
      (by omega) (by omega) (by omega) hpccm8 hx1_cm8
      ((hrcm8 .x10 (by decide)).trans ((hrcm7 .x10 (by decide)).trans ((hrcm6 .x10 (by decide)).trans ((hrcm5 .x10 (by decide)).trans ((hrcm4 .x10 (by decide)).trans hx10_cm3)))))
      ((hrcm8 .x11 (by decide)).trans ((hrcm7 .x11 (by decide)).trans hx11_cm6))
      ((hrcm8 .x12 (by decide)).trans hx12_cm7)
  have hlhs_cm8 : getS cm8 (tb + 20 * (8 * L)) (2 * L) = pnew * bD (gramMat B) a := by
    rw [show getS cm8 _ (2 * L) = getS pm2 _ (2 * L) from getS_congr fun l hl => by
      rw [pe_rdW_of_mem_eq (s1 := cm8) (s2 := pm3) (by simp [hmcm8_pm3]),
          hmempm3 _ (by omega) (by rintro (h|h|h) <;> [simp only [InRange] at h; exact ctx.htb_hdr.elim (fun h1 => by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega) (fun h1 => by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega); simp only [InRange] at h] <;> omega),
          pe_rdW_of_mem_eq (s1 := b11) (s2 := pm2) (by simp [hmb11_pm2])], hlhs_pm2]
  have hrhs_cm8 : getS cm8 (tb + 22 * (8 * L)) (2 * L) = best * bD (gramMat B) j :=
    (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmcm8_pm3]).trans hrhs_pm3
  have hcmps_s : MemExcept s cmp (PrimalEnumLoopMod eBase k L sb tb) :=
    hmem_pm3_s.trans (MemExcept.of_mem_eq (hmcmps.trans hmcm8_pm3) _)
  have hcs_cmp : ∀ r, IsCalleeSaved r → r ≠ .x1 → cmp.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregcmp r hn.1 hn.2.1).trans ((hrcm8 r h1).trans ((hrcm7 r hn.2.2.2).trans ((hrcm6 r hn.2.2.1).trans ((hrcm5 r hn.2.2.1).trans ((hrcm4 r hn.2.2.1).trans ((hrcm3 r hn.2.1).trans ((hrcm2 r hn.2.1).trans ((hrcm1 r hn.2.1).trans (hcs_pm3 r hr h1)))))))))
  have h408_cmp : rdW cmp (sb + 408) = BitVec.ofNat 64 j := by
    rw [pe_rdW_of_mem_eq (s1 := cmp) (s2 := pm3) (by simp [hmcmps, hmcm8_pm3]),
        hmempm3 _ (by omega) (by rintro (h|h|h) <;> [exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); (have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega); exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega)]),
        pe_rdW_of_mem_eq (s1 := b11) (s2 := pm2) (by simp [hmb11_pm2]),
        hmempm2 _ (by omega) (by rintro (h|h|h) <;> [exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); (have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega); exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega)]),
        pe_rdW_of_mem_eq (s1 := p12) (s2 := wc) (by simp [hmp12_wc]), h408_wc]
  have hpj_cmp : peReadE cmp eBase k L 4 j = pnew := by
    rw [show peReadE cmp eBase k L 4 j = peReadE wc eBase k L 4 j from getS_congr fun l hl => by
      rw [pe_rdW_of_mem_eq (s1 := cmp) (s2 := pm3) (by simp [hmcmps, hmcm8_pm3]),
          hmempm3 _ (by omega) (by rintro (h|h|h) <;> [exact ctx.he_tb.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); exact ctx.he_hdr.elim (fun h1 => by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega) (fun h1 => by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega); exact ctx.he_tb.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega)]),
          pe_rdW_of_mem_eq (s1 := b11) (s2 := pm2) (by simp [hmb11_pm2]),
          hmempm2 _ (by omega) (by rintro (h|h|h) <;> [exact ctx.he_tb.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); exact ctx.he_hdr.elim (fun h1 => by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega) (fun h1 => by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega); exact ctx.he_tb.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega)]),
          pe_rdW_of_mem_eq (s1 := p12) (s2 := wc) (by simp [hmp12_wc])], hpnew_wc]
  have hpres_e_cmp : ∀ bank idx, ((bank < 5 ∧ idx < k) ∨ (bank = 4 ∧ idx = k)) → (bank ≠ 4 ∨ idx ≠ j) →
      peReadE cmp eBase k L bank idx = peReadE s eBase k L bank idx := fun bank idx hidx hne => by
    have hge := eAddr_ge eBase k L bank idx; have hle := eAddr_le_end (eBase := eBase) (L := L) hidx
    have hd := eAddr_disj (eBase := eBase) (L := L) (b2 := 4) hidx (Or.inl ⟨by decide, hjk⟩) hne
    exact getS_congr fun l hl => by
      rw [show rdW cmp (eAddr eBase k L bank idx + 8 * l) = rdW wc (eAddr eBase k L bank idx + 8 * l) by
            rw [pe_rdW_of_mem_eq (s1 := cmp) (s2 := pm3) (by simp [hmcmps, hmcm8_pm3]),
                hmempm3 _ (by omega) (by rintro (h|h|h) <;> [exact ctx.he_tb.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); exact ctx.he_hdr.elim (fun h1 => by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega) (fun h1 => by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega); exact ctx.he_tb.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega)]),
                pe_rdW_of_mem_eq (s1 := b11) (s2 := pm2) (by simp [hmb11_pm2]),
                hmempm2 _ (by omega) (by rintro (h|h|h) <;> [exact ctx.he_tb.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); exact ctx.he_hdr.elim (fun h1 => by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega) (fun h1 => by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega); exact ctx.he_tb.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega)]),
                pe_rdW_of_mem_eq (s1 := p12) (s2 := wc) (by simp [hmp12_wc])],
          hmemwc _ (by omega) (hd.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))), pe_rdW_of_mem_eq (s1 := w11) (s2 := sd) (by simp [hmw11_sd]),
          hmem_sd_s _ (by omega) (not_tmpMod_eBase ctx.he_tb ctx.he_hdr (by omega) (by omega))]
  have r_to_cmp :=
    GuardedRunsLe.of_exact ((((((((((((((rm1.thenDo rm2).thenDo rm3).thenDo rm4).thenDo rm5).thenDo rm6).thenDo rm7).thenDo rm8).thenDo rm9).thenDo rm10).thenDo rm11).thenDo rm12).thenDo rm13).thenDo rm14).thenDo rm15)
    |>.thenDo rpm1
    |>.thenDo (GuardedRunsLe.of_exact ((((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9))
    |>.thenDo rad
    |>.thenDo (GuardedRunsLe.of_exact ((((((((((((((((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6).thenDo rd7).thenDo rd8).thenDo rd9).thenDo rd10).thenDo rd11).thenDo rd12).thenDo rd13).thenDo rd14).thenDo rd15).thenDo rd16).thenDo rd17))
    |>.thenDo rsd
    |>.thenDo (GuardedRunsLe.of_exact ((((((((((rw1.thenDo rw2).thenDo rw3).thenDo rw4).thenDo rw5).thenDo rw6).thenDo rw7).thenDo rw8).thenDo rw9).thenDo rw10).thenDo rw11))
    |>.thenDo rwc
    |>.thenDo (GuardedRunsLe.of_exact (((((((((((rp1.thenDo rp2).thenDo rp3).thenDo rp4).thenDo rp5).thenDo rp6).thenDo rp7).thenDo rp8).thenDo rp9).thenDo rp10).thenDo rp11).thenDo rp12))
    |>.thenDo rpm2
    |>.thenDo (GuardedRunsLe.of_exact ((((((((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7).thenDo rb8).thenDo rb9).thenDo rb10).thenDo rb11))
    |>.thenDo rpm3
    |>.thenDo (GuardedRunsLe.of_exact (((((((rcm1.thenDo rcm2).thenDo rcm3).thenDo rcm4).thenDo rcm5).thenDo rcm6).thenDo rcm7).thenDo rcm8))
    |>.thenDo rcmp
  have hbest_cmp : getS cmp (tb + 16 * (8 * L)) L = best := by
    have hge4 := eAddr_ge eBase k L 4 j
    have hle4 := eAddr_le_end (eBase := eBase) (L := L) (bank := 4) (Or.inl ⟨by decide, hjk⟩)
    exact (getS_congr fun l hl => by
      rw [pe_rdW_of_mem_eq (s1 := cmp) (s2 := cm8) (by simp [hmcmps]),
          pe_rdW_of_mem_eq (s1 := cm8) (s2 := pm3) (by simp [hmcm8_pm3]),
          hmempm3 _ (by omega) (by rintro (h|h|h) <;> [simp only [InRange] at h; (have ⟨_, _⟩ := pe_mulsHdr_bounds h; rcases ctx.htb_hdr with h1|h1 <;> omega); simp only [InRange] at h] <;> omega),
          pe_rdW_of_mem_eq (s1 := b11) (s2 := pm2) (by simp [hmb11_pm2]),
          hmempm2 _ (by omega) (by rintro (h|h|h) <;> [simp only [InRange] at h; (have ⟨_, _⟩ := pe_mulsHdr_bounds h; rcases ctx.htb_hdr with h1|h1 <;> omega); simp only [InRange] at h] <;> omega),
          pe_rdW_of_mem_eq (s1 := p12) (s2 := wc) (by simp [hmp12_wc]),
          hmemwc _ (by omega) (ctx.he_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
          pe_rdW_of_mem_eq (s1 := w11) (s2 := sd) (by simp [hmw11_sd]),
          hmem_sd_s _ (by omega) (not_tmpMod_best (by omega) (by omega))]).trans hbest
  by_cases hprune : best * bD (gramMat B) j ≤ pnew * bD (gramMat B) a
  · -- Prune: BGE x10 x0 -> 1548
    have hge : (cmp.getReg .x10).slt 0#64 = false := by
      rw [hcmp_res, hlhs_cm8, hrhs_cm8]; split_ifs <;> try omega
      all_goals decide
    obtain ⟨br, rbr, hpcbr, hmbr, hrbr⟩ := step_br_ex (regions := regions) (s := cmp) (idx := 1735) (target := 1548)
      (by omega) hpccmp dec_1735 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [getReg_x0, hge]; simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpccmp]
          rw [show (7444 : BitVec 13) = BitVec.ofNat 13 7444 from rfl]
          exact congrArg cmp.setPC (pe_pc_branch_bwd (idx := 1735) (target := 1548) (off := 7444) (by decide) (by decide) (by omega) (by decide)))
    refine ⟨br, (r_to_cmp.thenDo (GuardedRunsLe.of_exact rbr)).mono (by omega) (by simp only [instructionCycles]; omega),
      fun r hr h1 => (hrbr r).trans (hcs_cmp r hr h1),
      hcmps_s.trans (MemExcept.of_mem_eq hmbr _),
      fun u hu => (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmbr]).trans (hpres_e_cmp 0 u (Or.inl ⟨by decide, hu⟩) (Or.inl (by decide))),
      fun u hu => (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmbr]).trans (hpres_e_cmp 1 u (Or.inl ⟨by decide, hu⟩) (Or.inl (by decide))),
      fun u hu => (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmbr]).trans (hpres_e_cmp 3 u (Or.inl ⟨by decide, hu⟩) (Or.inl (by decide))),
      fun u hu hne => (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmbr]).trans (hpres_e_cmp 4 u (by omega) (Or.inr hne)),
      getS_congr fun l hl => (hcmps_s.trans (MemExcept.of_mem_eq hmbr _)) _ (by omega) (fun h => not_enumMod_zero_one ctx.he_tb ctx.htb_hdr ⟨by omega, by omega⟩ h.1),
      getS_congr fun l hl => (hcmps_s.trans (MemExcept.of_mem_eq hmbr _)) _ (by omega) (fun h => not_enumMod_zero_one ctx.he_tb ctx.htb_hdr ⟨by omega, by omega⟩ h.1),
      (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmbr]).trans hbest_cmp,
      (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmbr]).trans hpj_cmp,
      fun _ => ⟨hpcbr, by rw [pe_rdW_of_mem_eq (s1 := br) (s2 := cmp) (by simp [hmbr]), h408_cmp]⟩,
      fun hlt _ => (by omega : False).elim, fun hlt _ => (by omega : False).elim⟩
  · -- Do not prune: pnew * d_a < best * d_j
    have hlt_p : pnew * bD (gramMat B) a < best * bD (gramMat B) j := by omega
    have hlt : (cmp.getReg .x10).slt 0#64 = true := by
      rw [hcmp_res, hlhs_cm8, hrhs_cm8]; split_ifs <;> try omega
      decide
    obtain ⟨br, rbr, hpcbr, hmbr, hrbr⟩ := step_br_ex (regions := regions) (s := cmp) (idx := 1735) (target := 1736)
      (by omega) hpccmp dec_1735 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [getReg_x0, hlt]; simp only [not_true_eq_false, ite_false, hpccmp]; exact congrArg cmp.setPC (pc_add4 1735))
    have hcs_br : ∀ r, IsCalleeSaved r → r ≠ .x1 → br.getReg r = s.getReg r := fun r hr h1 => (hrbr r).trans (hcs_cmp r hr h1)
    have hmem_br_s : MemExcept s br (PrimalEnumLoopMod eBase k L sb tb) := hcmps_s.trans (MemExcept.of_mem_eq hmbr _)
    have hinv_br := peInv_preserve ctx hinv hcs_br hmem_br_s
    have h408_br : rdW br (sb + 408) = BitVec.ofNat 64 j := by rw [pe_rdW_of_mem_eq (s1 := br) (s2 := cmp) (by simp [hmbr]), h408_cmp]
    have h264_br : rdW br (sb + 264) = BitVec.ofNat 64 a := hinv_br.2.2.2.2.2.2.2.2.1
    obtain ⟨e1, re1, hpce1, hme1, hx5_e1, hre1⟩ := step_ld_ex (regions := regions) (s := br) (idx := 1736) (addr := sb + 408) (by omega) hpcbr dec_1736 (by rw [hinv_br.2.2.2.2.1, show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
    obtain ⟨e2, re2, hpce2, hme2, hx6_e2, hre2⟩ := step_ld_ex (regions := regions) (s := e1) (idx := 1737) (addr := sb + 264) (by omega) hpce1 dec_1737 (by rw [(hre1 .x21 (by decide)).trans hinv_br.2.2.2.2.1, show (264 : BitVec 12) = BitVec.ofNat 12 264 from rfl, bv64_add_sext12_nat (off := 264) (by decide)]) h264r.1 h264r.2.1 h264r.2.2.2 (by decide)
    have hme2_br : e2.mem = br.mem := hme2.trans hme1
    by_cases hja : j = a
    · -- Leaf: BEQ x5 x6 -> 1744
      subst hja
      obtain ⟨e3, re3, hpce3, hme3, hre3⟩ := step_br_ex (regions := regions) (s := e2) (idx := 1738) (target := 1744) (by omega) hpce2 dec_1738 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [(hre2 .x5 (by decide)).trans (hx5_e1.trans h408_br), hx6_e2, show rdW e1 (sb + 264) = rdW br (sb + 264) by simp [rdW, MachineState.getMem, hme1], h264_br]
            simp only [beq_self_eq_true, ite_true, hpce2]
            rw [show (24 : BitVec 13) = BitVec.ofNat 13 24 from rfl]
            exact congrArg e2.setPC (pc_branch_fwd (idx := 1738) (target := 1744) (off := 24) (by decide) (by decide)))
      have hme3_cmp : e3.mem = cmp.mem := hme3.trans (hme2_br.trans hmbr)
      refine ⟨e3, (r_to_cmp.thenDo (GuardedRunsLe.of_exact (((rbr.thenDo re1).thenDo re2).thenDo re3))).mono (by omega) (by simp only [instructionCycles]; omega),
        fun r hr h1 => by
          have hn : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
          exact (hre3 r).trans ((hre2 r hn.2).trans ((hre1 r hn.1).trans (hcs_br r hr h1))),
        hcmps_s.trans (MemExcept.of_mem_eq hme3_cmp _),
        fun u hu => (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hme3_cmp]).trans (hpres_e_cmp 0 u (Or.inl ⟨by decide, hu⟩) (Or.inl (by decide))),
        fun u hu => (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hme3_cmp]).trans (hpres_e_cmp 1 u (Or.inl ⟨by decide, hu⟩) (Or.inl (by decide))),
        fun u hu => (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hme3_cmp]).trans (hpres_e_cmp 3 u (Or.inl ⟨by decide, hu⟩) (Or.inl (by decide))),
        fun u hu hne => (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hme3_cmp]).trans (hpres_e_cmp 4 u (by omega) (Or.inr hne)),
        getS_congr fun l hl => (hcmps_s.trans (MemExcept.of_mem_eq hme3_cmp _)) _ (by omega) (fun h => not_enumMod_zero_one ctx.he_tb ctx.htb_hdr ⟨by omega, by omega⟩ h.1),
        getS_congr fun l hl => (hcmps_s.trans (MemExcept.of_mem_eq hme3_cmp _)) _ (by omega) (fun h => not_enumMod_zero_one ctx.he_tb ctx.htb_hdr ⟨by omega, by omega⟩ h.1),
        (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hme3_cmp]).trans hbest_cmp,
        (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hme3_cmp]).trans hpj_cmp,
        fun hge => (by omega : False).elim,
        fun _ _ => ⟨hpce3, by rw [pe_rdW_of_mem_eq (s1 := e3) (s2 := cmp) (by simp [hme3_cmp]), h408_cmp]⟩,
        fun _ hlt' => (by omega : False).elim⟩
    · -- Descend: j := j - 1; fresh := 1; JAL 1281
      have hja_lt : a < j := by omega
      have hne_ja : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 a := fun h => hja (by
        have := congrArg BitVec.toNat h; rwa [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at this)
      obtain ⟨e3, re3, hpce3, hme3, hre3⟩ := step_br_ex (regions := regions) (s := e2) (idx := 1738) (target := 1739) (by omega) hpce2 dec_1738 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [(hre2 .x5 (by decide)).trans (hx5_e1.trans h408_br), hx6_e2, show rdW e1 (sb + 264) = rdW br (sb + 264) by simp [rdW, MachineState.getMem, hme1], h264_br]
            simp only [beq_iff_eq, hne_ja, ite_false, hpce2]; exact congrArg e2.setPC (pc_add4 1738))
      obtain ⟨e4, re4, hpce4, hme4, hx5_e4, hre4⟩ := step_alu_ex (regions := regions) (s := e3) (idx := 1739) (rd := .x5) (val := BitVec.ofNat 64 (j - 1)) (by omega) hpce3 dec_1739 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre3 .x5).trans ((hre2 .x5 (by decide)).trans (hx5_e1.trans h408_br)), enum_bv64_add_neg1 (by omega) (by omega)]) (by decide)
      obtain ⟨e5, re5, hpce5, hwre5, hfre5, hre5⟩ := step_sd_ex (regions := regions) (s := e4) (idx := 1740) (addr := sb + 408) (by omega) hpce4 dec_1740 (by rw [(hre4 .x21 (by decide)).trans ((hre3 .x21).trans ((hre2 .x21 (by decide)).trans ((hre1 .x21 (by decide)).trans hinv_br.2.2.2.2.1))), show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408w.1 h408w.2.1 h408w.2.2.1
      obtain ⟨e6, re6, hpce6, hme6, hx5_e6, hre6⟩ := step_alu_ex (regions := regions) (s := e5) (idx := 1741) (rd := .x5) (val := 1#64) (by omega) hpce5 dec_1741 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
      obtain ⟨e7, re7, hpce7, hwre7, hfre7, hre7⟩ := step_sd_ex (regions := regions) (s := e6) (idx := 1742) (addr := sb + 416) (by omega) hpce6 dec_1742 (by rw [(hre6 .x21 (by decide)).trans ((hre5 .x21).trans ((hre4 .x21 (by decide)).trans ((hre3 .x21).trans ((hre2 .x21 (by decide)).trans ((hre1 .x21 (by decide)).trans hinv_br.2.2.2.2.1))))), show (416 : BitVec 12) = BitVec.ofNat 12 416 from rfl, bv64_add_sext12_nat (off := 416) (by decide)]) h416w.1 h416w.2.1 h416w.2.2.1
      obtain ⟨e8, re8, hpce8, hme8, hre8⟩ := step_j_ex (regions := regions) (s := e7) (idx := 1743) (target := 1281) (by omega) hpce7 dec_1743 (pc_jal_bwd (off := 2095304) (by decide) (by decide) (by omega) (by decide))
      have hmem_e8_cmp : MemExcept cmp e8 (fun addr => addr = sb + 408 ∨ addr = sb + 416) := fun addr ha hnot => by
        rw [show rdW e8 addr = rdW e7 addr by simp [rdW, MachineState.getMem, hme8], hfre7 addr ha (by omega),
            show rdW e6 addr = rdW e5 addr by simp [rdW, MachineState.getMem, hme6], hfre5 addr ha (by omega)]
        simp [rdW, MachineState.getMem, hme4, hme3, hme2_br, hmbr]
      have hmem_e8_s : MemExcept s e8 (PrimalEnumLoopMod eBase k L sb tb) :=
        hcmps_s.trans (hmem_e8_cmp.mono fun addr ha => by
          rcases ha with rfl|rfl <;> exact ⟨Or.inr (Or.inr (by simp [EnumHdr])), by omega⟩)
      refine ⟨e8, (r_to_cmp.thenDo (GuardedRunsLe.of_exact ((((((((rbr.thenDo re1).thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo re8))).mono (by omega) (by simp only [instructionCycles]; omega),
        fun r hr h1 => by
          have hn : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
          exact (hre8 r).trans ((hre7 r).trans ((hre6 r hn.1).trans ((hre5 r).trans ((hre4 r hn.1).trans ((hre3 r).trans ((hre2 r hn.2).trans ((hre1 r hn.1).trans (hcs_br r hr h1)))))))),
        hmem_e8_s,
        fun u hu => by
          have hge := eAddr_ge eBase k L 0 u; have hle := eAddr_le_end (eBase := eBase) (L := L) (bank := 0) (Or.inl ⟨by decide, hu⟩)
          exact (getS_congr fun l hl => hmem_e8_cmp _ (by omega) (ctx.he_hdr.elim (fun h => by omega) (fun h => by omega))).trans (hpres_e_cmp 0 u (Or.inl ⟨by decide, hu⟩) (Or.inl (by decide))),
        fun u hu => by
          have hge := eAddr_ge eBase k L 1 u; have hle := eAddr_le_end (eBase := eBase) (L := L) (bank := 1) (Or.inl ⟨by decide, hu⟩)
          exact (getS_congr fun l hl => hmem_e8_cmp _ (by omega) (ctx.he_hdr.elim (fun h => by omega) (fun h => by omega))).trans (hpres_e_cmp 1 u (Or.inl ⟨by decide, hu⟩) (Or.inl (by decide))),
        fun u hu => by
          have hge := eAddr_ge eBase k L 3 u; have hle := eAddr_le_end (eBase := eBase) (L := L) (bank := 3) (Or.inl ⟨by decide, hu⟩)
          exact (getS_congr fun l hl => hmem_e8_cmp _ (by omega) (ctx.he_hdr.elim (fun h => by omega) (fun h => by omega))).trans (hpres_e_cmp 3 u (Or.inl ⟨by decide, hu⟩) (Or.inl (by decide))),
        fun u hu hne => by
          have hidx : (4 < 5 ∧ u < k) ∨ (4 = 4 ∧ u = k) := by omega
          have hge := eAddr_ge eBase k L 4 u; have hle := eAddr_le_end (eBase := eBase) (L := L) hidx
          exact (getS_congr fun l hl => hmem_e8_cmp _ (by omega) (ctx.he_hdr.elim (fun h => by omega) (fun h => by omega))).trans (hpres_e_cmp 4 u hidx (Or.inr hne)),
        getS_congr fun l hl => hmem_e8_s _ (by omega) (fun h => not_enumMod_zero_one ctx.he_tb ctx.htb_hdr ⟨by omega, by omega⟩ h.1),
        getS_congr fun l hl => hmem_e8_s _ (by omega) (fun h => not_enumMod_zero_one ctx.he_tb ctx.htb_hdr ⟨by omega, by omega⟩ h.1),
        (getS_congr fun l hl => hmem_e8_cmp _ (by omega) (ctx.htb_hdr.elim (fun h => by omega) (fun h => by omega))).trans hbest_cmp,
        by have hge := eAddr_ge eBase k L 4 j; have hle := eAddr_le_end (eBase := eBase) (L := L) (bank := 4) (Or.inl ⟨by decide, hjk⟩)
           exact (getS_congr fun l hl => hmem_e8_cmp _ (by omega) (ctx.he_hdr.elim (fun h => by omega) (fun h => by omega))).trans hpj_cmp,
        fun hge => (by omega : False).elim,
        fun _ heq => (hja heq).elim,
        fun _ _ => ⟨hpce8,
          by rw [pe_rdW_of_mem_eq (s1 := e8) (s2 := e7) (by simp [hme8]), hfre7 _ (by omega) (by omega),
                 pe_rdW_of_mem_eq (s1 := e6) (s2 := e5) (by simp [hme6]), hwre5, hx5_e4],
          by rw [pe_rdW_of_mem_eq (s1 := e8) (s2 := e7) (by simp [hme8]), hwre7, hx5_e6]⟩⟩


end HermiteSVP.Gen
