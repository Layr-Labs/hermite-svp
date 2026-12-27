import Submission.PrimalEnumFresh1A
import Submission.EnumCommon

set_option autoImplicit false

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

set_option maxHeartbeats 1200000 in
/-- Helper: `pe_fresh_part1` (`1286..1439`): computes `f`, `sj`, `rad2 = f * d_j`, and
`rad = Nat.sqrt (f * d_j - 1)`, or branches to `1787` (`pe_up`) if `f ≤ 0`. -/
theorem pe_fresh_part1 {regions : MemoryRegions} {bBase mBase eBase k L sb tb a c j : Nat}
    {B : Fin k → Fin k → Int} {best pjp1 : Int} {x : Nat → Int}
    (ctx : PrimalEnumCtx regions bBase mBase eBase k L sb tb a c B)
    (hj_lo : a ≤ j) (hj_hi : j < c)
    (hbest_pos : 0 < best)
    (hpjp1_nn : 0 ≤ pjp1)
    (hfit_f_mul : |bD (gramMat B) (j + 1) * best| < (2 ^ (64 * (2 * L) - 1) : Int) - 1)
    (hfit_qf : (bD (gramMat B) (j + 1) * best + bD (gramMat B) a - 1) / bD (gramMat B) a < (2 ^ (64 * L - 1) : Int))
    (hfit_f : |(bD (gramMat B) (j + 1) * best + bD (gramMat B) a - 1) / bD (gramMat B) a - pjp1| < (2 ^ (64 * L - 1) : Int))
    (hfit_sj : ∀ m, j + 1 ≤ m → m ≤ c → |peSjSum B x j (j + 1) m| < (2 ^ (64 * L - 1) : Int))
    (hfit_term : ∀ m, j + 1 ≤ m → m < c → |minorB (gramMat B) j m j * x m| < (2 ^ (64 * L - 1) : Int))
    (hfit_rad2 : |((bD (gramMat B) (j + 1) * best + bD (gramMat B) a - 1) / bD (gramMat B) a - pjp1) * bD (gramMat B) j| < (2 ^ (64 * (2 * L) - 1) : Int))
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1286))
    (hinv : PrimalEnumInv ctx s)
    (h408 : rdW s (sb + 408) = BitVec.ofNat 64 j)
    (hbest : getS s (tb + 16 * (8 * L)) L = best)
    (hpjp1 : peReadE s eBase k L 4 (j + 1) = pjp1)
    (hx : ∀ m, j + 1 ≤ m → m < c → peReadE s eBase k L 0 m = x m)
    (hzero : getS s (tb + 28 * (8 * L)) L = 0)
    (hzero2 : getS s (tb + 28 * (8 * L)) (2 * L) = 0) :
    let f : Int := (bD (gramMat B) (j + 1) * best + bD (gramMat B) a - 1) / bD (gramMat B) a - pjp1
    ∃ sf : State,
      GuardedRunsLe regions s sf (cPeFresh1 (c - (j + 1)) L) (cPeFresh1 (c - (j + 1)) L) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (PrimalEnumLoopMod eBase k L sb tb) ∧
      (∀ u, u < k → peReadE sf eBase k L 0 u = peReadE s eBase k L 0 u) ∧
      (∀ u, u < k → peReadE sf eBase k L 1 u = peReadE s eBase k L 1 u) ∧
      (∀ u, u < k → peReadE sf eBase k L 3 u = peReadE s eBase k L 3 u) ∧
      (∀ u, u ≤ k → peReadE sf eBase k L 4 u = peReadE s eBase k L 4 u) ∧
      getS sf (tb + 16 * (8 * L)) L = best ∧
      rdW sf (sb + 408) = BitVec.ofNat 64 j ∧
      (f ≤ 0 → sf.pc = BitVec.ofNat 64 (4096 + 4 * 1787)) ∧
      (0 < f →
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 1440) ∧
        getS sf (tb + 19 * (8 * L)) L = peSjSum B x j (j + 1) c ∧
        getS sf (tb + 18 * (8 * L)) L =
          (Nat.sqrt (((((bD (gramMat B) (j + 1) * best - pjp1 * bD (gramMat B) a) * bD (gramMat B) j +
            bD (gramMat B) a - 1) / bD (gramMat B) a) - 1).toNat) : Int)) := by
  intro f
  have hjk : j < k := lt_of_lt_of_le hj_hi ctx.hck
  have hL30 := ctx.hL30; have hk33 := ctx.hk33; have hdet := ctx.hdet
  have hh_lt := ctx.hhdr.lt_pow64
  have htb_lt : tb + 47 * (8 * L) ≤ 2 ^ 64 := by have := ctx.htb.lt_pow64; nlinarith only [this]
  have hm_lt : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by have := ctx.hm.lt_pow64; nlinarith only [this]
  have he_lt : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by have := ctx.he.lt_pow64; nlinarith only [this]
  have h408r := ctx.hhdr.slot (off := 51) (by decide)
  have h424w := ctx.hhdr.slot (off := 53) (by decide)
  have h9 := hinv.2.1; have h18 := hinv.2.2.1; have h22 := hinv.2.2.2.2.2.1
  have hda_pos : 0 < bD (gramMat B) a := bD_gram_pos B hdet (by omega)
  have hdj_pos : 0 < bD (gramMat B) j := bD_gram_pos B hdet (by omega)
  have hdjp1_pos : 0 < bD (gramMat B) (j + 1) := bD_gram_pos B hdet (by omega)
  obtain ⟨cmp, r_to_cmp, hpccmp, hcs_cmp, hcmps_s, hpres_e_cmp, h408_cmp, hf_cmp, h33_cmp, hx10_cmp⟩ :=
    pe_fresh_part1_to_cmp ctx hj_lo hj_hi hbest_pos hfit_f_mul hfit_qf hfit_f hpc hinv h408 hbest hpjp1 hzero
  by_cases hf_le : f ≤ 0
  · -- Branch taken: BGE x0 x10 -> 1787 (pe_up)
    have hge0 : (0#64 : BitVec 64).slt (cmp.getReg .x10) = false := by
      rw [hx10_cmp]; split_ifs <;> try omega
      all_goals decide
    obtain ⟨br, rbr, hpcbr, hmbr, hrbr⟩ := step_br_ex (regions := regions) (s := cmp) (idx := 1340) (target := 1787)
      (by omega) hpccmp dec_1340 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [getReg_x0, hge0]; simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpccmp]
          rw [show (1788 : BitVec 13) = BitVec.ofNat 13 1788 from rfl]
          exact congrArg cmp.setPC (pc_branch_fwd (idx := 1340) (target := 1787) (off := 1788) (by decide) (by decide)))
    refine ⟨br, (r_to_cmp.thenDo (GuardedRunsLe.of_exact rbr)).mono (by simp only [cPeFresh1, cPeFresh1Prefix]; omega) (by simp only [instructionCycles, cPeFresh1, cPeFresh1Prefix]; omega),
      fun r hr h1 => (hrbr r).trans (hcs_cmp r hr h1),
      (hcmps_s.mono fun _ h => pe_tmpMod_loopMod h).trans (MemExcept.of_mem_eq hmbr _),
      fun u hu => (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmbr]).trans (hpres_e_cmp 0 u (Or.inl ⟨by decide, hu⟩)),
      fun u hu => (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmbr]).trans (hpres_e_cmp 1 u (Or.inl ⟨by decide, hu⟩)),
      fun u hu => (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmbr]).trans (hpres_e_cmp 3 u (Or.inl ⟨by decide, hu⟩)),
      fun u hu => (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmbr]).trans (hpres_e_cmp 4 u (by omega)),
      (getS_congr fun l hl => by rw [pe_rdW_of_mem_eq hmbr]; exact hcmps_s _ (by omega) (not_tmpMod_best (by omega) (by omega))).trans hbest,
      by rw [pe_rdW_of_mem_eq (s1 := br) (s2 := cmp) (by simp [hmbr]), h408_cmp],
      fun _ => hpcbr, fun hpos => (by omega : False).elim⟩
  · -- Branch not taken: 0 < f, continue through 1341..1439
    have hf_pos : 0 < f := by omega
    have hlt0 : (0#64 : BitVec 64).slt (cmp.getReg .x10) = true := by
      rw [hx10_cmp]; split_ifs <;> try omega
      decide
    obtain ⟨br, rbr, hpcbr, hmbr, hrbr⟩ := step_br_ex (regions := regions) (s := cmp) (idx := 1340) (target := 1341)
      (by omega) hpccmp dec_1340 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [getReg_x0, hlt0]; simp only [not_true_eq_false, ite_false, hpccmp]; exact congrArg cmp.setPC (pc_add4 1340))
    have hcs_br : ∀ r, IsCalleeSaved r → r ≠ .x1 → br.getReg r = s.getReg r := fun r hr h1 => (hrbr r).trans (hcs_cmp r hr h1)
    have hmem_br_s : MemExcept s br (PrimalEnumTmpMod L sb tb) := hcmps_s.trans (MemExcept.of_mem_eq hmbr _)
    have hinv_br := peInv_preserve_tmp ctx hinv hcs_br hmem_br_s
    -- 1341..1345: bi_zero(tb[19], L)
    obtain ⟨z1, rz1, hpcz1, hmz1, hx10_z1, hrz1⟩ := step_alu_ex (regions := regions) (s := br) (idx := 1341) (rd := .x10) (val := BitVec.ofNat 64 19) (by omega) hpcbr dec_1341 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨z2, rz2, hpcz2, hmz2, hx10_z2, hrz2⟩ := step_alu_ex (regions := regions) (s := z1) (idx := 1342) (rd := .x10) (val := BitVec.ofNat 64 19 * BitVec.ofNat 64 (8 * L)) (by omega) hpcz1 dec_1342 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_z1, (hrz1 .x18 (by decide)).trans hinv_br.2.2.1]) (by decide)
    obtain ⟨z3, rz3, hpcz3, hmz3, hx10_z3, hrz3⟩ := step_alu_ex (regions := regions) (s := z2) (idx := 1343) (rd := .x10) (val := BitVec.ofNat 64 (tb + 19 * (8 * L))) (by omega) hpcz2 dec_1343 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrz2 .x22 (by decide)).trans ((hrz1 .x22 (by decide)).trans hinv_br.2.2.2.2.2.1), hx10_z2, ← BitVec.ofNat_mul, bv64_add]) (by decide)
    obtain ⟨z4, rz4, hpcz4, hmz4, hx11_z4, hrz4⟩ := step_alu_ex (regions := regions) (s := z3) (idx := 1344) (rd := .x11) (val := BitVec.ofNat 64 L) (by omega) hpcz3 dec_1344 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrz3 .x9 (by decide)).trans ((hrz2 .x9 (by decide)).trans ((hrz1 .x9 (by decide)).trans hinv_br.2.1)), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨z5, rz5, hpcz5, hmz5, hx1_z5, hrz5⟩ := step_jal_ex (regions := regions) (s := z4) (idx := 1345) (target := lbl_bi_zero) (by omega) hpcz4 dec_1345 (pc_jal_bwd (off := 2092136) (by decide) (by decide) (by omega) (by simp [lbl_bi_zero])) (by decide)
    obtain ⟨bz, rbz, hpcz, hregbz, hmembz, hUbz⟩ :=
      run_bi_zero (pe_slot_buf1 ctx.htb (slot := 19) (by omega)) (by omega) (by omega) hpcz5 hx1_z5
        ((hrz5 .x10 (by decide)).trans ((hrz4 .x10 (by decide)).trans hx10_z3))
        ((hrz5 .x11 (by decide)).trans hx11_z4)
    have hcs_bz : ∀ r, IsCalleeSaved r → r ≠ .x1 → bz.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregbz r hn.1).trans ((hrz5 r h1).trans ((hrz4 r hn.2.2).trans ((hrz3 r hn.2.1).trans ((hrz2 r hn.2.1).trans ((hrz1 r hn.2.1).trans (hcs_br r hr h1))))))
    have hmem_bz_s : MemExcept s bz (PrimalEnumTmpMod L sb tb) :=
      hmem_br_s.trans ((MemExcept.of_mem_eq (hmz5.trans (hmz4.trans (hmz3.trans (hmz2.trans hmz1)))) _).trans
        (MemExcept.of_memOnlyIn hmembz fun _ h1 h2 => pe_tb_tmpMod0 ctx.htb_hdr (by omega) (by omega) (by simp only [InRange]; omega)))
    have hinv_bz := peInv_preserve_tmp ctx hinv hcs_bz hmem_bz_s
    -- 1346..1348: sb[424] := j + 1
    have h408_bz : rdW bz (sb + 408) = BitVec.ofNat 64 j := by
      rw [hmembz.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
          pe_rdW_of_mem_eq (s1 := z5) (s2 := br) (by simp [hmz5, hmz4, hmz3, hmz2, hmz1]),
          pe_rdW_of_mem_eq (s1 := br) (s2 := cmp) (by simp [hmbr]), h408_cmp]
    obtain ⟨w1, rw1, hpcw1, hmw1, hx5_w1, hrw1⟩ := step_ld_ex (regions := regions) (s := bz) (idx := 1346) (addr := sb + 408) (by omega) hpcz dec_1346 (by rw [hinv_bz.2.2.2.2.1, show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
    obtain ⟨w2, rw2, hpcw2, hmw2, hx5_w2, hrw2⟩ := step_alu_ex (regions := regions) (s := w1) (idx := 1347) (rd := .x5) (val := BitVec.ofNat 64 (j + 1)) (by omega) hpcw1 dec_1347 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_w1, h408_bz, bv64_add_one (by omega)]) (by decide)
    obtain ⟨w3, rw3, hpcw3, hwrw3, hfrw3, hrw3⟩ := step_sd_ex (regions := regions) (s := w2) (idx := 1348) (addr := sb + 424) (by omega) hpcw2 dec_1348 (by rw [(hrw2 .x21 (by decide)).trans ((hrw1 .x21 (by decide)).trans hinv_bz.2.2.2.2.1), show (424 : BitVec 12) = BitVec.ofNat 12 424 from rfl, bv64_add_sext12_nat (off := 424) (by decide)]) h424w.1 h424w.2.1 h424w.2.2.1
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
    -- 1349..1375: pe_sj_loop_1
    obtain ⟨sj, rsj, hpcsj, hcssj, hmemsj, hsj_val⟩ :=
      pe_sj_loop_1 ctx hj_hi (j + 1) le_rfl (by omega) x 0
        (fun m hm1 hm2 => by simpa only [zero_add] using hfit_sj m hm1 hm2)
        w3 hpcw3 hinv_w3 h408_w3 (by rw [hwrw3, hx5_w2]) hsj0_w3
        (fun m hm1 hm2 => by
          have hge := eAddr_ge eBase k L 0 m; have hle := eAddr_le_end (eBase := eBase) (L := L) (bank := 0) (Or.inl ⟨by decide, lt_of_lt_of_le hm2 ctx.hck⟩)
          rw [show peReadE w3 eBase k L 0 m = peReadE s eBase k L 0 m from getS_congr fun l hl =>
            hmem_w3_s _ (by omega) (not_tmpMod_eBase ctx.he_tb ctx.he_hdr (by omega) (by omega))]
          exact hx m hm1 hm2)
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
    -- 1376..1393: tb[44] := d_j
    have h_dj_blk : ∃ dj : State, GuardedRunsLe regions sj dj (20 + (3 + 8 * L)) (24 + (3 + 8 * L)) ∧
        dj.pc = BitVec.ofNat 64 (4096 + 4 * 1394) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → dj.getReg r = s.getReg r) ∧
        MemOnlyIn sj dj (tb + 44 * (8 * L)) (tb + 45 * (8 * L)) ∧
        getS dj (tb + 44 * (8 * L)) L = bD (gramMat B) j := by
      obtain ⟨d1, rd1, hpcd1, hmd1, hx5_d1, hrd1⟩ := step_ld_ex (regions := regions) (s := sj) (idx := 1376) (addr := sb + 408) (by omega) hpcsj dec_1376 (by rw [hinv_sj.2.2.2.2.1, show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
      have hsrc : ∃ d2 : State, GuardedRunsLe regions d1 d2 8 10 ∧
          d2.pc = BitVec.ofNat 64 (4096 + 4 * 1389) ∧
          d2.mem = sj.mem ∧
          d2.getReg .x11 = BitVec.ofNat 64 (if j = 0 then tb + 30 * (8 * L) else triAddr mBase L (j - 1) (j - 1)) ∧
          (∀ r, IsCalleeSaved r → r ≠ .x1 → d2.getReg r = s.getReg r) := by
        by_cases hj0 : j = 0
        · subst hj0
          obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_br_ex (regions := regions) (s := d1) (idx := 1377) (target := 1378) (by omega) hpcd1 dec_1377 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
            (by dsimp only [execInstrBr]; rw [hx5_d1, h408_sj, getReg_x0]; simp [hpcd1, pc_add4])
          obtain ⟨t2, rt2, hpct2, hmt2, hx11_t2, hrt2⟩ := step_alu_ex (regions := regions) (s := t1) (idx := 1378) (rd := .x11) (val := 30#64) (by omega) hpct1 dec_1378 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
          obtain ⟨t3, rt3, hpct3, hmt3, hx11_t3, hrt3⟩ := step_alu_ex (regions := regions) (s := t2) (idx := 1379) (rd := .x11) (val := BitVec.ofNat 64 30 * BitVec.ofNat 64 (8 * L)) (by omega) hpct2 dec_1379 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_t2, (hrt2 .x18 (by decide)).trans ((hrt1 .x18).trans ((hrd1 .x18 (by decide)).trans hinv_sj.2.2.1))]) (by decide)
          obtain ⟨t4, rt4, hpct4, hmt4, hx11_t4, hrt4⟩ := step_alu_ex (regions := regions) (s := t3) (idx := 1380) (rd := .x11) (val := BitVec.ofNat 64 (tb + 30 * (8 * L))) (by omega) hpct3 dec_1380 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrt3 .x22 (by decide)).trans ((hrt2 .x22 (by decide)).trans ((hrt1 .x22).trans ((hrd1 .x22 (by decide)).trans hinv_sj.2.2.2.2.2.1))), hx11_t3, ← BitVec.ofNat_mul, bv64_add]) (by decide)
          obtain ⟨t5, rt5, hpct5, hmt5, hrt5⟩ := step_j_ex (regions := regions) (s := t4) (idx := 1381) (target := 1389) (by omega) hpct4 dec_1381 (pc_jal_fwd (off := 32) (by decide) (by decide))
          exact ⟨t5, (GuardedRunsLe.of_exact ((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5)).mono (by omega) (by simp only [instructionCycles]; omega), hpct5,
            hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans hmd1)))),
            by rw [hrt5 .x11, hx11_t4]; rfl,
            fun r hr h1 => by
              have hn : r ≠ .x5 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
              exact (hrt5 r).trans ((hrt4 r hn.2).trans ((hrt3 r hn.2).trans ((hrt2 r hn.2).trans ((hrt1 r).trans ((hrd1 r hn.1).trans (hcs_sj r hr h1))))))⟩
        · have hj1 : 1 ≤ j := by omega
          have hne0 : BitVec.ofNat 64 j ≠ 0#64 := fun h => hj0 (by have := congrArg BitVec.toNat h; rw [bv64_toNat_eq (by omega)] at this; simpa using this)
          obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_br_ex (regions := regions) (s := d1) (idx := 1377) (target := 1382) (by omega) hpcd1 dec_1377 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
            (by dsimp only [execInstrBr]; rw [hx5_d1, h408_sj, getReg_x0]; simp only [bne_iff_ne, ne_eq, hne0, not_false_eq_true, ite_true, hpcd1]
                rw [show (20 : BitVec 13) = BitVec.ofNat 13 20 from rfl]
                exact congrArg d1.setPC (pc_branch_fwd (idx := 1377) (target := 1382) (off := 20) (by decide) (by decide)))
          obtain ⟨t2, rt2, hpct2, hmt2, hx28_t2, hrt2⟩ := step_alu_ex (regions := regions) (s := t1) (idx := 1382) (rd := .x28) (val := BitVec.ofNat 64 (j - 1)) (by omega) hpct1 dec_1382 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrt1 .x5).trans (hx5_d1.trans h408_sj), enum_bv64_add_neg1 hj1 (by omega)]) (by decide)
          obtain ⟨t3, rt3, hpct3, hmt3, hx11_t3, hrt3⟩ := step_alu_ex (regions := regions) (s := t2) (idx := 1383) (rd := .x11) (val := BitVec.ofNat 64 (j - 1) + 1#64) (by omega) hpct2 dec_1383 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_t2]; rfl) (by decide)
          obtain ⟨t4, rt4, hpct4, hmt4, hx11_t4, hrt4⟩ := step_alu_ex (regions := regions) (s := t3) (idx := 1384) (rd := .x11) (val := BitVec.ofNat 64 (j - 1) * (BitVec.ofNat 64 (j - 1) + 1#64)) (by omega) hpct3 dec_1384 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrt3 .x28 (by decide)).trans hx28_t2, hx11_t3]) (by decide)
          obtain ⟨t5, rt5, hpct5, hmt5, hx11_t5, hrt5⟩ := step_alu_ex (regions := regions) (s := t4) (idx := 1385) (rd := .x11) (val := BitVec.ofNat 64 ((j - 1) * j / 2)) (by omega) hpct4 dec_1385 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_t4]; rw [show BitVec.toNat (1 : BitVec 6) = 1 by decide]; congr 2; have := pe_bv64_tri_idx (m := j - 1) (by omega); simpa [show j - 1 + 1 = j by omega] using this) (by decide)
          obtain ⟨t6, rt6, hpct6, hmt6, hx11_t6, hrt6⟩ := step_alu_ex (regions := regions) (s := t5) (idx := 1386) (rd := .x11) (val := BitVec.ofNat 64 ((j - 1) * j / 2) + BitVec.ofNat 64 (j - 1)) (by omega) hpct5 dec_1386 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_t5, (hrt5 .x28 (by decide)).trans ((hrt4 .x28 (by decide)).trans ((hrt3 .x28 (by decide)).trans hx28_t2))]) (by decide)
          obtain ⟨t7, rt7, hpct7, hmt7, hx11_t7, hrt7⟩ := step_alu_ex (regions := regions) (s := t6) (idx := 1387) (rd := .x11) (val := (BitVec.ofNat 64 ((j - 1) * j / 2) + BitVec.ofNat 64 (j - 1)) * BitVec.ofNat 64 (8 * L)) (by omega) hpct6 dec_1387 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_t6, (hrt6 .x18 (by decide)).trans ((hrt5 .x18 (by decide)).trans ((hrt4 .x18 (by decide)).trans ((hrt3 .x18 (by decide)).trans ((hrt2 .x18 (by decide)).trans ((hrt1 .x18).trans ((hrd1 .x18 (by decide)).trans hinv_sj.2.2.1))))))]) (by decide)
          have htri_jm_le := triAddr_le_end (mBase := mBase) (L := L) (show j - 1 < k by omega) le_rfl
          have htri_jm_ge := triAddr_ge mBase L (j - 1) (j - 1)
          have htri_addr : BitVec.ofNat 64 mBase + (BitVec.ofNat 64 ((j - 1) * j / 2) + BitVec.ofNat 64 (j - 1)) * BitVec.ofNat 64 (8 * L) =
              BitVec.ofNat 64 (triAddr mBase L (j - 1) (j - 1)) := by
            simpa [show j - 1 + 1 = j by omega] using pe_bv64_tri_addr (mBase := mBase) (L := L) (m := j - 1) (j := j - 1) (by unfold triAddr triIdx at htri_jm_le; omega)
          obtain ⟨t8, rt8, hpct8, hmt8, hx11_t8, hrt8⟩ := step_alu_ex (regions := regions) (s := t7) (idx := 1388) (rd := .x11) (val := BitVec.ofNat 64 (triAddr mBase L (j - 1) (j - 1))) (by omega) hpct7 dec_1388 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrt7 .x24 (by decide)).trans ((hrt6 .x24 (by decide)).trans ((hrt5 .x24 (by decide)).trans ((hrt4 .x24 (by decide)).trans ((hrt3 .x24 (by decide)).trans ((hrt2 .x24 (by decide)).trans ((hrt1 .x24).trans ((hrd1 .x24 (by decide)).trans hinv_sj.2.2.2.2.2.2.2.1))))))), hx11_t7, htri_addr]) (by decide)
          exact ⟨t8, (GuardedRunsLe.of_exact (((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8)).mono (by omega) (by simp only [instructionCycles]; omega), hpct8,
            hmt8.trans (hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans hmd1))))))),
            by rw [hx11_t8, ite_eq_right hj0],
            fun r hr h1 => by
              have hn : r ≠ .x5 ∧ r ≠ .x11 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
              exact (hrt8 r hn.2.1).trans ((hrt7 r hn.2.1).trans ((hrt6 r hn.2.1).trans ((hrt5 r hn.2.1).trans ((hrt4 r hn.2.1).trans ((hrt3 r hn.2.1).trans ((hrt2 r hn.2.2).trans ((hrt1 r).trans ((hrd1 r hn.1).trans (hcs_sj r hr h1)))))))))⟩
      obtain ⟨d2, rd2, hpcd2, hmd2_sj, hx11_d2, hcsd2⟩ := hsrc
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
      obtain ⟨e1, re1, hpce1, hme1, hx10_e1, hre1⟩ := step_alu_ex (regions := regions) (s := d2) (idx := 1389) (rd := .x10) (val := 44#64) (by omega) hpcd2 dec_1389 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
      obtain ⟨e2, re2, hpce2, hme2, hx10_e2, hre2⟩ := step_alu_ex (regions := regions) (s := e1) (idx := 1390) (rd := .x10) (val := BitVec.ofNat 64 44 * BitVec.ofNat 64 (8 * L)) (by omega) hpce1 dec_1390 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_e1, (hre1 .x18 (by decide)).trans ((hcsd2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans h18)]) (by decide)
      obtain ⟨e3, re3, hpce3, hme3, hx10_e3, hre3⟩ := step_alu_ex (regions := regions) (s := e2) (idx := 1391) (rd := .x10) (val := BitVec.ofNat 64 (tb + 44 * (8 * L))) (by omega) hpce2 dec_1391 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre2 .x22 (by decide)).trans ((hre1 .x22 (by decide)).trans ((hcsd2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans h22)), hx10_e2, ← BitVec.ofNat_mul, bv64_add]) (by decide)
      obtain ⟨e4, re4, hpce4, hme4, hx12_e4, hre4⟩ := step_alu_ex (regions := regions) (s := e3) (idx := 1392) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpce3 dec_1392 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hcsd2 .x9 (by simp [IsCalleeSaved]) (by decide)).trans h9))), sext12_zero, BitVec.add_zero]) (by decide)
      obtain ⟨e5, re5, hpce5, hme5, hx1_e5, hre5⟩ := step_jal_ex (regions := regions) (s := e4) (idx := 1393) (target := lbl_bi_copy) (by omega) hpce4 dec_1393 (pc_jal_bwd (off := 2091976) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
      have hme5_sj : e5.mem = sj.mem := hme5.trans (hme4.trans (hme3.trans (hme2.trans (hme1.trans hmd2_sj))))
      obtain ⟨cpj, rcpj, hpccpj, hregcpj, hmemcpj, _, hScpj⟩ :=
        run_bi_copy (pe_slot_buf1 ctx.htb (slot := 44) (by omega)) h_dj_buf (Or.inr h_dj_disj) (by omega) (by omega)
          hpce5 hx1_e5
          ((hre5 .x10 (by decide)).trans ((hre4 .x10 (by decide)).trans hx10_e3))
          ((hre5 .x11 (by decide)).trans ((hre4 .x11 (by decide)).trans ((hre3 .x11 (by decide)).trans ((hre2 .x11 (by decide)).trans ((hre1 .x11 (by decide)).trans hx11_d2)))))
          ((hre5 .x12 (by decide)).trans hx12_e4)
      have hdj_cpj : getS cpj (tb + 44 * (8 * L)) L = bD (gramMat B) j := by
        rw [hScpj, show getS e5 djAddr L = getS sj djAddr L from getS_congr (fun _ _ => by simp [rdW, MachineState.getMem, hme5_sj])]
        dsimp only [djAddr]; split_ifs with hj0
        · subst hj0; rw [hinv_sj.2.2.2.2.2.2.2.2.2.2.2.1, bD_zero]
        · rw [hinv_sj.2.2.2.2.2.2.2.2.2.2.2.2 (j - 1) (j - 1) (by omega) le_rfl, minorB_diag (gramMat B) (by omega), show j - 1 + 1 = j by omega]
      refine ⟨cpj, (((GuardedRunsLe.of_exact rd1).thenDo rd2).thenDo ((GuardedRunsLe.of_exact ((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5)).thenDo rcpj)).mono (by omega) (by simp only [instructionCycles]; omega),
        hpccpj, fun r hr h1 => by
          have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
          exact (hregcpj r hn.1).trans ((hre5 r h1).trans ((hre4 r hn.2.2.2).trans ((hre3 r hn.2.1).trans ((hre2 r hn.2.1).trans ((hre1 r hn.2.1).trans (hcsd2 r hr h1)))))),
        (MemOnlyIn.of_mem_eq hme5_sj _ _).trans (by simpa only [show tb + 44 * (8 * L) + 8 * L = tb + 45 * (8 * L) by ring] using hmemcpj), hdj_cpj⟩
    obtain ⟨dj, rdj, hpcdj, hcsdj, hmemdj, hdj_val⟩ := h_dj_blk
    have hmem_dj_s : MemExcept s dj (PrimalEnumTmpMod L sb tb) :=
      hmem_sj_s.trans (MemExcept.of_memOnlyIn hmemdj fun _ h1 h2 => pe_tb_tmpMod44 ctx.htb_hdr (by omega) (by omega))
    have hinv_dj := peInv_preserve_tmp ctx hinv hcsdj hmem_dj_s
    have hf_dj : getS dj (tb + 24 * (8 * L)) L = f := by
      rw [show getS dj _ L = getS sj _ L from getS_congr fun l hl => hmemdj _ (by omega) (Or.inl (by omega)),
          show getS sj _ L = getS w3 _ L from getS_congr fun l hl => hmemsj _ (by omega) (by rintro (h|h|h|h|h) <;> [simp only [InRange] at h; simp only [InRange] at h; simp only [InRange] at h; (have ⟨_, _⟩ := pe_mulsHdr_bounds h; rcases ctx.htb_hdr with h1|h1 <;> omega); exact ctx.htb_hdr.elim (fun h1 => by omega) (fun h1 => by omega)] <;> omega),
          show getS w3 _ L = getS bz _ L from getS_congr fun l hl => by rw [hfrw3 _ (by omega) (ctx.htb_hdr.elim (fun h => by omega) (fun h => by omega))]; simp [rdW, MachineState.getMem, hmw2, hmw1],
          show getS bz _ L = getS br _ L from getS_congr fun l hl => by rw [hmembz _ (by omega) (Or.inr (by omega))]; simp [rdW, MachineState.getMem, hmz5, hmz4, hmz3, hmz2, hmz1],
          show getS br _ L = getS cmp _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmbr],
          hf_cmp]
    -- 1394..1404: exact_rhs(isDual = 0) + 9 NOPs -> tb[20] = cdiv((d_{j+1}*best - P[j+1]*d_a)*d_j, d_a)
    let erhsVal : Int := ((bD (gramMat B) (j + 1) * best - pjp1 * bD (gramMat B) a) * bD (gramMat B) j + bD (gramMat B) a - 1) / bD (gramMat B) a
    obtain ⟨r1, rr1, hpcr1, hmr1, hx10_r1, hrr1⟩ := step_alu_ex (regions := regions) (s := dj) (idx := 1394) (rd := .x10) (val := 0#64) (by omega) hpcdj dec_1394 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨r2, rr2, hpcr2, hmr2, hx1_r2, hrr2⟩ := step_jal_ex (regions := regions) (s := r1) (idx := 1395) (target := lbl_exact_rhs) (by omega) hpcr1 dec_1395 (pc_jal_fwd (idx := 1395) (target := lbl_exact_rhs) (off := 5580) (by decide) (by decide)) (by decide)
    have hmr2_dj : r2.mem = dj.mem := hmr2.trans hmr1
    have hinv_r2 : PrimalEnumInv ctx r2 := peInv_preserve ctx hinv_dj
      (fun r hr h1 => by
        have hn : r ≠ .x10 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
        exact (hrr2 r h1).trans (hrr1 r hn))
      (MemExcept.of_mem_eq hmr2_dj _)
    have hda_r2 : let dp := (rdW r2 (sb + 312)).toNat
        BufOk regions dp L false ∧ (dp + 8 * L ≤ tb ∨ tb + 26 * (8 * L) ≤ dp) ∧
        (dp + 8 * L ≤ sb ∨ sb + 512 ≤ dp) ∧ getS r2 dp L = bD (gramMat B) a := by
      rw [hinv_r2.2.2.2.2.2.2.2.2.2.2.1]
      by_cases ha0 : a = 0
      · subst ha0
        simp only [ite_true]
        rw [bv64_toNat_eq (by omega : tb + 30 * (8 * L) < 2 ^ 64)]
        exact ⟨ctx.h_tone, Or.inr (by omega), ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)),
          by simpa [bD_zero] using hinv_r2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      · simp only [ha0, ite_false]
        have ha_m1 : a - 1 < k := by omega
        have htri_le := triAddr_le_end (mBase := mBase) (L := L) ha_m1 le_rfl
        have htri_ge := triAddr_ge mBase L (a - 1) (a - 1)
        rw [bv64_toNat_eq (by omega : triAddr mBase L (a - 1) (a - 1) < 2 ^ 64)]
        exact ⟨triAddr_buf ctx.hm ha_m1 le_rfl,
          ctx.hm_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)),
          ctx.hm_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)),
          by rw [hinv_r2.2.2.2.2.2.2.2.2.2.2.2.2 (a - 1) (a - 1) ha_m1 le_rfl, minorB_diag (gramMat B) ha_m1, show a - 1 + 1 = a by omega]⟩
    have hN_r2 : getS r2 (tb + 33 * (8 * L)) (2 * L) = bD (gramMat B) (j + 1) * best := by
      rw [show getS r2 _ (2 * L) = getS dj _ (2 * L) from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmr2_dj],
          show getS dj _ (2 * L) = getS sj _ (2 * L) from getS_congr fun l hl => hmemdj _ (by omega) (Or.inl (by omega)),
          show getS sj _ (2 * L) = getS w3 _ (2 * L) from getS_congr fun l hl => hmemsj _ (by omega) (by rintro (h|h|h|h|h) <;> [simp only [InRange] at h; simp only [InRange] at h; simp only [InRange] at h; (have ⟨_, _⟩ := pe_mulsHdr_bounds h; rcases ctx.htb_hdr with h1|h1 <;> omega); exact ctx.htb_hdr.elim (fun h1 => by omega) (fun h1 => by omega)] <;> omega),
          show getS w3 _ (2 * L) = getS bz _ (2 * L) from getS_congr fun l hl => by rw [hfrw3 _ (by omega) (ctx.htb_hdr.elim (fun h => by omega) (fun h => by omega))]; simp [rdW, MachineState.getMem, hmw2, hmw1],
          show getS bz _ (2 * L) = getS br _ (2 * L) from getS_congr fun l hl => by rw [hmembz _ (by omega) (Or.inr (by omega))]; simp [rdW, MachineState.getMem, hmz5, hmz4, hmz3, hmz2, hmz1],
          show getS br _ (2 * L) = getS cmp _ (2 * L) from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmbr],
          h33_cmp]
    have hP_r2 : getS r2 (eAddr eBase k L 4 (if (0 : Nat) = 0 then j + 1 else j)) L = pjp1 := by
      simp only [ite_true]
      exact (getS_congr fun l hl => by
        rw [pe_rdW_of_mem_eq (s1 := r2) (s2 := dj) (by simp [hmr2_dj])]
        have he_ge := eAddr_ge eBase k L 4 (j + 1)
        have he_end := eAddr_le_end (eBase := eBase) (L := L) (by omega : (4 < 5 ∧ j + 1 < k) ∨ (4 = 4 ∧ j + 1 = k))
        exact hmem_dj_s _ (by omega) (not_tmpMod_eBase ctx.he_tb ctx.he_hdr (by omega) (by omega))).trans hpjp1
    have hdmul_r2 : getS r2 (if (0 : Nat) = 0 then tb + 44 * (8 * L) else triAddr mBase L j j) L = bD (gramMat B) j := by
      simp only [ite_true]
      exact (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmr2_dj]).trans hdj_val
    have hda_ub : bD (gramMat B) a ≤ 2 ^ 1848 := pe_bD_le B hk33 ctx.hrows.1 (by omega)
    have hdj_ub : bD (gramMat B) j ≤ 2 ^ 1848 := pe_bD_le B hk33 ctx.hrows.1 (by omega)
    have h1919_f : 64 * L - 1 = 1919 := by omega
    have h3839_f : 64 * (2 * L) - 1 = 3839 := by omega
    have hq_le_cdiv : bD (gramMat B) (j + 1) * best / bD (gramMat B) a ≤
        (bD (gramMat B) (j + 1) * best + bD (gramMat B) a - 1) / bD (gramMat B) a :=
      Int.ediv_le_ediv hda_pos (by omega)
    have hcdiv_le_q1 : (bD (gramMat B) (j + 1) * best + bD (gramMat B) a - 1) / bD (gramMat B) a ≤
        bD (gramMat B) (j + 1) * best / bD (gramMat B) a + 1 := by
      have h1 := Int.mul_ediv_add_emod (bD (gramMat B) (j + 1) * best) (bD (gramMat B) a)
      have h2 := Int.emod_lt_of_pos (bD (gramMat B) (j + 1) * best) hda_pos
      have h3 := Int.mul_ediv_add_emod (bD (gramMat B) (j + 1) * best + bD (gramMat B) a - 1) (bD (gramMat B) a)
      have h4 := Int.emod_nonneg (bD (gramMat B) (j + 1) * best + bD (gramMat B) a - 1) hda_pos.ne'
      nlinarith only [h1, h2, h3, h4, hda_pos]
    have hq_diff_nn : 0 ≤ bD (gramMat B) (j + 1) * best / bD (gramMat B) a - pjp1 := by
      dsimp only [f] at hf_pos; omega
    have hq_diff_le : bD (gramMat B) (j + 1) * best / bD (gramMat B) a - pjp1 ≤ f := by
      dsimp only [f]; omega
    have hmod_mul_lt : (bD (gramMat B) (j + 1) * best) % bD (gramMat B) a * bD (gramMat B) j <
        (2 ^ (64 * (2 * L) - 1) : Int) - 1 := by
      have hr_nn := Int.emod_nonneg (bD (gramMat B) (j + 1) * best) hda_pos.ne'
      have hr_lt := Int.emod_lt_of_pos (bD (gramMat B) (j + 1) * best) hda_pos
      have hprod : (bD (gramMat B) (j + 1) * best) % bD (gramMat B) a * bD (gramMat B) j ≤ 2 ^ 3696 :=
        (mul_le_mul (hr_lt.le.trans hda_ub) hdj_ub hdj_pos.le (by positivity)).trans (by rw [← pow_add])
      rw [h3839_f]
      exact lt_sub_iff_add_lt.mpr (lt_of_le_of_lt (Int.add_le_add_right hprod 1) (pe_two_pow_add_one_lt (b := 3696) (c := 3839) (by omega) (by omega)))
    have hmod_cdiv_lt : ((bD (gramMat B) (j + 1) * best) % bD (gramMat B) a * bD (gramMat B) j + bD (gramMat B) a - 1) / bD (gramMat B) a <
        (2 ^ (64 * (2 * L) - 1) : Int) := by
      have hr_lt := Int.emod_lt_of_pos (bD (gramMat B) (j + 1) * best) hda_pos
      have hle_dj : ((bD (gramMat B) (j + 1) * best) % bD (gramMat B) a * bD (gramMat B) j + bD (gramMat B) a - 1) / bD (gramMat B) a ≤ bD (gramMat B) j := by
        have h3 := Int.mul_ediv_add_emod ((bD (gramMat B) (j + 1) * best) % bD (gramMat B) a * bD (gramMat B) j + bD (gramMat B) a - 1) (bD (gramMat B) a)
        have h4 := Int.emod_nonneg ((bD (gramMat B) (j + 1) * best) % bD (gramMat B) a * bD (gramMat B) j + bD (gramMat B) a - 1) hda_pos.ne'
        nlinarith only [hr_lt, h3, h4, hdj_pos, hda_pos]
      rw [h3839_f]
      exact lt_of_le_of_lt (hle_dj.trans hdj_ub) (pow_lt_pow_right₀ (by norm_num) (by omega))
    have herhs_fit : |erhsVal| < (2 ^ (64 * (2 * L) - 1) : Int) := by
      have hmod1 := Int.mul_ediv_add_emod (bD (gramMat B) (j + 1) * best + bD (gramMat B) a - 1) (bD (gramMat B) a)
      have hr1_nn := Int.emod_nonneg (bD (gramMat B) (j + 1) * best + bD (gramMat B) a - 1) hda_pos.ne'
      have hr1_lt := Int.emod_lt_of_pos (bD (gramMat B) (j + 1) * best + bD (gramMat B) a - 1) hda_pos
      have hdiff_pos : 0 < bD (gramMat B) (j + 1) * best - pjp1 * bD (gramMat B) a := by
        dsimp only [f] at hf_pos; nlinarith only [hf_pos, hda_pos, hmod1, hr1_nn]
      have hfda : bD (gramMat B) (j + 1) * best - pjp1 * bD (gramMat B) a ≤ f * bD (gramMat B) a := by
        dsimp only [f]; nlinarith only [hmod1, hr1_lt]
      have herhs_nn : 0 ≤ erhsVal :=
        Int.ediv_nonneg (by nlinarith only [hdiff_pos, hdj_pos, hda_pos]) hda_pos.le
      have herhs_le_fdj : erhsVal ≤ f * bD (gramMat B) j := by
        have hmul : (bD (gramMat B) (j + 1) * best - pjp1 * bD (gramMat B) a) * bD (gramMat B) j + bD (gramMat B) a - 1 < (f * bD (gramMat B) j + 1) * bD (gramMat B) a := by
          nlinarith only [hfda, hdj_pos, hda_pos]
        have hmod2 := Int.mul_ediv_add_emod ((bD (gramMat B) (j + 1) * best - pjp1 * bD (gramMat B) a) * bD (gramMat B) j + bD (gramMat B) a - 1) (bD (gramMat B) a)
        have hr2 := Int.emod_nonneg ((bD (gramMat B) (j + 1) * best - pjp1 * bD (gramMat B) a) * bD (gramMat B) j + bD (gramMat B) a - 1) hda_pos.ne'
        dsimp only [erhsVal]; nlinarith only [hmul, hda_pos, hmod2, hr2]
      rw [abs_of_nonneg herhs_nn]
      exact lt_of_le_of_lt (herhs_le_fdj.trans (le_abs_self _)) hfit_rad2
    obtain ⟨er, rer, hpcer, hreger, hmemer, herhs_val⟩ :=
      run_exact_rhs_gen (isDual := 0) hL30 hk33 (by omega) (Or.inl rfl) hjk (fun _ => by omega)
        ctx.hm ctx.he.toRead ctx.htb ctx.hhdr ctx.he_tb ctx.he_hdr ctx.hm_tb ctx.hm_hdr ctx.htb_hdr
        hda_pos (by rw [h1919_f]; exact lt_of_le_of_lt hda_ub (pow_lt_pow_right₀ (by norm_num) (by omega)))
        (mul_pos hdjp1_pos hbest_pos).le (by rw [abs_of_pos (mul_pos hdjp1_pos hbest_pos)] at hfit_f_mul; linarith only [hfit_f_mul])
        hpjp1_nn (hpjp1 ▸ (pe_getS_range s (eAddr eBase k L 4 (j + 1)) L (by omega)).2)
        hdj_pos (by rw [h1919_f]; exact lt_of_le_of_lt hdj_ub (pow_lt_pow_right₀ (by norm_num) (by omega)))
        (by rw [abs_of_nonneg hq_diff_nn]; exact lt_of_le_of_lt (hq_diff_le.trans (le_abs_self _)) hfit_f)
        (by rw [abs_of_nonneg (mul_nonneg hq_diff_nn hdj_pos.le)]; exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_right hq_diff_le hdj_pos.le).trans (le_abs_self _)) hfit_rad2)
        hmod_mul_lt hmod_cdiv_lt herhs_fit
        hpcr2 hx1_r2 hinv_r2.1 hinv_r2.2.1 ((hrr2 .x10 (by decide)).trans hx10_r1)
        hinv_r2.2.2.1 hinv_r2.2.2.2.2.1 hinv_r2.2.2.2.2.2.1 hinv_r2.2.2.2.2.2.2.1 hinv_r2.2.2.2.2.2.2.2.1
        (by rw [pe_rdW_of_mem_eq (s1 := r2) (s2 := dj) (by simp [hmr2_dj]), hmemdj.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))]; exact h408_sj)
        hda_r2 hN_r2 hP_r2 hdmul_r2
    obtain ⟨n1, rn1, hpcn1, hmn1, hrn1⟩ := step_br_ex (regions := regions) (s := er) (idx := 1396) (target := 1397) (by omega) hpcer dec_1396 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]; simp only [MachineState.setReg, beq_self_eq_true, ↓reduceIte]; rw [ hpcer]; exact congrArg er.setPC (pc_add4 1396))
    obtain ⟨n2, rn2, hpcn2, hmn2, hrn2⟩ := step_br_ex (regions := regions) (s := n1) (idx := 1397) (target := 1398) (by omega) hpcn1 dec_1397 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]; simp only [MachineState.setReg, beq_self_eq_true, ↓reduceIte]; rw [ hpcn1]; exact congrArg n1.setPC (pc_add4 1397))
    obtain ⟨n3, rn3, hpcn3, hmn3, hrn3⟩ := step_br_ex (regions := regions) (s := n2) (idx := 1398) (target := 1399) (by omega) hpcn2 dec_1398 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]; simp only [MachineState.setReg, beq_self_eq_true, ↓reduceIte]; rw [ hpcn2]; exact congrArg n2.setPC (pc_add4 1398))
    obtain ⟨n4, rn4, hpcn4, hmn4, hrn4⟩ := step_br_ex (regions := regions) (s := n3) (idx := 1399) (target := 1400) (by omega) hpcn3 dec_1399 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]; simp only [MachineState.setReg, beq_self_eq_true, ↓reduceIte]; rw [ hpcn3]; exact congrArg n3.setPC (pc_add4 1399))
    obtain ⟨n5, rn5, hpcn5, hmn5, hrn5⟩ := step_br_ex (regions := regions) (s := n4) (idx := 1400) (target := 1401) (by omega) hpcn4 dec_1400 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]; simp only [MachineState.setReg, beq_self_eq_true, ↓reduceIte]; rw [ hpcn4]; exact congrArg n4.setPC (pc_add4 1400))
    obtain ⟨n6, rn6, hpcn6, hmn6, hrn6⟩ := step_br_ex (regions := regions) (s := n5) (idx := 1401) (target := 1402) (by omega) hpcn5 dec_1401 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]; simp only [MachineState.setReg, beq_self_eq_true, ↓reduceIte]; rw [ hpcn5]; exact congrArg n5.setPC (pc_add4 1401))
    obtain ⟨n7, rn7, hpcn7, hmn7, hrn7⟩ := step_br_ex (regions := regions) (s := n6) (idx := 1402) (target := 1403) (by omega) hpcn6 dec_1402 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]; simp only [MachineState.setReg, beq_self_eq_true, ↓reduceIte]; rw [ hpcn6]; exact congrArg n6.setPC (pc_add4 1402))
    obtain ⟨n8, rn8, hpcn8, hmn8, hrn8⟩ := step_br_ex (regions := regions) (s := n7) (idx := 1403) (target := 1404) (by omega) hpcn7 dec_1403 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]; simp only [MachineState.setReg, beq_self_eq_true, ↓reduceIte]; rw [ hpcn7]; exact congrArg n7.setPC (pc_add4 1403))
    obtain ⟨pm2, rn9, hpcpm2, hmn9, hrn9⟩ := step_br_ex (regions := regions) (s := n8) (idx := 1404) (target := 1405) (by omega) hpcn8 dec_1404 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]; simp only [MachineState.setReg, beq_self_eq_true, ↓reduceIte]; rw [ hpcn8]; exact congrArg n8.setPC (pc_add4 1404))
    have hmn_er : pm2.mem = er.mem := hmn9.trans (hmn8.trans (hmn7.trans (hmn6.trans (hmn5.trans (hmn4.trans (hmn3.trans (hmn2.trans hmn1)))))))
    have rpm2 : GuardedRunsLe regions dj pm2 (11 + cExactRhs L) (11 + cExactRhs L) :=
      (((GuardedRunsLe.of_exact (rr1.thenDo rr2)).thenDo rer).thenDo (GuardedRunsLe.of_exact ((((((((rn1.thenDo rn2).thenDo rn3).thenDo rn4).thenDo rn5).thenDo rn6).thenDo rn7).thenDo rn8).thenDo rn9))).mono (by omega) (by simp only [instructionCycles]; omega)
    have hrad2_val : getS pm2 (tb + 20 * (8 * L)) (2 * L) = erhsVal :=
      (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmn_er]).trans herhs_val
    have hrad2_pos : 0 < erhsVal := by
      have hmod1 := Int.mul_ediv_add_emod (bD (gramMat B) (j + 1) * best + bD (gramMat B) a - 1) (bD (gramMat B) a)
      have hr1 := Int.emod_nonneg (bD (gramMat B) (j + 1) * best + bD (gramMat B) a - 1) hda_pos.ne'
      have hpos_num : 0 < bD (gramMat B) (j + 1) * best - pjp1 * bD (gramMat B) a := by
        dsimp only [f] at hf_pos; nlinarith only [hf_pos, hda_pos, hmod1, hr1]
      have h1 : 0 < (bD (gramMat B) (j + 1) * best - pjp1 * bD (gramMat B) a) * bD (gramMat B) j :=
        mul_pos hpos_num hdj_pos
      have hmod2 := Int.mul_ediv_add_emod ((bD (gramMat B) (j + 1) * best - pjp1 * bD (gramMat B) a) * bD (gramMat B) j + bD (gramMat B) a - 1) (bD (gramMat B) a)
      have hr2 := Int.emod_lt_of_pos ((bD (gramMat B) (j + 1) * best - pjp1 * bD (gramMat B) a) * bD (gramMat B) j + bD (gramMat B) a - 1) hda_pos
      dsimp only [erhsVal]; nlinarith only [h1, hda_pos, hmod2, hr2]
    have hcs_pm2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → pm2.getReg r = s.getReg r := fun r hr h1 => by
      have hn : r ≠ .x10 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrn9 r).trans ((hrn8 r).trans ((hrn7 r).trans ((hrn6 r).trans ((hrn5 r).trans ((hrn4 r).trans ((hrn3 r).trans ((hrn2 r).trans ((hrn1 r).trans ((hreger r hr h1).trans ((hrr2 r h1).trans ((hrr1 r hn).trans (hcsdj r hr h1))))))))))))
    have hmem_pm2_s : MemExcept s pm2 (PrimalEnumTmpMod L sb tb) :=
      hmem_dj_s.trans ((MemExcept.of_mem_eq hmr2_dj _).trans ((hmemer.mono fun _ ha => by
        rcases ha with (h|h)|h|h|h|h|h|h|h|h|h|h
        · exact ⟨Or.inl (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩),
            by rcases ctx.htb_hdr with h1|h1 <;> simp only [InRange] at h <;> omega,
            by simp only [InRange] at h ⊢; omega⟩
        · exact ⟨Or.inl (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩),
            by rcases ctx.htb_hdr with h1|h1 <;> simp only [InRange] at h <;> omega,
            by simp only [InRange] at h ⊢; omega⟩
        all_goals first
          | (subst h; exact ⟨Or.inr (by unfold EnumHdr; simp), by omega, by rcases ctx.htb_hdr with h1|h1 <;> (simp only [InRange]; omega)⟩)
          | exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))), by simp only [InRange] at h; omega, by rcases ctx.htb_hdr with h1|h1 <;> (simp only [InRange] at h ⊢; omega)⟩).trans (MemExcept.of_mem_eq hmn_er _)))
    have hinv_pm2 := peInv_preserve_tmp ctx hinv hcs_pm2 hmem_pm2_s
    -- 1405..1413: bi_cmp_s(tb[20], T_ZERO(28), 2*L) — always > 0 since f * d_j > 0
    obtain ⟨q1, rq1, hpcq1, hmq1, hx10_q1, hrq1⟩ := step_alu_ex (regions := regions) (s := pm2) (idx := 1405) (rd := .x10) (val := 20#64) (by omega) hpcpm2 dec_1405 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨q2, rq2, hpcq2, hmq2, hx10_q2, hrq2⟩ := step_alu_ex (regions := regions) (s := q1) (idx := 1406) (rd := .x10) (val := BitVec.ofNat 64 20 * BitVec.ofNat 64 (8 * L)) (by omega) hpcq1 dec_1406 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_q1, (hrq1 .x18 (by decide)).trans hinv_pm2.2.2.1]) (by decide)
    obtain ⟨q3, rq3, hpcq3, hmq3, hx10_q3, hrq3⟩ := step_alu_ex (regions := regions) (s := q2) (idx := 1407) (rd := .x10) (val := BitVec.ofNat 64 (tb + 20 * (8 * L))) (by omega) hpcq2 dec_1407 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrq2 .x22 (by decide)).trans ((hrq1 .x22 (by decide)).trans hinv_pm2.2.2.2.2.2.1), hx10_q2, ← BitVec.ofNat_mul, bv64_add]) (by decide)
    obtain ⟨q4, rq4, hpcq4, hmq4, hx11_q4, hrq4⟩ := step_alu_ex (regions := regions) (s := q3) (idx := 1408) (rd := .x11) (val := 28#64) (by omega) hpcq3 dec_1408 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨q5, rq5, hpcq5, hmq5, hx11_q5, hrq5⟩ := step_alu_ex (regions := regions) (s := q4) (idx := 1409) (rd := .x11) (val := BitVec.ofNat 64 28 * BitVec.ofNat 64 (8 * L)) (by omega) hpcq4 dec_1409 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_q4, (hrq4 .x18 (by decide)).trans ((hrq3 .x18 (by decide)).trans ((hrq2 .x18 (by decide)).trans ((hrq1 .x18 (by decide)).trans hinv_pm2.2.2.1)))]) (by decide)
    obtain ⟨q6, rq6, hpcq6, hmq6, hx11_q6, hrq6⟩ := step_alu_ex (regions := regions) (s := q5) (idx := 1410) (rd := .x11) (val := BitVec.ofNat 64 (tb + 28 * (8 * L))) (by omega) hpcq5 dec_1410 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrq5 .x22 (by decide)).trans ((hrq4 .x22 (by decide)).trans ((hrq3 .x22 (by decide)).trans ((hrq2 .x22 (by decide)).trans ((hrq1 .x22 (by decide)).trans hinv_pm2.2.2.2.2.2.1)))), hx11_q5, ← BitVec.ofNat_mul, bv64_add]) (by decide)
    obtain ⟨q7, rq7, hpcq7, hmq7, hx12_q7, hrq7⟩ := step_alu_ex (regions := regions) (s := q6) (idx := 1411) (rd := .x12) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpcq6 dec_1411 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrq6 .x9 (by decide)).trans ((hrq5 .x9 (by decide)).trans ((hrq4 .x9 (by decide)).trans ((hrq3 .x9 (by decide)).trans ((hrq2 .x9 (by decide)).trans ((hrq1 .x9 (by decide)).trans hinv_pm2.2.1))))), (by apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega : BitVec.ofNat 64 L <<< (1 : BitVec 6).toNat = BitVec.ofNat 64 (2 * L))]) (by decide)
    obtain ⟨q8, rq8, hpcq8, hmq8, hx1_q8, hrq8⟩ := step_jal_ex (regions := regions) (s := q7) (idx := 1412) (target := lbl_bi_cmp_s) (by omega) hpcq7 dec_1412 (pc_jal_bwd (off := 2092228) (by decide) (by decide) (by omega) (by simp [lbl_bi_cmp_s])) (by decide)
    have hmq8_pm2 : q8.mem = pm2.mem := hmq8.trans (hmq7.trans (hmq6.trans (hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans hmq1))))))
    obtain ⟨cp2, rcp2, hpccp2, hmcp2, hregcp2, hcp2_res⟩ :=
      run_bi_cmp_s (pe_slot_buf ctx.htb (slot := 20) (w := 2) (by omega)).toRead
        (pe_slot_buf ctx.htb (slot := 28) (w := 2) (by omega)).toRead
        (by omega) (by omega) (by omega) hpcq8 hx1_q8
        ((hrq8 .x10 (by decide)).trans ((hrq7 .x10 (by decide)).trans ((hrq6 .x10 (by decide)).trans ((hrq5 .x10 (by decide)).trans ((hrq4 .x10 (by decide)).trans hx10_q3)))))
        ((hrq8 .x11 (by decide)).trans ((hrq7 .x11 (by decide)).trans hx11_q6))
        ((hrq8 .x12 (by decide)).trans hx12_q7)
    have hz2_q8 : getS q8 (tb + 28 * (8 * L)) (2 * L) = 0 := by
      rw [show getS q8 _ (2 * L) = getS s _ (2 * L) from getS_congr fun l hl => by
        rw [pe_rdW_of_mem_eq (s1 := q8) (s2 := pm2) (by simp [hmq8_pm2])]
        exact hmem_pm2_s _ (by omega) (fun h => not_enumMod_zero_one ctx.he_tb ctx.htb_hdr ⟨by omega, by omega⟩ (pe_tmpMod_loopMod h).1), hzero2]
    have hrad2_q8 : getS q8 (tb + 20 * (8 * L)) (2 * L) = erhsVal :=
      (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmq8_pm2]).trans hrad2_val
    have hlt2 : (0#64 : BitVec 64).slt (cp2.getReg .x10) = true := by
      rw [hcp2_res, hrad2_q8, hz2_q8]; split_ifs <;> try omega
      decide
    obtain ⟨br2, rbr2, hpcbr2, hmbr2, hrbr2⟩ := step_br_ex (regions := regions) (s := cp2) (idx := 1413) (target := 1414)
      (by omega) hpccp2 dec_1413 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [getReg_x0, hlt2]; simp only [not_true_eq_false, ite_false, hpccp2]; exact congrArg cp2.setPC (pc_add4 1413))
    have hcs_br2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → br2.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrbr2 r).trans ((hregcp2 r hn.1 hn.2.1).trans ((hrq8 r h1).trans ((hrq7 r hn.2.2.2).trans ((hrq6 r hn.2.2.1).trans ((hrq5 r hn.2.2.1).trans ((hrq4 r hn.2.2.1).trans ((hrq3 r hn.2.1).trans ((hrq2 r hn.2.1).trans ((hrq1 r hn.2.1).trans (hcs_pm2 r hr h1))))))))))
    have hmem_br2_s : MemExcept s br2 (PrimalEnumTmpMod L sb tb) :=
      hmem_pm2_s.trans (MemExcept.of_mem_eq (hmbr2.trans (hmcp2.trans hmq8_pm2)) _)
    have hinv_br2 := peInv_preserve_tmp ctx hinv hcs_br2 hmem_br2_s
    -- 1414..1419: bi_copy(tb[0], T_ONE(30), L)
    obtain ⟨o1, ro1, hpco1, hmo1, hx10_o1, hro1⟩ := step_alu_ex (regions := regions) (s := br2) (idx := 1414) (rd := .x10) (val := BitVec.ofNat 64 tb) (by omega) hpcbr2 dec_1414 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hinv_br2.2.2.2.2.2.1, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨o2, ro2, hpco2, hmo2, hx11_o2, hro2⟩ := step_alu_ex (regions := regions) (s := o1) (idx := 1415) (rd := .x11) (val := 30#64) (by omega) hpco1 dec_1415 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨o3, ro3, hpco3, hmo3, hx11_o3, hro3⟩ := step_alu_ex (regions := regions) (s := o2) (idx := 1416) (rd := .x11) (val := BitVec.ofNat 64 30 * BitVec.ofNat 64 (8 * L)) (by omega) hpco2 dec_1416 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_o2, (hro2 .x18 (by decide)).trans ((hro1 .x18 (by decide)).trans hinv_br2.2.2.1)]) (by decide)
    obtain ⟨o4, ro4, hpco4, hmo4, hx11_o4, hro4⟩ := step_alu_ex (regions := regions) (s := o3) (idx := 1417) (rd := .x11) (val := BitVec.ofNat 64 (tb + 30 * (8 * L))) (by omega) hpco3 dec_1417 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hro3 .x22 (by decide)).trans ((hro2 .x22 (by decide)).trans ((hro1 .x22 (by decide)).trans hinv_br2.2.2.2.2.2.1)), hx11_o3, ← BitVec.ofNat_mul, bv64_add]) (by decide)
    obtain ⟨o5, ro5, hpco5, hmo5, hx12_o5, hro5⟩ := step_alu_ex (regions := regions) (s := o4) (idx := 1418) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpco4 dec_1418 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hro4 .x9 (by decide)).trans ((hro3 .x9 (by decide)).trans ((hro2 .x9 (by decide)).trans ((hro1 .x9 (by decide)).trans hinv_br2.2.1))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨o6, ro6, hpco6, hmo6, hx1_o6, hro6⟩ := step_jal_ex (regions := regions) (s := o5) (idx := 1419) (target := lbl_bi_copy) (by omega) hpco5 dec_1419 (pc_jal_bwd (off := 2091872) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
    have hmo6_br2 : o6.mem = br2.mem := hmo6.trans (hmo5.trans (hmo4.trans (hmo3.trans (hmo2.trans hmo1))))
    obtain ⟨one, rone, hpcone, hregone, hmemone, hUone, _⟩ :=
      run_bi_copy (pe_slot0_buf1 ctx.htb) ctx.h_tone (Or.inr (Or.inl (by omega))) (by omega) (by omega)
        hpco6 hx1_o6
        ((hro6 .x10 (by decide)).trans ((hro5 .x10 (by decide)).trans ((hro4 .x10 (by decide)).trans ((hro3 .x10 (by decide)).trans ((hro2 .x10 (by decide)).trans hx10_o1)))))
        ((hro6 .x11 (by decide)).trans ((hro5 .x11 (by decide)).trans hx11_o4))
        ((hro6 .x12 (by decide)).trans hx12_o5)
    -- 1420..1424: bi_zero(tb[1], L)
    have hcs_one : ∀ r, IsCalleeSaved r → r ≠ .x1 → one.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregone r hn.1).trans ((hro6 r h1).trans ((hro5 r hn.2.2.2).trans ((hro4 r hn.2.2.1).trans ((hro3 r hn.2.2.1).trans ((hro2 r hn.2.2.1).trans ((hro1 r hn.2.1).trans (hcs_br2 r hr h1)))))))
    have hmem_one_s : MemExcept s one (PrimalEnumTmpMod L sb tb) :=
      hmem_br2_s.trans ((MemExcept.of_mem_eq hmo6_br2 _).trans (MemExcept.of_memOnlyIn hmemone fun _ h1 h2 => pe_tb_tmpMod0 ctx.htb_hdr (by omega) (by omega) (by simp only [InRange]; omega)))
    have hinv_one := peInv_preserve_tmp ctx hinv hcs_one hmem_one_s
    obtain ⟨v1, rv1, hpcv1, hmv1, hx10_v1, hrv1⟩ := step_alu_ex (regions := regions) (s := one) (idx := 1420) (rd := .x10) (val := 1#64) (by omega) hpcone dec_1420 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨v2, rv2, hpcv2, hmv2, hx10_v2, hrv2⟩ := step_alu_ex (regions := regions) (s := v1) (idx := 1421) (rd := .x10) (val := BitVec.ofNat 64 (8 * L)) (by omega) hpcv1 dec_1421 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_v1, (hrv1 .x18 (by decide)).trans hinv_one.2.2.1, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.one_mul]) (by decide)
    obtain ⟨v3, rv3, hpcv3, hmv3, hx10_v3, hrv3⟩ := step_alu_ex (regions := regions) (s := v2) (idx := 1422) (rd := .x10) (val := BitVec.ofNat 64 (tb + 8 * L)) (by omega) hpcv2 dec_1422 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrv2 .x22 (by decide)).trans ((hrv1 .x22 (by decide)).trans hinv_one.2.2.2.2.2.1), hx10_v2, bv64_add]) (by decide)
    obtain ⟨v4, rv4, hpcv4, hmv4, hx11_v4, hrv4⟩ := step_alu_ex (regions := regions) (s := v3) (idx := 1423) (rd := .x11) (val := BitVec.ofNat 64 L) (by omega) hpcv3 dec_1423 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrv3 .x9 (by decide)).trans ((hrv2 .x9 (by decide)).trans ((hrv1 .x9 (by decide)).trans hinv_one.2.1)), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨v5, rv5, hpcv5, hmv5, hx1_v5, hrv5⟩ := step_jal_ex (regions := regions) (s := v4) (idx := 1424) (target := lbl_bi_zero) (by omega) hpcv4 dec_1424 (pc_jal_bwd (off := 2091820) (by decide) (by decide) (by omega) (by simp [lbl_bi_zero])) (by decide)
    have hmv5_one : v5.mem = one.mem := hmv5.trans (hmv4.trans (hmv3.trans (hmv2.trans hmv1)))
    obtain ⟨z1b, rz1b, hpcz1b, hregz1b, hmemz1b, hUz1b⟩ :=
      run_bi_zero (pe_slot_buf1 ctx.htb (slot := 1) (by omega)) (by omega) (by omega) hpcv5 hx1_v5
        (by simpa using (hrv5 .x10 (by decide)).trans ((hrv4 .x10 (by decide)).trans hx10_v3))
        ((hrv5 .x11 (by decide)).trans hx11_v4)
    have h1_z1b : getU z1b tb (2 * L) = 1 := by
      have hsp := pe_getU_split z1b tb L L
      have hlo : getU z1b tb L = 1 := by
        rw [show getU z1b tb L = getU one tb L from getU_congr fun l hl => by
              rw [hmemz1b _ (by omega) (Or.inl (by omega)), pe_rdW_of_mem_eq (s1 := v5) (s2 := one) (by simp [hmv5_one])], hUone]
        have hS1 : getS o6 (tb + 30 * (8 * L)) L = 1 := (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmo6_br2]).trans hinv_br2.2.2.2.2.2.2.2.2.2.2.2.1
        have hltU := getU_lt o6 (tb + 30 * (8 * L)) L
        unfold getS at hS1; dsimp only at hS1
        have hp : 1 < 2 ^ (64 * L - 1) := Nat.one_lt_pow (by omega) (by decide)
        split_ifs at hS1 <;> omega
      rw [one_mul] at hUz1b
      simpa [two_mul, hlo, hUz1b] using hsp
    have hcs_z1b : ∀ r, IsCalleeSaved r → r ≠ .x1 → z1b.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregz1b r hn.1).trans ((hrv5 r h1).trans ((hrv4 r hn.2.2).trans ((hrv3 r hn.2.1).trans ((hrv2 r hn.2.1).trans ((hrv1 r hn.2.1).trans (hcs_one r hr h1))))))
    have hmem_z1b_s : MemExcept s z1b (PrimalEnumTmpMod L sb tb) :=
      hmem_one_s.trans ((MemExcept.of_mem_eq hmv5_one _).trans (MemExcept.of_memOnlyIn hmemz1b fun _ h1 h2 => pe_tb_tmpMod0 ctx.htb_hdr (by omega) (by omega) (by simp only [InRange]; omega)))
    have hinv_z1b := peInv_preserve_tmp ctx hinv hcs_z1b hmem_z1b_s
    -- 1425..1431: tb[20] := tb[20] - tb[0] (2*L)
    obtain ⟨t1, rt1, hpct1, hmt1, hx10_t1, hrt1⟩ := step_alu_ex (regions := regions) (s := z1b) (idx := 1425) (rd := .x10) (val := 20#64) (by omega) hpcz1b dec_1425 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨t2, rt2, hpct2, hmt2, hx10_t2, hrt2⟩ := step_alu_ex (regions := regions) (s := t1) (idx := 1426) (rd := .x10) (val := BitVec.ofNat 64 20 * BitVec.ofNat 64 (8 * L)) (by omega) hpct1 dec_1426 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_t1, (hrt1 .x18 (by decide)).trans hinv_z1b.2.2.1]) (by decide)
    obtain ⟨t3, rt3, hpct3, hmt3, hx10_t3, hrt3⟩ := step_alu_ex (regions := regions) (s := t2) (idx := 1427) (rd := .x10) (val := BitVec.ofNat 64 (tb + 20 * (8 * L))) (by omega) hpct2 dec_1427 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrt2 .x22 (by decide)).trans ((hrt1 .x22 (by decide)).trans hinv_z1b.2.2.2.2.2.1), hx10_t2, ← BitVec.ofNat_mul, bv64_add]) (by decide)
    obtain ⟨t4, rt4, hpct4, hmt4, hx11_t4, hrt4⟩ := step_alu_ex (regions := regions) (s := t3) (idx := 1428) (rd := .x11) (val := BitVec.ofNat 64 (tb + 20 * (8 * L))) (by omega) hpct3 dec_1428 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_t3, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨t5, rt5, hpct5, hmt5, hx12_t5, hrt5⟩ := step_alu_ex (regions := regions) (s := t4) (idx := 1429) (rd := .x12) (val := BitVec.ofNat 64 tb) (by omega) hpct4 dec_1429 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrt4 .x22 (by decide)).trans ((hrt3 .x22 (by decide)).trans ((hrt2 .x22 (by decide)).trans ((hrt1 .x22 (by decide)).trans hinv_z1b.2.2.2.2.2.1))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨t6, rt6, hpct6, hmt6, hx13_t6, hrt6⟩ := step_alu_ex (regions := regions) (s := t5) (idx := 1430) (rd := .x13) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpct5 dec_1430 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrt5 .x9 (by decide)).trans ((hrt4 .x9 (by decide)).trans ((hrt3 .x9 (by decide)).trans ((hrt2 .x9 (by decide)).trans ((hrt1 .x9 (by decide)).trans hinv_z1b.2.1)))), (by apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega : BitVec.ofNat 64 L <<< (1 : BitVec 6).toNat = BitVec.ofNat 64 (2 * L))]) (by decide)
    obtain ⟨t7, rt7, hpct7, hmt7, hx1_t7, hrt7⟩ := step_jal_ex (regions := regions) (s := t6) (idx := 1431) (target := lbl_bi_sub) (by omega) hpct6 dec_1431 (pc_jal_bwd (off := 2092032) (by decide) (by decide) (by omega) (by simp [lbl_bi_sub])) (by decide)
    have hmt7_z1b : t7.mem = z1b.mem := hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1)))))
    obtain ⟨sb2, rsb2, hpcsb2, hregsb2, hmemsb2, hUsb2⟩ :=
      run_bi_sub (pe_slot_buf ctx.htb (slot := 20) (w := 2) (by omega))
        (pe_slot_buf ctx.htb (slot := 20) (w := 2) (by omega)).toRead
        (pe_slot0_buf2 ctx.htb).toRead
        (Or.inl rfl) (Or.inr (Or.inr (by omega))) (by omega) (by omega) hpct7 hx1_t7
        ((hrt7 .x10 (by decide)).trans ((hrt6 .x10 (by decide)).trans ((hrt5 .x10 (by decide)).trans ((hrt4 .x10 (by decide)).trans hx10_t3))))
        ((hrt7 .x11 (by decide)).trans ((hrt6 .x11 (by decide)).trans ((hrt5 .x11 (by decide)).trans hx11_t4)))
        ((hrt7 .x12 (by decide)).trans ((hrt6 .x12 (by decide)).trans hx12_t5))
        ((hrt7 .x13 (by decide)).trans hx13_t6)
    have hrad2m1_sb2 : getU sb2 (tb + 20 * (8 * L)) (2 * L) = (erhsVal - 1).toNat := by
      have h1_t7 : getU t7 tb (2 * L) = 1 := (getU_congr fun _ _ => by simp [rdW, MachineState.getMem, hmt7_z1b]).trans h1_z1b
      have h20_t7 : getU t7 (tb + 20 * (8 * L)) (2 * L) = erhsVal.toNat := by
        have hS20 : getS t7 (tb + 20 * (8 * L)) (2 * L) = erhsVal := by
          rw [show getS t7 _ (2 * L) = getS pm2 _ (2 * L) from getS_congr fun l hl => by
                rw [pe_rdW_of_mem_eq (s1 := t7) (s2 := z1b) (by simp [hmt7_z1b]),
                    hmemz1b _ (by omega) (Or.inr (by omega)), pe_rdW_of_mem_eq (s1 := v5) (s2 := one) (by simp [hmv5_one]),
                    hmemone _ (by omega) (Or.inr (by omega)), pe_rdW_of_mem_eq (s1 := o6) (s2 := pm2) (by simp [hmo6_br2, hmbr2, hmcp2, hmq8_pm2])],
              hrad2_val]
        have hlt20 := getU_lt t7 (tb + 20 * (8 * L)) (2 * L)
        unfold getS at hS20; dsimp only at hS20
        split_ifs at hS20 <;> omega
      rw [h20_t7, h1_t7] at hUsb2
      have hltU := getU_lt sb2 (tb + 20 * (8 * L)) (2 * L)
      have hposU : 1 ≤ erhsVal.toNat := by omega
      have hlt2 : erhsVal.toNat < 2 ^ (64 * (2 * L)) := by
        have h1 : erhsVal < 2 ^ (64 * (2 * L) - 1) := (abs_lt.mp herhs_fit).2
        have h2 : (2 : Int) ^ (64 * (2 * L) - 1) ≤ 2 ^ (64 * (2 * L)) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h3 : (erhsVal.toNat : Int) < (2 ^ (64 * (2 * L)) : Nat) := by
          rw [Int.toNat_of_nonneg (by omega)]; push_cast; linarith only [h1, h2]
        exact_mod_cast h3
      have hltU_I : (getU sb2 (tb + 20 * (8 * L)) (2 * L) : Int) < (2 ^ (64 * (2 * L)) : Int) := by exact_mod_cast hltU
      have hlt2_I : (erhsVal.toNat : Int) < (2 ^ (64 * (2 * L)) : Int) := by exact_mod_cast hlt2
      have hU_nn : (0 : Int) ≤ getU sb2 (tb + 20 * (8 * L)) (2 * L) := Int.natCast_nonneg _
      have hposU_I : (1 : Int) ≤ erhsVal.toNat := by exact_mod_cast hposU
      have hpos_M : (0 : Int) < 2 ^ (64 * (2 * L)) := by positivity
      rcases Int.dvd_of_emod_eq_zero hUsb2 with ⟨q, hq⟩
      simp only [Nat.cast_one] at hq
      have hq0 : q = 0 := by
        rcases lt_trichotomy q 0 with hlt | h0 | hgt
        · exfalso; have : q ≤ -1 := by omega
          nlinarith only [hq, hlt2_I, hU_nn, hpos_M, this]
        · exact h0
        · exfalso; have : 1 ≤ q := by omega
          nlinarith only [hq, hltU_I, hposU_I, hpos_M, this]
      rw [hq0, mul_zero] at hq
      omega
    have hcs_sb2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → sb2.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregsb2 r hn.1).trans ((hrt7 r h1).trans ((hrt6 r hn.2.2.2.2).trans ((hrt5 r hn.2.2.2.1).trans ((hrt4 r hn.2.2.1).trans ((hrt3 r hn.2.1).trans ((hrt2 r hn.2.1).trans ((hrt1 r hn.2.1).trans (hcs_z1b r hr h1))))))))
    have hmem_sb2_s : MemExcept s sb2 (PrimalEnumTmpMod L sb tb) :=
      hmem_z1b_s.trans ((MemExcept.of_mem_eq hmt7_z1b _).trans (MemExcept.of_memOnlyIn hmemsb2 fun _ h1 h2 => pe_tb_tmpMod0 ctx.htb_hdr (by omega) (by omega) (by simp only [InRange]; omega)))
    have hinv_sb2 := peInv_preserve_tmp ctx hinv hcs_sb2 hmem_sb2_s
    -- 1432..1439: tb[18] := bi_isqrt(tb[20], L)
    obtain ⟨is1, ris1, hpcis1, hmis1, hx10_is1, hris1⟩ := step_alu_ex (regions := regions) (s := sb2) (idx := 1432) (rd := .x10) (val := 18#64) (by omega) hpcsb2 dec_1432 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨is2, ris2, hpcis2, hmis2, hx10_is2, hris2⟩ := step_alu_ex (regions := regions) (s := is1) (idx := 1433) (rd := .x10) (val := BitVec.ofNat 64 18 * BitVec.ofNat 64 (8 * L)) (by omega) hpcis1 dec_1433 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_is1, (hris1 .x18 (by decide)).trans hinv_sb2.2.2.1]) (by decide)
    obtain ⟨is3, ris3, hpcis3, hmis3, hx10_is3, hris3⟩ := step_alu_ex (regions := regions) (s := is2) (idx := 1434) (rd := .x10) (val := BitVec.ofNat 64 (tb + 18 * (8 * L))) (by omega) hpcis2 dec_1434 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hris2 .x22 (by decide)).trans ((hris1 .x22 (by decide)).trans hinv_sb2.2.2.2.2.2.1), hx10_is2, ← BitVec.ofNat_mul, bv64_add]) (by decide)
    obtain ⟨is4, ris4, hpcis4, hmis4, hx11_is4, hris4⟩ := step_alu_ex (regions := regions) (s := is3) (idx := 1435) (rd := .x11) (val := 20#64) (by omega) hpcis3 dec_1435 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨is5, ris5, hpcis5, hmis5, hx11_is5, hris5⟩ := step_alu_ex (regions := regions) (s := is4) (idx := 1436) (rd := .x11) (val := BitVec.ofNat 64 20 * BitVec.ofNat 64 (8 * L)) (by omega) hpcis4 dec_1436 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_is4, (hris4 .x18 (by decide)).trans ((hris3 .x18 (by decide)).trans ((hris2 .x18 (by decide)).trans ((hris1 .x18 (by decide)).trans hinv_sb2.2.2.1)))]) (by decide)
    obtain ⟨is6, ris6, hpcis6, hmis6, hx11_is6, hris6⟩ := step_alu_ex (regions := regions) (s := is5) (idx := 1437) (rd := .x11) (val := BitVec.ofNat 64 (tb + 20 * (8 * L))) (by omega) hpcis5 dec_1437 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hris5 .x22 (by decide)).trans ((hris4 .x22 (by decide)).trans ((hris3 .x22 (by decide)).trans ((hris2 .x22 (by decide)).trans ((hris1 .x22 (by decide)).trans hinv_sb2.2.2.2.2.2.1)))), hx11_is5, ← BitVec.ofNat_mul, bv64_add]) (by decide)
    obtain ⟨is7, ris7, hpcis7, hmis7, hx12_is7, hris7⟩ := step_alu_ex (regions := regions) (s := is6) (idx := 1438) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpcis6 dec_1438 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hris6 .x9 (by decide)).trans ((hris5 .x9 (by decide)).trans ((hris4 .x9 (by decide)).trans ((hris3 .x9 (by decide)).trans ((hris2 .x9 (by decide)).trans ((hris1 .x9 (by decide)).trans hinv_sb2.2.1))))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨is8, ris8, hpcis8, hmis8, hx1_is8, hris8⟩ := step_jal_ex (regions := regions) (s := is7) (idx := 1439) (target := lbl_bi_isqrt) (by omega) hpcis7 dec_1439 (pc_jal_bwd (off := 2094188) (by decide) (by decide) (by omega) (by simp [lbl_bi_isqrt])) (by decide)
    have hmis8_sb2 : is8.mem = sb2.mem := hmis8.trans (hmis7.trans (hmis6.trans (hmis5.trans (hmis4.trans (hmis3.trans (hmis2.trans hmis1))))))
    obtain ⟨sq, rsq, hpcsq, hregsq, hmemsq, hUsq⟩ :=
      run_bi_isqrt (pe_slot_buf1 ctx.htb (slot := 18) (by omega))
        (pe_slot_buf ctx.htb (slot := 20) (w := 2) (by omega)).toRead
        (pe_slot_buf1 ctx.htb (slot := 25) (by omega))
        (pe_slot_buf ctx.htb (slot := 26) (w := 2) (by omega))
        ctx.hhdr.toHdrOk (by omega) (by omega) (by omega)
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        hpcis8 hx1_is8
        ((hris8 .x10 (by decide)).trans ((hris7 .x10 (by decide)).trans ((hris6 .x10 (by decide)).trans ((hris5 .x10 (by decide)).trans ((hris4 .x10 (by decide)).trans hx10_is3)))))
        ((hris8 .x11 (by decide)).trans ((hris7 .x11 (by decide)).trans hx11_is6))
        ((hris8 .x9 (by decide)).trans ((hris7 .x9 (by decide)).trans ((hris6 .x9 (by decide)).trans ((hris5 .x9 (by decide)).trans ((hris4 .x9 (by decide)).trans ((hris3 .x9 (by decide)).trans ((hris2 .x9 (by decide)).trans ((hris1 .x9 (by decide)).trans hinv_sb2.2.1))))))))
        ((hris8 .x18 (by decide)).trans ((hris7 .x18 (by decide)).trans ((hris6 .x18 (by decide)).trans ((hris5 .x18 (by decide)).trans ((hris4 .x18 (by decide)).trans ((hris3 .x18 (by decide)).trans ((hris2 .x18 (by decide)).trans ((hris1 .x18 (by decide)).trans hinv_sb2.2.2.1))))))))
        ((hris8 .x21 (by decide)).trans ((hris7 .x21 (by decide)).trans ((hris6 .x21 (by decide)).trans ((hris5 .x21 (by decide)).trans ((hris4 .x21 (by decide)).trans ((hris3 .x21 (by decide)).trans ((hris2 .x21 (by decide)).trans ((hris1 .x21 (by decide)).trans hinv_sb2.2.2.2.2.1))))))))
        ((hris8 .x22 (by decide)).trans ((hris7 .x22 (by decide)).trans ((hris6 .x22 (by decide)).trans ((hris5 .x22 (by decide)).trans ((hris4 .x22 (by decide)).trans ((hris3 .x22 (by decide)).trans ((hris2 .x22 (by decide)).trans ((hris1 .x22 (by decide)).trans hinv_sb2.2.2.2.2.2.1))))))))
    have hrad_val : getS sq (tb + 18 * (8 * L)) L = (Nat.sqrt ((erhsVal - 1).toNat) : Int) := by
      have hu : getU sq (tb + 18 * (8 * L)) L = Nat.sqrt ((erhsVal - 1).toNat) :=
        hUsq.trans (congrArg Nat.sqrt ((getU_congr fun _ _ => by simp [rdW, MachineState.getMem, hmis8_sb2]).trans hrad2m1_sb2))
      have hsq_lt : Nat.sqrt ((erhsVal - 1).toNat) < 2 ^ (64 * L - 1) := by
        have hlt2 : (erhsVal - 1).toNat < 2 ^ (64 * (2 * L) - 2) := by
          have h1 : erhsVal - 1 < 2 ^ (64 * (2 * L) - 2) := by
            have h2 := (abs_lt.mp herhs_fit).2
            have h3 : (2 : Int) ^ (64 * (2 * L) - 1) = 2 * 2 ^ (64 * (2 * L) - 2) := by
              rw [show 64 * (2 * L) - 1 = (64 * (2 * L) - 2) + 1 by omega, pow_succ, mul_comm]
            have hle_fdj : erhsVal ≤ f * bD (gramMat B) j := by
              have hmod1 := Int.mul_ediv_add_emod (bD (gramMat B) (j + 1) * best + bD (gramMat B) a - 1) (bD (gramMat B) a)
              have hr1_lt := Int.emod_lt_of_pos (bD (gramMat B) (j + 1) * best + bD (gramMat B) a - 1) hda_pos
              have hfda : bD (gramMat B) (j + 1) * best - pjp1 * bD (gramMat B) a ≤ f * bD (gramMat B) a := by
                dsimp only [f]; nlinarith only [hmod1, hr1_lt]
              have hmul : (bD (gramMat B) (j + 1) * best - pjp1 * bD (gramMat B) a) * bD (gramMat B) j + bD (gramMat B) a - 1 < (f * bD (gramMat B) j + 1) * bD (gramMat B) a := by
                nlinarith only [hfda, hdj_pos, hda_pos]
              have hmod2 := Int.mul_ediv_add_emod ((bD (gramMat B) (j + 1) * best - pjp1 * bD (gramMat B) a) * bD (gramMat B) j + bD (gramMat B) a - 1) (bD (gramMat B) a)
              have hr2 := Int.emod_nonneg ((bD (gramMat B) (j + 1) * best - pjp1 * bD (gramMat B) a) * bD (gramMat B) j + bD (gramMat B) a - 1) hda_pos.ne'
              dsimp only [erhsVal]; nlinarith only [hmul, hda_pos, hmod2, hr2]
            have hf_lt : f < 2 ^ (64 * L - 1) := (abs_lt.mp hfit_f).2
            have hprod : f * bD (gramMat B) j < 2 ^ (64 * L - 1) * 2 ^ 1848 :=
              lt_of_lt_of_le (mul_lt_mul_of_pos_right hf_lt hdj_pos) (mul_le_mul_of_nonneg_left hdj_ub (by positivity))
            rw [← pow_add] at hprod
            have hpow : (2 : Int) ^ (64 * L - 1 + 1848) ≤ 2 ^ (64 * (2 * L) - 2) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            linarith only [hle_fdj, hprod, hpow]
          have : ((erhsVal - 1).toNat : Int) < 2 ^ (64 * (2 * L) - 2) := by
            rw [Int.toNat_of_nonneg (by omega)]; exact h1
          exact_mod_cast this
        exact Nat.sqrt_lt'.mpr (by rw [← Nat.pow_mul, show (64 * L - 1) * 2 = 64 * (2 * L) - 2 by omega]; exact hlt2)
      unfold getS; dsimp only; rw [hu, ite_eq_left hsq_lt]
    have hcs_sq : ∀ r, IsCalleeSaved r → r ≠ .x1 → sq.getReg r = s.getReg r := fun r hr h1 => by
      have hn : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregsq r hr).trans ((hris8 r h1).trans ((hris7 r hn.2.2).trans ((hris6 r hn.2.1).trans ((hris5 r hn.2.1).trans ((hris4 r hn.2.1).trans ((hris3 r hn.1).trans ((hris2 r hn.1).trans ((hris1 r hn.1).trans (hcs_sb2 r hr h1)))))))))
    have hmem_sq_s : MemExcept s sq (PrimalEnumTmpMod L sb tb) :=
      hmem_sb2_s.trans ((MemExcept.of_mem_eq hmis8_sb2 _).trans (hmemsq.mono fun _ ha => pe_isqrtMod_tmpMod (by omega) ctx.htb_hdr ha))
    have hpres_e_sq : ∀ bank idx, ((bank < 5 ∧ idx < k) ∨ (bank = 4 ∧ idx = k)) →
        peReadE sq eBase k L bank idx = peReadE s eBase k L bank idx := fun bank idx hidx => by
      have hge := eAddr_ge eBase k L bank idx; have hle := eAddr_le_end (eBase := eBase) (L := L) hidx
      exact getS_congr fun l hl => hmem_sq_s _ (by omega) (not_tmpMod_eBase ctx.he_tb ctx.he_hdr (by omega) (by omega))
    have hsj_sq : getS sq (tb + 19 * (8 * L)) L = peSjSum B x j (j + 1) c := by
      rw [show getS sq _ L = getS sj _ L from getS_congr fun l hl => by
        rw [hmemsq _ (by omega) (by simp only [IsqrtMod, InRange]; rcases ctx.htb_hdr with h|h <;> omega),
            pe_rdW_of_mem_eq (s1 := is8) (s2 := sb2) (by simp [hmis8_sb2]),
            hmemsb2 _ (by omega) (Or.inl (by omega)),
            pe_rdW_of_mem_eq (s1 := t7) (s2 := z1b) (by simp [hmt7_z1b]),
            hmemz1b _ (by omega) (Or.inr (by omega)),
            pe_rdW_of_mem_eq (s1 := v5) (s2 := one) (by simp [hmv5_one]),
            hmemone _ (by omega) (Or.inr (by omega)),
            pe_rdW_of_mem_eq (s1 := o6) (s2 := pm2) (by simp [hmo6_br2, hmbr2, hmcp2, hmq8_pm2]),
            pe_rdW_of_mem_eq (s1 := pm2) (s2 := er) (by simp [hmn_er]),
            hmemer _ (by omega) (by rintro ((h|h)|h|h|h|h|h|h|h|h|h|h) <;> first | (simp only [InRange] at h; omega) | (rcases ctx.htb_hdr with h1|h1 <;> simp only [InRange] at h <;> omega) | (rcases ctx.htb_hdr with h1|h1 <;> omega)),
            pe_rdW_of_mem_eq (s1 := r2) (s2 := dj) (by simp [hmr2_dj]),
            hmemdj _ (by omega) (Or.inl (by omega))], hsj_eq]
    have h408_sq : rdW sq (sb + 408) = BitVec.ofNat 64 j := by
      rw [hmemsq _ (by omega) (by simp only [IsqrtMod, InRange]; rcases ctx.htb_hdr with h|h <;> omega),
          pe_rdW_of_mem_eq (s1 := is8) (s2 := sb2) (by simp [hmis8_sb2]),
          hmemsb2.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
          pe_rdW_of_mem_eq (s1 := t7) (s2 := z1b) (by simp [hmt7_z1b]),
          hmemz1b.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
          pe_rdW_of_mem_eq (s1 := v5) (s2 := one) (by simp [hmv5_one]),
          hmemone.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
          pe_rdW_of_mem_eq (s1 := o6) (s2 := pm2) (by simp [hmo6_br2, hmbr2, hmcp2, hmq8_pm2]),
          pe_rdW_of_mem_eq (s1 := pm2) (s2 := er) (by simp [hmn_er]),
          hmemer _ (by omega) (by rintro ((h|h)|h|h|h|h|h|h|h|h|h|h) <;> first | (simp only [InRange] at h; omega) | (rcases ctx.htb_hdr with h1|h1 <;> simp only [InRange] at h <;> omega) | (rcases ctx.htb_hdr with h1|h1 <;> omega)),
          pe_rdW_of_mem_eq (s1 := r2) (s2 := dj) (by simp [hmr2_dj]),
          hmemdj _ (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
          h408_sj]
    have r_tail :=
      GuardedRunsLe.of_exact rbr
      |>.thenDo (GuardedRunsLe.of_exact (rz1 |>.thenDo rz2 |>.thenDo rz3 |>.thenDo rz4 |>.thenDo rz5))
      |>.thenDo rbz
      |>.thenDo (GuardedRunsLe.of_exact (rw1 |>.thenDo rw2 |>.thenDo rw3))
      |>.thenDo rsj
      |>.thenDo rdj
      |>.thenDo rpm2
      |>.thenDo (GuardedRunsLe.of_exact (rq1 |>.thenDo rq2 |>.thenDo rq3 |>.thenDo rq4 |>.thenDo rq5 |>.thenDo rq6 |>.thenDo rq7 |>.thenDo rq8))
      |>.thenDo rcp2
      |>.thenDo (GuardedRunsLe.of_exact rbr2)
      |>.thenDo (GuardedRunsLe.of_exact (ro1 |>.thenDo ro2 |>.thenDo ro3 |>.thenDo ro4 |>.thenDo ro5 |>.thenDo ro6))
      |>.thenDo rone
      |>.thenDo (GuardedRunsLe.of_exact (rv1 |>.thenDo rv2 |>.thenDo rv3 |>.thenDo rv4 |>.thenDo rv5))
      |>.thenDo rz1b
      |>.thenDo (GuardedRunsLe.of_exact (rt1 |>.thenDo rt2 |>.thenDo rt3 |>.thenDo rt4 |>.thenDo rt5 |>.thenDo rt6 |>.thenDo rt7))
      |>.thenDo rsb2
      |>.thenDo (GuardedRunsLe.of_exact (ris1 |>.thenDo ris2 |>.thenDo ris3 |>.thenDo ris4 |>.thenDo ris5 |>.thenDo ris6 |>.thenDo ris7 |>.thenDo ris8))
      |>.thenDo rsq
    refine ⟨sq, (r_to_cmp.thenDo r_tail).mono
        (by have h1 : L * (13 + 19 * L) ≤ L * (13 + 21 * L) := Nat.mul_le_mul_left _ (by omega)
            have h2 : 64 * L * (85 + 62 * L + L * (13 + 19 * L)) ≤ 64 * L * (100 + 66 * L + L * (13 + 21 * L)) := Nat.mul_le_mul_left _ (by omega)
            simp only [cPeFresh1, cPeFresh1Prefix]; omega)
        (by simp only [instructionCycles, cPeFresh1, cPeFresh1Prefix]; omega),
      hcs_sq, hmem_sq_s.mono fun _ h => pe_tmpMod_loopMod h,
      fun u hu => hpres_e_sq 0 u (Or.inl ⟨by decide, hu⟩),
      fun u hu => hpres_e_sq 1 u (Or.inl ⟨by decide, hu⟩),
      fun u hu => hpres_e_sq 3 u (Or.inl ⟨by decide, hu⟩),
      fun u hu => hpres_e_sq 4 u (by omega),
      (getS_congr fun l hl => hmem_sq_s _ (by omega) (not_tmpMod_best (by omega) (by omega))).trans hbest,
      h408_sq, fun hle => (by omega : False).elim,
      fun _ => ⟨hpcsq, hsj_sq, hrad_val⟩⟩


end HermiteSVP.Gen
