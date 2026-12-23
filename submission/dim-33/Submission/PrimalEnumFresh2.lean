import Submission.PrimalEnumCore

set_option autoImplicit false

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

set_option maxHeartbeats 800000 in
/-- Helper: `pe_fresh_part2` (`1440..1547`): computes `lo = cdiv(-sj - rad, d_{j+1})`,
`hi = fdiv(-sj + rad, d_{j+1})`, checks `lo ≤ hi`, writes `lo[j], hi[j], x[j]`, jumps to `1568`
(or branches to `1787` if `hi < lo`). -/
theorem pe_fresh_part2 {regions : MemoryRegions} {bBase mBase eBase k L sb tb a c j : Nat}
    {B : Fin k → Fin k → Int} {sj rad : Int}
    (ctx : PrimalEnumCtx regions bBase mBase eBase k L sb tb a c B)
    (hj_lo : a ≤ j) (hj_hi : j < c)
    (hrad_nn : 0 ≤ rad)
    (hfit_nsj : |sj| < (2 ^ (64 * L - 1) : Int))
    (hfit_lo_num : |-sj - rad| < (2 ^ (64 * L - 1) : Int))
    (hfit_hi_num : |-sj + rad| < (2 ^ (64 * L - 1) : Int))
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1440))
    (hinv : PrimalEnumInv ctx s)
    (h408 : rdW s (sb + 408) = BitVec.ofNat 64 j)
    (hsj : getS s (tb + 19 * (8 * L)) L = sj)
    (hrad : getS s (tb + 18 * (8 * L)) L = rad) :
    let d := bD (gramMat B) (j + 1)
    let lo : Int := (-sj - rad + d - 1) / d
    let hi : Int := (-sj + rad) / d
    ∃ sf : State,
      GuardedRunsLe regions s sf (cPeFresh2 L) (cPeFresh2 L) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (PrimalEnumLoopMod eBase k L sb tb) ∧
      (∀ u, u < k → u ≠ j → peReadE sf eBase k L 0 u = peReadE s eBase k L 0 u) ∧
      (∀ u, u < k → peReadE sf eBase k L 1 u = peReadE s eBase k L 1 u) ∧
      (∀ u, u < k → u ≠ j → peReadE sf eBase k L 3 u = peReadE s eBase k L 3 u) ∧
      (∀ u, u ≤ k → peReadE sf eBase k L 4 u = peReadE s eBase k L 4 u) ∧
      getS sf (tb + 16 * (8 * L)) L = getS s (tb + 16 * (8 * L)) L ∧
      rdW sf (sb + 408) = BitVec.ofNat 64 j ∧
      (hi < lo → sf.pc = BitVec.ofNat 64 (4096 + 4 * 1787)) ∧
      (lo ≤ hi →
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 1568) ∧
        peReadE sf eBase k L 2 j = lo ∧
        peReadE sf eBase k L 3 j = hi ∧
        peReadE sf eBase k L 0 j = lo) := by
  intro d lo hi
  have hjk : j < k := lt_of_lt_of_le hj_hi ctx.hck
  have hL30 := ctx.hL30; have hk33 := ctx.hk33; have hdet := ctx.hdet
  have hh_lt := ctx.hhdr.lt_pow64
  have htb_lt : tb + 47 * (8 * L) ≤ 2 ^ 64 := by have := ctx.htb.lt_pow64; nlinarith only [this]
  have hm_lt : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by have := ctx.hm.lt_pow64; nlinarith only [this]
  have he_lt : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by have := ctx.he.lt_pow64; nlinarith only [this]
  have hd_pos : 0 < d := bD_gram_pos B hdet (by omega)
  have h408r := ctx.hhdr.slot (off := 51) (by decide)
  have htri_j_le := triAddr_le_end (mBase := mBase) (L := L) hjk le_rfl
  have htri_j_ge := triAddr_ge mBase L j j
  have hM_jj_tb_hi : triAddr mBase L j j + 8 * L ≤ tb + 6 * (8 * L) ∨ tb + 6 * (8 * L) + 8 * (L + 1) ≤ triAddr mBase L j j :=
    ctx.hm_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
  have hM_jj_tb_sc : tb + 11 * (8 * L) + 16 * L ≤ triAddr mBase L j j ∨ triAddr mBase L j j + 8 * L ≤ tb + 11 * (8 * L) :=
    ctx.hm_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))
  have hM_jj_t4 : tb + 4 * (8 * L) + 16 * L ≤ triAddr mBase L j j ∨ triAddr mBase L j j + 8 * L ≤ tb + 4 * (8 * L) :=
    ctx.hm_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))
  have hM_jj_hdr : triAddr mBase L j j + 8 * L ≤ sb ∨ sb + 256 ≤ triAddr mBase L j j :=
    ctx.hm_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
  -- 1440..1447: tb[17] := -tb[19] (L)
  obtain ⟨n1, rn1, hpcn1, hmn1, hx10_n1, hrn1⟩ := step_alu_ex (regions := regions) (s := s) (idx := 1440) (rd := .x10) (val := 17#64) (by omega) hpc dec_1440 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨n2, rn2, hpcn2, hmn2, hx10_n2, hrn2⟩ := step_alu_ex (regions := regions) (s := n1) (idx := 1441) (rd := .x10) (val := BitVec.ofNat 64 17 * BitVec.ofNat 64 (8 * L)) (by omega) hpcn1 dec_1441 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_n1, (hrn1 .x18 (by decide)).trans hinv.2.2.1]) (by decide)
  obtain ⟨n3, rn3, hpcn3, hmn3, hx10_n3, hrn3⟩ := step_alu_ex (regions := regions) (s := n2) (idx := 1442) (rd := .x10) (val := BitVec.ofNat 64 (tb + 17 * (8 * L))) (by omega) hpcn2 dec_1442 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrn2 .x22 (by decide)).trans ((hrn1 .x22 (by decide)).trans hinv.2.2.2.2.2.1), hx10_n2, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨n4, rn4, hpcn4, hmn4, hx11_n4, hrn4⟩ := step_alu_ex (regions := regions) (s := n3) (idx := 1443) (rd := .x11) (val := 19#64) (by omega) hpcn3 dec_1443 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨n5, rn5, hpcn5, hmn5, hx11_n5, hrn5⟩ := step_alu_ex (regions := regions) (s := n4) (idx := 1444) (rd := .x11) (val := BitVec.ofNat 64 19 * BitVec.ofNat 64 (8 * L)) (by omega) hpcn4 dec_1444 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_n4, (hrn4 .x18 (by decide)).trans ((hrn3 .x18 (by decide)).trans ((hrn2 .x18 (by decide)).trans ((hrn1 .x18 (by decide)).trans hinv.2.2.1)))]) (by decide)
  obtain ⟨n6, rn6, hpcn6, hmn6, hx11_n6, hrn6⟩ := step_alu_ex (regions := regions) (s := n5) (idx := 1445) (rd := .x11) (val := BitVec.ofNat 64 (tb + 19 * (8 * L))) (by omega) hpcn5 dec_1445 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrn5 .x22 (by decide)).trans ((hrn4 .x22 (by decide)).trans ((hrn3 .x22 (by decide)).trans ((hrn2 .x22 (by decide)).trans ((hrn1 .x22 (by decide)).trans hinv.2.2.2.2.2.1)))), hx11_n5, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨n7, rn7, hpcn7, hmn7, hx12_n7, hrn7⟩ := step_alu_ex (regions := regions) (s := n6) (idx := 1446) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpcn6 dec_1446 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrn6 .x9 (by decide)).trans ((hrn5 .x9 (by decide)).trans ((hrn4 .x9 (by decide)).trans ((hrn3 .x9 (by decide)).trans ((hrn2 .x9 (by decide)).trans ((hrn1 .x9 (by decide)).trans hinv.2.1))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨n8, rn8, hpcn8, hmn8, hx1_n8, hrn8⟩ := step_jal_ex (regions := regions) (s := n7) (idx := 1447) (target := lbl_bi_neg) (by omega) hpcn7 dec_1447 (pc_jal_bwd (off := 2091840) (by decide) (by decide) (by omega) (by simp [lbl_bi_neg])) (by decide)
  have hmn8_s : n8.mem = s.mem := hmn8.trans (hmn7.trans (hmn6.trans (hmn5.trans (hmn4.trans (hmn3.trans (hmn2.trans hmn1))))))
  obtain ⟨ns, rns, hpcns, hregns, hmemns, hUns⟩ :=
    run_bi_neg (pe_slot_buf1 ctx.htb (slot := 17) (by omega))
      (pe_slot_buf1 ctx.htb (slot := 19) (by omega)).toRead (Or.inr (Or.inl (by omega))) (by omega) (by omega)
      hpcn8 hx1_n8
      ((hrn8 .x10 (by decide)).trans ((hrn7 .x10 (by decide)).trans ((hrn6 .x10 (by decide)).trans ((hrn5 .x10 (by decide)).trans ((hrn4 .x10 (by decide)).trans hx10_n3)))))
      ((hrn8 .x11 (by decide)).trans ((hrn7 .x11 (by decide)).trans hx11_n6))
      ((hrn8 .x12 (by decide)).trans hx12_n7)
  have hns_val : getS ns (tb + 17 * (8 * L)) L = -sj := by
    have h1 := pe_getS_eq_getU_mod ns (tb + 17 * (8 * L)) L
    have h2 := pe_getS_eq_getU_mod n8 (tb + 19 * (8 * L)) L
    have hsj_n8 : getS n8 (tb + 19 * (8 * L)) L = sj := (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmn8_s]).trans hsj
    have hlt := getU_lt n8 (tb + 19 * (8 * L)) L
    have hmod : (getS ns (tb + 17 * (8 * L)) L - (-sj)) % (2 ^ (64 * L) : Int) = 0 := by
      have h1 := pe_getS_eq_getU_mod ns (tb + 17 * (8 * L)) L
      have h2 := pe_getS_eq_getU_mod n8 (tb + 19 * (8 * L)) L
      have h3 : (getU ns (tb + 17 * (8 * L)) L : Int) % (2 ^ (64 * L) : Int) =
          (-(getU n8 (tb + 19 * (8 * L)) L : Int)) % (2 ^ (64 * L) : Int) := by
        rw [hUns, Int.natCast_emod, Int.ofNat_sub (le_of_lt hlt)]; push_cast
        have hsub : ((2 : Int) ^ (64 * L) - (getU n8 (tb + 19 * (8 * L)) L : Int)) =
            -(getU n8 (tb + 19 * (8 * L)) L : Int) + 1 * (2 : Int) ^ (64 * L) := by ring
        rw [Int.emod_emod, hsub, Int.add_mul_emod_self_right]
      rw [← hsj_n8, sub_neg_eq_add, Int.add_emod, h1, h2, h3, ← Int.add_emod, neg_add_cancel, Int.zero_emod]
    have hr := pe_getS_range ns (tb + 17 * (8 * L)) L (by omega)
    have hb := abs_lt.mp hfit_nsj
    have hp : (2 ^ (64 * L) : Int) = 2 * (2 ^ (64 * L - 1) : Int) := by
      have h1 : 64 * L = (64 * L - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ, mul_comm]
    rw [hp] at hmod
    exact pe_int_eq_of_emod_zero (by positivity) hmod hr.1 hr.2 (by omega) (by omega)
  have hcs_ns : ∀ r, IsCalleeSaved r → r ≠ .x1 → ns.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregns r hn.1).trans ((hrn8 r h1).trans ((hrn7 r hn.2.2.2).trans ((hrn6 r hn.2.2.1).trans ((hrn5 r hn.2.2.1).trans ((hrn4 r hn.2.2.1).trans ((hrn3 r hn.2.1).trans ((hrn2 r hn.2.1).trans ((hrn1 r hn.2.1).trans rfl))))))))
  have hmem_ns_s : MemExcept s ns (PrimalEnumTmpMod L sb tb) :=
    (MemExcept.of_mem_eq hmn8_s _).trans (MemExcept.of_memOnlyIn hmemns fun _ h1 h2 => pe_tb_tmpMod0 ctx.htb_hdr (by omega) (by omega) (by simp only [InRange]; omega))
  have hinv_ns := peInv_preserve_tmp ctx hinv hcs_ns hmem_ns_s
  have hrad_ns : getS ns (tb + 18 * (8 * L)) L = rad := by
    rw [show getS ns _ L = getS s _ L from getS_congr fun l hl => by
      rw [hmemns _ (by omega) (Or.inr (by omega)), pe_rdW_of_mem_eq (s1 := n8) (s2 := s) (by simp [hmn8_s])], hrad]
  have h408_ns : rdW ns (sb + 408) = BitVec.ofNat 64 j := by
    rw [hmemns.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
        pe_rdW_of_mem_eq (s1 := n8) (s2 := s) (by simp [hmn8_s]), h408]
  -- 1448..1457: tb[0] := tb[17] - tb[18] (L); sext_ta
  obtain ⟨a1, ra1, hpca1, hma1, hx10_a1, hra1⟩ := step_alu_ex (regions := regions) (s := ns) (idx := 1448) (rd := .x10) (val := BitVec.ofNat 64 tb) (by omega) hpcns dec_1448 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hinv_ns.2.2.2.2.2.1, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx11_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 1449) (rd := .x11) (val := 17#64) (by omega) hpca1 dec_1449 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx11_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 1450) (rd := .x11) (val := BitVec.ofNat 64 17 * BitVec.ofNat 64 (8 * L)) (by omega) hpca2 dec_1450 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_a2, (hra2 .x18 (by decide)).trans ((hra1 .x18 (by decide)).trans hinv_ns.2.2.1)]) (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx11_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 1451) (rd := .x11) (val := BitVec.ofNat 64 (tb + 17 * (8 * L))) (by omega) hpca3 dec_1451 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans hinv_ns.2.2.2.2.2.1)), hx11_a3, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨a5, ra5, hpca5, hma5, hx12_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 1452) (rd := .x12) (val := 18#64) (by omega) hpca4 dec_1452 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨a6, ra6, hpca6, hma6, hx12_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 1453) (rd := .x12) (val := BitVec.ofNat 64 18 * BitVec.ofNat 64 (8 * L)) (by omega) hpca5 dec_1453 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_a5, (hra5 .x18 (by decide)).trans ((hra4 .x18 (by decide)).trans ((hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18 (by decide)).trans hinv_ns.2.2.1))))]) (by decide)
  obtain ⟨a7, ra7, hpca7, hma7, hx12_a7, hra7⟩ := step_alu_ex (regions := regions) (s := a6) (idx := 1454) (rd := .x12) (val := BitVec.ofNat 64 (tb + 18 * (8 * L))) (by omega) hpca6 dec_1454 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra6 .x22 (by decide)).trans ((hra5 .x22 (by decide)).trans ((hra4 .x22 (by decide)).trans ((hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans hinv_ns.2.2.2.2.2.1))))), hx12_a6, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨a8, ra8, hpca8, hma8, hx13_a8, hra8⟩ := step_alu_ex (regions := regions) (s := a7) (idx := 1455) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpca7 dec_1455 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra7 .x9 (by decide)).trans ((hra6 .x9 (by decide)).trans ((hra5 .x9 (by decide)).trans ((hra4 .x9 (by decide)).trans ((hra3 .x9 (by decide)).trans ((hra2 .x9 (by decide)).trans ((hra1 .x9 (by decide)).trans hinv_ns.2.1)))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨a9, ra9, hpca9, hma9, hx1_a9, hra9⟩ := step_jal_ex (regions := regions) (s := a8) (idx := 1456) (target := lbl_bi_sub) (by omega) hpca8 dec_1456 (pc_jal_bwd (off := 2091932) (by decide) (by decide) (by omega) (by simp [lbl_bi_sub])) (by decide)
  have hma9_ns : a9.mem = ns.mem := hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))))
  obtain ⟨lsub, rlsub, hpclsub, hreglsub, hmemlsub, hUlsub⟩ :=
    run_bi_sub (by simpa using pe_slot_buf1 ctx.htb (slot := 0) (by decide))
      (pe_slot_buf1 ctx.htb (slot := 17) (by omega)).toRead
      (pe_slot_buf1 ctx.htb (slot := 18) (by omega)).toRead
      (Or.inr (Or.inl (by omega))) (Or.inr (Or.inl (by omega))) (by omega) (by omega) hpca9 hx1_a9
      ((hra9 .x10 (by decide)).trans ((hra8 .x10 (by decide)).trans ((hra7 .x10 (by decide)).trans ((hra6 .x10 (by decide)).trans ((hra5 .x10 (by decide)).trans ((hra4 .x10 (by decide)).trans ((hra3 .x10 (by decide)).trans ((hra2 .x10 (by decide)).trans hx10_a1))))))))
      ((hra9 .x11 (by decide)).trans ((hra8 .x11 (by decide)).trans ((hra7 .x11 (by decide)).trans ((hra6 .x11 (by decide)).trans ((hra5 .x11 (by decide)).trans hx11_a4)))))
      ((hra9 .x12 (by decide)).trans ((hra8 .x12 (by decide)).trans hx12_a7))
      ((hra9 .x13 (by decide)).trans hx13_a8)
  have hlnum_lsub : getS lsub tb L = -sj - rad := by
    have h17 : getS a9 (tb + 17 * (8 * L)) L = -sj := (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hma9_ns]).trans hns_val
    have h18 : getS a9 (tb + 18 * (8 * L)) L = rad := (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hma9_ns]).trans hrad_ns
    have hb := abs_lt.mp hfit_lo_num
    exact (pe_getS_sub_eq (by omega) hUlsub (by rw [h17, h18]; omega) (by rw [h17, h18]; omega)).trans (by rw [h17, h18])
  have hcs_lsub : ∀ r, IsCalleeSaved r → r ≠ .x1 → lsub.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hreglsub r hn.1).trans ((hra9 r h1).trans ((hra8 r hn.2.2.2.2).trans ((hra7 r hn.2.2.2.1).trans ((hra6 r hn.2.2.2.1).trans ((hra5 r hn.2.2.2.1).trans ((hra4 r hn.2.2.1).trans ((hra3 r hn.2.2.1).trans ((hra2 r hn.2.2.1).trans ((hra1 r hn.2.1).trans (hcs_ns r hr h1))))))))))
  obtain ⟨sx1j, rsx1j, hpcsx1j, hmsx1j, hx1_sx1j, hrsx1j⟩ := step_jal_ex (regions := regions) (s := lsub) (idx := 1457) (target := lbl_sext_ta) (by omega) hpclsub dec_1457 (pc_jal_fwd (off := 1368) (by decide) (by simp [lbl_sext_ta])) (by decide)
  obtain ⟨sx1, rsx1, hpcsx1, hregsx1, hmemsx1, hSsx1⟩ :=
    run_sext_ta (by simpa using pe_slot_buf ctx.htb (slot := 0) (w := 2) (by decide)) (by omega) (by omega) (by omega) hpcsx1j hx1_sx1j
      ((hrsx1j .x9 (by decide)).trans ((hcs_lsub .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1))
      ((hrsx1j .x18 (by decide)).trans ((hcs_lsub .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1))
      ((hrsx1j .x22 (by decide)).trans ((hcs_lsub .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1))
  have hlnum_sx1 : getS sx1 tb (2 * L) = -sj - rad :=
    hSsx1.trans ((getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmsx1j]).trans hlnum_lsub)
  have hcs_sx1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → sx1.getReg r = s.getReg r := fun r hr h1 =>
    (hregsx1 r hr).trans ((hrsx1j r h1).trans (hcs_lsub r hr h1))
  have hmem_sx1_s : MemExcept s sx1 (PrimalEnumTmpMod L sb tb) :=
    hmem_ns_s.trans ((MemExcept.of_mem_eq hma9_ns _).trans ((MemExcept.of_memOnlyIn hmemlsub fun _ h1 h2 => pe_tb_tmpMod0 ctx.htb_hdr (by omega) (by omega) (by simp only [InRange]; omega)).trans
      ((MemExcept.of_mem_eq hmsx1j _).trans (MemExcept.of_memOnlyIn hmemsx1 fun _ h1 h2 => pe_tb_tmpMod0 ctx.htb_hdr (by omega) (by omega) (by simp only [InRange]; omega)))))
  have hinv_sx1 := peInv_preserve_tmp ctx hinv hcs_sx1 hmem_sx1_s
  have h408_sx1 : rdW sx1 (sb + 408) = BitVec.ofNat 64 j := by
    rw [hmemsx1.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
        pe_rdW_of_mem_eq (s1 := sx1j) (s2 := lsub) (by simp [hmsx1j]),
        hmemlsub.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
        pe_rdW_of_mem_eq (s1 := a9) (s2 := ns) (by simp [hma9_ns]), h408_ns]
  -- 1458..1469: tb[4] := cdiv_pos(tb[0..1], M[j][j])
  obtain ⟨c1, rc1, hpcc1, hmc1, hx5_c1, hrc1⟩ := step_ld_ex (regions := regions) (s := sx1) (idx := 1458) (addr := sb + 408) (by omega) hpcsx1 dec_1458 (by rw [hinv_sx1.2.2.2.2.1, show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx28_c2, hrc2⟩ := step_alu_ex (regions := regions) (s := c1) (idx := 1459) (rd := .x28) (val := BitVec.ofNat 64 j + 1#64) (by omega) hpcc1 dec_1459 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_c1, h408_sx1]; rfl) (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx28_c3, hrc3⟩ := step_alu_ex (regions := regions) (s := c2) (idx := 1460) (rd := .x28) (val := BitVec.ofNat 64 j * (BitVec.ofNat 64 j + 1#64)) (by omega) hpcc2 dec_1460 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc2 .x5 (by decide)).trans (hx5_c1.trans h408_sx1), hx28_c2]) (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx28_c4, hrc4⟩ := step_alu_ex (regions := regions) (s := c3) (idx := 1461) (rd := .x28) (val := BitVec.ofNat 64 (j * (j + 1) / 2)) (by omega) hpcc3 dec_1461 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_c3]; rw [show BitVec.toNat (1 : BitVec 6) = 1 by decide]; congr 2; exact pe_bv64_tri_idx (m := j) (by omega)) (by decide)
  obtain ⟨c5, rc5, hpcc5, hmc5, hx28_c5, hrc5⟩ := step_alu_ex (regions := regions) (s := c4) (idx := 1462) (rd := .x28) (val := BitVec.ofNat 64 (j * (j + 1) / 2) + BitVec.ofNat 64 j) (by omega) hpcc4 dec_1462 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_c4, (hrc4 .x5 (by decide)).trans ((hrc3 .x5 (by decide)).trans ((hrc2 .x5 (by decide)).trans (hx5_c1.trans h408_sx1)))]) (by decide)
  obtain ⟨c6, rc6, hpcc6, hmc6, hx28_c6, hrc6⟩ := step_alu_ex (regions := regions) (s := c5) (idx := 1463) (rd := .x28) (val := (BitVec.ofNat 64 (j * (j + 1) / 2) + BitVec.ofNat 64 j) * BitVec.ofNat 64 (8 * L)) (by omega) hpcc5 dec_1463 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_c5, (hrc5 .x18 (by decide)).trans ((hrc4 .x18 (by decide)).trans ((hrc3 .x18 (by decide)).trans ((hrc2 .x18 (by decide)).trans ((hrc1 .x18 (by decide)).trans hinv_sx1.2.2.1))))]) (by decide)
  obtain ⟨c7, rc7, hpcc7, hmc7, hx12_c7, hrc7⟩ := step_alu_ex (regions := regions) (s := c6) (idx := 1464) (rd := .x12) (val := BitVec.ofNat 64 (triAddr mBase L j j)) (by omega) hpcc6 dec_1464 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc6 .x24 (by decide)).trans ((hrc5 .x24 (by decide)).trans ((hrc4 .x24 (by decide)).trans ((hrc3 .x24 (by decide)).trans ((hrc2 .x24 (by decide)).trans ((hrc1 .x24 (by decide)).trans hinv_sx1.2.2.2.2.2.2.2.1))))), hx28_c6, pe_bv64_tri_addr (by unfold triAddr triIdx at htri_j_le; omega)]) (by decide)
  obtain ⟨c8, rc8, hpcc8, hmc8, hx10_c8, hrc8⟩ := step_alu_ex (regions := regions) (s := c7) (idx := 1465) (rd := .x10) (val := 4#64) (by omega) hpcc7 dec_1465 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨c9, rc9, hpcc9, hmc9, hx10_c9, hrc9⟩ := step_alu_ex (regions := regions) (s := c8) (idx := 1466) (rd := .x10) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 (8 * L)) (by omega) hpcc8 dec_1466 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_c8, (hrc8 .x18 (by decide)).trans ((hrc7 .x18 (by decide)).trans ((hrc6 .x18 (by decide)).trans ((hrc5 .x18 (by decide)).trans ((hrc4 .x18 (by decide)).trans ((hrc3 .x18 (by decide)).trans ((hrc2 .x18 (by decide)).trans ((hrc1 .x18 (by decide)).trans hinv_sx1.2.2.1)))))))]) (by decide)
  obtain ⟨c10, rc10, hpcc10, hmc10, hx10_c10, hrc10⟩ := step_alu_ex (regions := regions) (s := c9) (idx := 1467) (rd := .x10) (val := BitVec.ofNat 64 (tb + 4 * (8 * L))) (by omega) hpcc9 dec_1467 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc9 .x22 (by decide)).trans ((hrc8 .x22 (by decide)).trans ((hrc7 .x22 (by decide)).trans ((hrc6 .x22 (by decide)).trans ((hrc5 .x22 (by decide)).trans ((hrc4 .x22 (by decide)).trans ((hrc3 .x22 (by decide)).trans ((hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans hinv_sx1.2.2.2.2.2.1)))))))), hx10_c9, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨c11, rc11, hpcc11, hmc11, hx11_c11, hrc11⟩ := step_alu_ex (regions := regions) (s := c10) (idx := 1468) (rd := .x11) (val := BitVec.ofNat 64 tb) (by omega) hpcc10 dec_1468 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc10 .x22 (by decide)).trans ((hrc9 .x22 (by decide)).trans ((hrc8 .x22 (by decide)).trans ((hrc7 .x22 (by decide)).trans ((hrc6 .x22 (by decide)).trans ((hrc5 .x22 (by decide)).trans ((hrc4 .x22 (by decide)).trans ((hrc3 .x22 (by decide)).trans ((hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans hinv_sx1.2.2.2.2.2.1))))))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨c12, rc12, hpcc12, hmc12, hx1_c12, hrc12⟩ := step_jal_ex (regions := regions) (s := c11) (idx := 1469) (target := lbl_bi_cdiv_pos) (by omega) hpcc11 dec_1469 (pc_jal_bwd (off := 2093176) (by decide) (by decide) (by omega) (by simp [lbl_bi_cdiv_pos])) (by decide)
  have hmc12_sx1 : c12.mem = sx1.mem := hmc12.trans (hmc11.trans (hmc10.trans (hmc9.trans (hmc8.trans (hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1))))))))))
  have hd_c12 : getS c12 (triAddr mBase L j j) L = d :=
    (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmc12_sx1]).trans ((hinv_sx1.2.2.2.2.2.2.2.2.2.2.2.2 j j hjk le_rfl).trans (minorB_diag (gramMat B) hjk))
  have hlnum_c12 : getS c12 tb (2 * L) = -sj - rad :=
    (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmc12_sx1]).trans hlnum_sx1
  obtain ⟨cd, rcd, hpccd, hregcd, hmemcd, hcd_lo, hcd_hi⟩ :=
    run_bi_cdiv_pos (pe_slot_buf ctx.htb (slot := 4) (w := 2) (by omega))
      (pe_slot0_buf2 ctx.htb).toRead
      (triAddr_buf ctx.hm hjk le_rfl)
      (pe_slot_buf ctx.htb (slot := 6) (w := 2) (by omega) |>.sub (off := 0) (n := L + 1) (by omega) |> fun h => by simpa using h)
      (pe_slot_buf ctx.htb (slot := 11) (w := 2) (by omega))
      ctx.hhdr.toHdrOk (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inr (by omega)) hM_jj_t4 (Or.inr (by omega)) hM_jj_tb_hi.symm
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) hM_jj_tb_sc
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      hM_jj_hdr
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (by rw [hd_c12]; exact hd_pos)
      (by rw [hlnum_c12]; have ⟨h1, _⟩ := abs_lt.mp hfit_lo_num; have h2 : (2 : Int) ^ (64 * L - 1) ≤ 2 ^ (64 * (2 * L) - 1) := pow_le_pow_right₀ (by norm_num) (by omega); linarith)
      (by rw [hlnum_c12]; have ⟨_, h1⟩ := abs_lt.mp hfit_lo_num; have h2 := pe_two_pow_add_one_lt (b := 64 * L - 1) (c := 64 * (2 * L) - 1) (by omega) (by omega); linarith)
      hpcc12 hx1_c12
      ((hrc12 .x10 (by decide)).trans ((hrc11 .x10 (by decide)).trans hx10_c10))
      ((hrc12 .x11 (by decide)).trans hx11_c11)
      ((hrc12 .x12 (by decide)).trans ((hrc11 .x12 (by decide)).trans ((hrc10 .x12 (by decide)).trans ((hrc9 .x12 (by decide)).trans ((hrc8 .x12 (by decide)).trans hx12_c7)))))
      ((hrc12 .x9 (by decide)).trans ((hrc11 .x9 (by decide)).trans ((hrc10 .x9 (by decide)).trans ((hrc9 .x9 (by decide)).trans ((hrc8 .x9 (by decide)).trans ((hrc7 .x9 (by decide)).trans ((hrc6 .x9 (by decide)).trans ((hrc5 .x9 (by decide)).trans ((hrc4 .x9 (by decide)).trans ((hrc3 .x9 (by decide)).trans ((hrc2 .x9 (by decide)).trans ((hrc1 .x9 (by decide)).trans hinv_sx1.2.1))))))))))))
      ((hrc12 .x18 (by decide)).trans ((hrc11 .x18 (by decide)).trans ((hrc10 .x18 (by decide)).trans ((hrc9 .x18 (by decide)).trans ((hrc8 .x18 (by decide)).trans ((hrc7 .x18 (by decide)).trans ((hrc6 .x18 (by decide)).trans ((hrc5 .x18 (by decide)).trans ((hrc4 .x18 (by decide)).trans ((hrc3 .x18 (by decide)).trans ((hrc2 .x18 (by decide)).trans ((hrc1 .x18 (by decide)).trans hinv_sx1.2.2.1))))))))))))
      ((hrc12 .x21 (by decide)).trans ((hrc11 .x21 (by decide)).trans ((hrc10 .x21 (by decide)).trans ((hrc9 .x21 (by decide)).trans ((hrc8 .x21 (by decide)).trans ((hrc7 .x21 (by decide)).trans ((hrc6 .x21 (by decide)).trans ((hrc5 .x21 (by decide)).trans ((hrc4 .x21 (by decide)).trans ((hrc3 .x21 (by decide)).trans ((hrc2 .x21 (by decide)).trans ((hrc1 .x21 (by decide)).trans hinv_sx1.2.2.2.2.1))))))))))))
      ((hrc12 .x22 (by decide)).trans ((hrc11 .x22 (by decide)).trans ((hrc10 .x22 (by decide)).trans ((hrc9 .x22 (by decide)).trans ((hrc8 .x22 (by decide)).trans ((hrc7 .x22 (by decide)).trans ((hrc6 .x22 (by decide)).trans ((hrc5 .x22 (by decide)).trans ((hrc4 .x22 (by decide)).trans ((hrc3 .x22 (by decide)).trans ((hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans hinv_sx1.2.2.2.2.2.1))))))))))))
  have hlo_cd_2L : getS cd (tb + 4 * (8 * L)) (2 * L) = lo := by
    rw [hlnum_c12, hd_c12] at hcd_lo hcd_hi; exact pe_cdiv_unique hd_pos hcd_lo hcd_hi
  have hlo_fit : |lo| < (2 ^ (64 * L - 1) : Int) :=
    pe_cdiv_abs_lt hd_pos (by positivity) hfit_lo_num
  have hlo_cd_L : getS cd (tb + 4 * (8 * L)) L = lo :=
    (pe_getS_trunc_eq (by omega) (by rw [hlo_cd_2L]; have := abs_lt.mp hlo_fit; omega) (by rw [hlo_cd_2L]; have := abs_lt.mp hlo_fit; omega)).trans hlo_cd_2L
  have hcs_cd : ∀ r, IsCalleeSaved r → r ≠ .x1 → cd.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregcd r hr).trans ((hrc12 r h1).trans ((hrc11 r hn.2.2.1).trans ((hrc10 r hn.2.1).trans ((hrc9 r hn.2.1).trans ((hrc8 r hn.2.1).trans ((hrc7 r hn.2.2.2.1).trans ((hrc6 r hn.2.2.2.2).trans ((hrc5 r hn.2.2.2.2).trans ((hrc4 r hn.2.2.2.2).trans ((hrc3 r hn.2.2.2.2).trans ((hrc2 r hn.2.2.2.2).trans ((hrc1 r hn.1).trans (hcs_sx1 r hr h1)))))))))))))
  have hmem_cd_s : MemExcept s cd (PrimalEnumTmpMod L sb tb) :=
    hmem_sx1_s.trans ((MemExcept.of_mem_eq hmc12_sx1 _).trans (hmemcd.mono fun _ ha => pe_cdivMod_tmpMod (by omega) ctx.htb_hdr ha))
  have hinv_cd := peInv_preserve_tmp ctx hinv hcs_cd hmem_cd_s
  -- 1470..1477: tb[45] := tb[4] (L)
  obtain ⟨l1, rl1, hpcl1, hml1, hx10_l1, hrl1⟩ := step_alu_ex (regions := regions) (s := cd) (idx := 1470) (rd := .x10) (val := 45#64) (by omega) hpccd dec_1470 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨l2, rl2, hpcl2, hml2, hx10_l2, hrl2⟩ := step_alu_ex (regions := regions) (s := l1) (idx := 1471) (rd := .x10) (val := BitVec.ofNat 64 45 * BitVec.ofNat 64 (8 * L)) (by omega) hpcl1 dec_1471 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_l1, (hrl1 .x18 (by decide)).trans hinv_cd.2.2.1]) (by decide)
  obtain ⟨l3, rl3, hpcl3, hml3, hx10_l3, hrl3⟩ := step_alu_ex (regions := regions) (s := l2) (idx := 1472) (rd := .x10) (val := BitVec.ofNat 64 (tb + 45 * (8 * L))) (by omega) hpcl2 dec_1472 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrl2 .x22 (by decide)).trans ((hrl1 .x22 (by decide)).trans hinv_cd.2.2.2.2.2.1), hx10_l2, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨l4, rl4, hpcl4, hml4, hx11_l4, hrl4⟩ := step_alu_ex (regions := regions) (s := l3) (idx := 1473) (rd := .x11) (val := 4#64) (by omega) hpcl3 dec_1473 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨l5, rl5, hpcl5, hml5, hx11_l5, hrl5⟩ := step_alu_ex (regions := regions) (s := l4) (idx := 1474) (rd := .x11) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 (8 * L)) (by omega) hpcl4 dec_1474 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_l4, (hrl4 .x18 (by decide)).trans ((hrl3 .x18 (by decide)).trans ((hrl2 .x18 (by decide)).trans ((hrl1 .x18 (by decide)).trans hinv_cd.2.2.1)))]) (by decide)
  obtain ⟨l6, rl6, hpcl6, hml6, hx11_l6, hrl6⟩ := step_alu_ex (regions := regions) (s := l5) (idx := 1475) (rd := .x11) (val := BitVec.ofNat 64 (tb + 4 * (8 * L))) (by omega) hpcl5 dec_1475 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrl5 .x22 (by decide)).trans ((hrl4 .x22 (by decide)).trans ((hrl3 .x22 (by decide)).trans ((hrl2 .x22 (by decide)).trans ((hrl1 .x22 (by decide)).trans hinv_cd.2.2.2.2.2.1)))), hx11_l5, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨l7, rl7, hpcl7, hml7, hx12_l7, hrl7⟩ := step_alu_ex (regions := regions) (s := l6) (idx := 1476) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpcl6 dec_1476 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrl6 .x9 (by decide)).trans ((hrl5 .x9 (by decide)).trans ((hrl4 .x9 (by decide)).trans ((hrl3 .x9 (by decide)).trans ((hrl2 .x9 (by decide)).trans ((hrl1 .x9 (by decide)).trans hinv_cd.2.1))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨l8, rl8, hpcl8, hml8, hx1_l8, hrl8⟩ := step_jal_ex (regions := regions) (s := l7) (idx := 1477) (target := lbl_bi_copy) (by omega) hpcl7 dec_1477 (pc_jal_bwd (off := 2091640) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hml8_cd : l8.mem = cd.mem := hml8.trans (hml7.trans (hml6.trans (hml5.trans (hml4.trans (hml3.trans (hml2.trans hml1))))))
  obtain ⟨locp, rlocp, hpclocp, hreglocp, hmemlocp, _, hSlocp⟩ :=
    run_bi_copy (pe_slot_buf1 ctx.htb (slot := 45) (by omega))
      (pe_slot_buf1 ctx.htb (slot := 4) (by omega)).toRead (Or.inr (Or.inr (by omega))) (by omega) (by omega)
      hpcl8 hx1_l8
      ((hrl8 .x10 (by decide)).trans ((hrl7 .x10 (by decide)).trans ((hrl6 .x10 (by decide)).trans ((hrl5 .x10 (by decide)).trans ((hrl4 .x10 (by decide)).trans hx10_l3)))))
      ((hrl8 .x11 (by decide)).trans ((hrl7 .x11 (by decide)).trans hx11_l6))
      ((hrl8 .x12 (by decide)).trans hx12_l7)
  have hlo_locp : getS locp (tb + 45 * (8 * L)) L = lo :=
    hSlocp.trans ((getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hml8_cd]).trans hlo_cd_L)
  have hcs_locp : ∀ r, IsCalleeSaved r → r ≠ .x1 → locp.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hreglocp r hn.1).trans ((hrl8 r h1).trans ((hrl7 r hn.2.2.2).trans ((hrl6 r hn.2.2.1).trans ((hrl5 r hn.2.2.1).trans ((hrl4 r hn.2.2.1).trans ((hrl3 r hn.2.1).trans ((hrl2 r hn.2.1).trans ((hrl1 r hn.2.1).trans (hcs_cd r hr h1)))))))))
  have hmem_locp_s : MemExcept s locp (PrimalEnumTmpMod L sb tb) :=
    hmem_cd_s.trans ((MemExcept.of_mem_eq hml8_cd _).trans (MemExcept.of_memOnlyIn hmemlocp fun _ h1 h2 => pe_tb_tmpMod44 ctx.htb_hdr (by omega) (by omega)))
  have hinv_locp := peInv_preserve_tmp ctx hinv hcs_locp hmem_locp_s
  have hns_locp : getS locp (tb + 17 * (8 * L)) L = -sj := by
    rw [show getS locp _ L = getS ns _ L from getS_congr fun l hl => by
      rw [hmemlocp _ (by omega) (Or.inl (by omega)), pe_rdW_of_mem_eq (s1 := l8) (s2 := cd) (by simp [hml8_cd]),
          hmemcd _ (by omega) (by rintro (h|h|h|h|h|h) <;> [simp only [InRange] at h; simp only [InRange] at h; exact ctx.htb_hdr.elim (fun h1 => by have ⟨_, _⟩ := pe_sdivHdr_bounds h; omega) (fun h1 => by have ⟨_, _⟩ := pe_sdivHdr_bounds h; omega); exact ctx.htb_hdr.elim (fun h1 => by omega) (fun h1 => by omega); exact ctx.htb_hdr.elim (fun h1 => by omega) (fun h1 => by omega); simp only [InRange] at h] <;> omega),
          pe_rdW_of_mem_eq (s1 := c12) (s2 := sx1) (by simp [hmc12_sx1]),
          hmemsx1 _ (by omega) (Or.inr (by omega)), pe_rdW_of_mem_eq (s1 := sx1j) (s2 := lsub) (by simp [hmsx1j]),
          hmemlsub _ (by omega) (Or.inr (by omega)), pe_rdW_of_mem_eq (s1 := a9) (s2 := ns) (by simp [hma9_ns])], hns_val]
  have hrad_locp : getS locp (tb + 18 * (8 * L)) L = rad := by
    rw [show getS locp _ L = getS ns _ L from getS_congr fun l hl => by
      rw [hmemlocp _ (by omega) (Or.inl (by omega)), pe_rdW_of_mem_eq (s1 := l8) (s2 := cd) (by simp [hml8_cd]),
          hmemcd _ (by omega) (by rintro (h|h|h|h|h|h) <;> [simp only [InRange] at h; simp only [InRange] at h; exact ctx.htb_hdr.elim (fun h1 => by have ⟨_, _⟩ := pe_sdivHdr_bounds h; omega) (fun h1 => by have ⟨_, _⟩ := pe_sdivHdr_bounds h; omega); exact ctx.htb_hdr.elim (fun h1 => by omega) (fun h1 => by omega); exact ctx.htb_hdr.elim (fun h1 => by omega) (fun h1 => by omega); simp only [InRange] at h] <;> omega),
          pe_rdW_of_mem_eq (s1 := c12) (s2 := sx1) (by simp [hmc12_sx1]),
          hmemsx1 _ (by omega) (Or.inr (by omega)), pe_rdW_of_mem_eq (s1 := sx1j) (s2 := lsub) (by simp [hmsx1j]),
          hmemlsub _ (by omega) (Or.inr (by omega)), pe_rdW_of_mem_eq (s1 := a9) (s2 := ns) (by simp [hma9_ns])], hrad_ns]
  have h408_locp : rdW locp (sb + 408) = BitVec.ofNat 64 j := by
    rw [hmemlocp.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
        pe_rdW_of_mem_eq (s1 := l8) (s2 := cd) (by simp [hml8_cd]),
        hmemcd _ (by omega) (by rintro (h|h|h|h|h|h) <;> [exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); (have ⟨_, _⟩ := pe_sdivHdr_bounds h; omega); omega; omega; exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega)]),
        pe_rdW_of_mem_eq (s1 := c12) (s2 := sx1) (by simp [hmc12_sx1]), h408_sx1]
  -- 1478..1487: tb[0] := tb[17] + tb[18] (L); sext_ta
  obtain ⟨b1, rb1, hpcb1, hmb1, hx10_b1, hrb1⟩ := step_alu_ex (regions := regions) (s := locp) (idx := 1478) (rd := .x10) (val := BitVec.ofNat 64 tb) (by omega) hpclocp dec_1478 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hinv_locp.2.2.2.2.2.1, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨b2, rb2, hpcb2, hmb2, hx11_b2, hrb2⟩ := step_alu_ex (regions := regions) (s := b1) (idx := 1479) (rd := .x11) (val := 17#64) (by omega) hpcb1 dec_1479 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨b3, rb3, hpcb3, hmb3, hx11_b3, hrb3⟩ := step_alu_ex (regions := regions) (s := b2) (idx := 1480) (rd := .x11) (val := BitVec.ofNat 64 17 * BitVec.ofNat 64 (8 * L)) (by omega) hpcb2 dec_1480 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_b2, (hrb2 .x18 (by decide)).trans ((hrb1 .x18 (by decide)).trans hinv_locp.2.2.1)]) (by decide)
  obtain ⟨b4, rb4, hpcb4, hmb4, hx11_b4, hrb4⟩ := step_alu_ex (regions := regions) (s := b3) (idx := 1481) (rd := .x11) (val := BitVec.ofNat 64 (tb + 17 * (8 * L))) (by omega) hpcb3 dec_1481 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb3 .x22 (by decide)).trans ((hrb2 .x22 (by decide)).trans ((hrb1 .x22 (by decide)).trans hinv_locp.2.2.2.2.2.1)), hx11_b3, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨b5, rb5, hpcb5, hmb5, hx12_b5, hrb5⟩ := step_alu_ex (regions := regions) (s := b4) (idx := 1482) (rd := .x12) (val := 18#64) (by omega) hpcb4 dec_1482 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨b6, rb6, hpcb6, hmb6, hx12_b6, hrb6⟩ := step_alu_ex (regions := regions) (s := b5) (idx := 1483) (rd := .x12) (val := BitVec.ofNat 64 18 * BitVec.ofNat 64 (8 * L)) (by omega) hpcb5 dec_1483 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_b5, (hrb5 .x18 (by decide)).trans ((hrb4 .x18 (by decide)).trans ((hrb3 .x18 (by decide)).trans ((hrb2 .x18 (by decide)).trans ((hrb1 .x18 (by decide)).trans hinv_locp.2.2.1))))]) (by decide)
  obtain ⟨b7, rb7, hpcb7, hmb7, hx12_b7, hrb7⟩ := step_alu_ex (regions := regions) (s := b6) (idx := 1484) (rd := .x12) (val := BitVec.ofNat 64 (tb + 18 * (8 * L))) (by omega) hpcb6 dec_1484 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb6 .x22 (by decide)).trans ((hrb5 .x22 (by decide)).trans ((hrb4 .x22 (by decide)).trans ((hrb3 .x22 (by decide)).trans ((hrb2 .x22 (by decide)).trans ((hrb1 .x22 (by decide)).trans hinv_locp.2.2.2.2.2.1))))), hx12_b6, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨b8, rb8, hpcb8, hmb8, hx13_b8, hrb8⟩ := step_alu_ex (regions := regions) (s := b7) (idx := 1485) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcb7 dec_1485 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb7 .x9 (by decide)).trans ((hrb6 .x9 (by decide)).trans ((hrb5 .x9 (by decide)).trans ((hrb4 .x9 (by decide)).trans ((hrb3 .x9 (by decide)).trans ((hrb2 .x9 (by decide)).trans ((hrb1 .x9 (by decide)).trans hinv_locp.2.1)))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨b9, rb9, hpcb9, hmb9, hx1_b9, hrb9⟩ := step_jal_ex (regions := regions) (s := b8) (idx := 1486) (target := lbl_bi_add) (by omega) hpcb8 dec_1486 (pc_jal_bwd (off := 2091740) (by decide) (by decide) (by omega) (by simp [lbl_bi_add])) (by decide)
  have hmb9_locp : b9.mem = locp.mem := hmb9.trans (hmb8.trans (hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1)))))))
  obtain ⟨hadd, rhadd, hpchadd, hreghadd, hmemhadd, hUhadd⟩ :=
    run_bi_add (by simpa using pe_slot_buf1 ctx.htb (slot := 0) (by decide))
      (pe_slot_buf1 ctx.htb (slot := 17) (by omega)).toRead
      (pe_slot_buf1 ctx.htb (slot := 18) (by omega)).toRead
      (Or.inr (Or.inl (by omega))) (Or.inr (Or.inl (by omega))) (by omega) (by omega) hpcb9 hx1_b9
      ((hrb9 .x10 (by decide)).trans ((hrb8 .x10 (by decide)).trans ((hrb7 .x10 (by decide)).trans ((hrb6 .x10 (by decide)).trans ((hrb5 .x10 (by decide)).trans ((hrb4 .x10 (by decide)).trans ((hrb3 .x10 (by decide)).trans ((hrb2 .x10 (by decide)).trans hx10_b1))))))))
      ((hrb9 .x11 (by decide)).trans ((hrb8 .x11 (by decide)).trans ((hrb7 .x11 (by decide)).trans ((hrb6 .x11 (by decide)).trans ((hrb5 .x11 (by decide)).trans hx11_b4)))))
      ((hrb9 .x12 (by decide)).trans ((hrb8 .x12 (by decide)).trans hx12_b7))
      ((hrb9 .x13 (by decide)).trans hx13_b8)
  have hhnum_hadd : getS hadd tb L = -sj + rad := by
    have h17 : getS b9 (tb + 17 * (8 * L)) L = -sj := (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmb9_locp]).trans hns_locp
    have h18 : getS b9 (tb + 18 * (8 * L)) L = rad := (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmb9_locp]).trans hrad_locp
    have hb := abs_lt.mp hfit_hi_num
    exact (pe_getS_add_eq (by omega) hUhadd (by rw [h17, h18]; omega) (by rw [h17, h18]; omega)).trans (by rw [h17, h18])
  have hcs_hadd : ∀ r, IsCalleeSaved r → r ≠ .x1 → hadd.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hreghadd r hn.1).trans ((hrb9 r h1).trans ((hrb8 r hn.2.2.2.2).trans ((hrb7 r hn.2.2.2.1).trans ((hrb6 r hn.2.2.2.1).trans ((hrb5 r hn.2.2.2.1).trans ((hrb4 r hn.2.2.1).trans ((hrb3 r hn.2.2.1).trans ((hrb2 r hn.2.2.1).trans ((hrb1 r hn.2.1).trans (hcs_locp r hr h1))))))))))
  obtain ⟨sx2j, rsx2j, hpcsx2j, hmsx2j, hx1_sx2j, hrsx2j⟩ := step_jal_ex (regions := regions) (s := hadd) (idx := 1487) (target := lbl_sext_ta) (by omega) hpchadd dec_1487 (pc_jal_fwd (off := 1248) (by decide) (by simp [lbl_sext_ta])) (by decide)
  obtain ⟨sx2, rsx2, hpcsx2, hregsx2, hmemsx2, hSsx2⟩ :=
    run_sext_ta (by simpa using pe_slot_buf ctx.htb (slot := 0) (w := 2) (by decide)) (by omega) (by omega) (by omega) hpcsx2j hx1_sx2j
      ((hrsx2j .x9 (by decide)).trans ((hcs_hadd .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1))
      ((hrsx2j .x18 (by decide)).trans ((hcs_hadd .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1))
      ((hrsx2j .x22 (by decide)).trans ((hcs_hadd .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1))
  have hhnum_sx2 : getS sx2 tb (2 * L) = -sj + rad :=
    hSsx2.trans ((getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmsx2j]).trans hhnum_hadd)
  have hcs_sx2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → sx2.getReg r = s.getReg r := fun r hr h1 =>
    (hregsx2 r hr).trans ((hrsx2j r h1).trans (hcs_hadd r hr h1))
  have hmem_sx2_s : MemExcept s sx2 (PrimalEnumTmpMod L sb tb) :=
    hmem_locp_s.trans ((MemExcept.of_mem_eq hmb9_locp _).trans ((MemExcept.of_memOnlyIn hmemhadd fun _ h1 h2 => pe_tb_tmpMod0 ctx.htb_hdr (by omega) (by omega) (by simp only [InRange]; omega)).trans
      ((MemExcept.of_mem_eq hmsx2j _).trans (MemExcept.of_memOnlyIn hmemsx2 fun _ h1 h2 => pe_tb_tmpMod0 ctx.htb_hdr (by omega) (by omega) (by simp only [InRange]; omega)))))
  have hinv_sx2 := peInv_preserve_tmp ctx hinv hcs_sx2 hmem_sx2_s
  have h408_sx2 : rdW sx2 (sb + 408) = BitVec.ofNat 64 j := by
    rw [hmemsx2.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
        pe_rdW_of_mem_eq (s1 := sx2j) (s2 := hadd) (by simp [hmsx2j]),
        hmemhadd.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
        pe_rdW_of_mem_eq (s1 := b9) (s2 := locp) (by simp [hmb9_locp]), h408_locp]
  -- 1488..1499: tb[4] := fdiv_pos(tb[0..1], M[j][j])
  obtain ⟨f1, rf1, hpcf1, hmf1, hx5_f1, hrf1⟩ := step_ld_ex (regions := regions) (s := sx2) (idx := 1488) (addr := sb + 408) (by omega) hpcsx2 dec_1488 (by rw [hinv_sx2.2.2.2.2.1, show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
  obtain ⟨f2, rf2, hpcf2, hmf2, hx28_f2, hrf2⟩ := step_alu_ex (regions := regions) (s := f1) (idx := 1489) (rd := .x28) (val := BitVec.ofNat 64 j + 1#64) (by omega) hpcf1 dec_1489 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_f1, h408_sx2]; rfl) (by decide)
  obtain ⟨f3, rf3, hpcf3, hmf3, hx28_f3, hrf3⟩ := step_alu_ex (regions := regions) (s := f2) (idx := 1490) (rd := .x28) (val := BitVec.ofNat 64 j * (BitVec.ofNat 64 j + 1#64)) (by omega) hpcf2 dec_1490 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrf2 .x5 (by decide)).trans (hx5_f1.trans h408_sx2), hx28_f2]) (by decide)
  obtain ⟨f4, rf4, hpcf4, hmf4, hx28_f4, hrf4⟩ := step_alu_ex (regions := regions) (s := f3) (idx := 1491) (rd := .x28) (val := BitVec.ofNat 64 (j * (j + 1) / 2)) (by omega) hpcf3 dec_1491 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_f3]; rw [show BitVec.toNat (1 : BitVec 6) = 1 by decide]; congr 2; exact pe_bv64_tri_idx (m := j) (by omega)) (by decide)
  obtain ⟨f5, rf5, hpcf5, hmf5, hx28_f5, hrf5⟩ := step_alu_ex (regions := regions) (s := f4) (idx := 1492) (rd := .x28) (val := BitVec.ofNat 64 (j * (j + 1) / 2) + BitVec.ofNat 64 j) (by omega) hpcf4 dec_1492 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_f4, (hrf4 .x5 (by decide)).trans ((hrf3 .x5 (by decide)).trans ((hrf2 .x5 (by decide)).trans (hx5_f1.trans h408_sx2)))]) (by decide)
  obtain ⟨f6, rf6, hpcf6, hmf6, hx28_f6, hrf6⟩ := step_alu_ex (regions := regions) (s := f5) (idx := 1493) (rd := .x28) (val := (BitVec.ofNat 64 (j * (j + 1) / 2) + BitVec.ofNat 64 j) * BitVec.ofNat 64 (8 * L)) (by omega) hpcf5 dec_1493 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_f5, (hrf5 .x18 (by decide)).trans ((hrf4 .x18 (by decide)).trans ((hrf3 .x18 (by decide)).trans ((hrf2 .x18 (by decide)).trans ((hrf1 .x18 (by decide)).trans hinv_sx2.2.2.1))))]) (by decide)
  obtain ⟨f7, rf7, hpcf7, hmf7, hx12_f7, hrf7⟩ := step_alu_ex (regions := regions) (s := f6) (idx := 1494) (rd := .x12) (val := BitVec.ofNat 64 (triAddr mBase L j j)) (by omega) hpcf6 dec_1494 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrf6 .x24 (by decide)).trans ((hrf5 .x24 (by decide)).trans ((hrf4 .x24 (by decide)).trans ((hrf3 .x24 (by decide)).trans ((hrf2 .x24 (by decide)).trans ((hrf1 .x24 (by decide)).trans hinv_sx2.2.2.2.2.2.2.2.1))))), hx28_f6, pe_bv64_tri_addr (by unfold triAddr triIdx at htri_j_le; omega)]) (by decide)
  obtain ⟨f8, rf8, hpcf8, hmf8, hx10_f8, hrf8⟩ := step_alu_ex (regions := regions) (s := f7) (idx := 1495) (rd := .x10) (val := 4#64) (by omega) hpcf7 dec_1495 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨f9, rf9, hpcf9, hmf9, hx10_f9, hrf9⟩ := step_alu_ex (regions := regions) (s := f8) (idx := 1496) (rd := .x10) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 (8 * L)) (by omega) hpcf8 dec_1496 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_f8, (hrf8 .x18 (by decide)).trans ((hrf7 .x18 (by decide)).trans ((hrf6 .x18 (by decide)).trans ((hrf5 .x18 (by decide)).trans ((hrf4 .x18 (by decide)).trans ((hrf3 .x18 (by decide)).trans ((hrf2 .x18 (by decide)).trans ((hrf1 .x18 (by decide)).trans hinv_sx2.2.2.1)))))))]) (by decide)
  obtain ⟨f10, rf10, hpcf10, hmf10, hx10_f10, hrf10⟩ := step_alu_ex (regions := regions) (s := f9) (idx := 1497) (rd := .x10) (val := BitVec.ofNat 64 (tb + 4 * (8 * L))) (by omega) hpcf9 dec_1497 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrf9 .x22 (by decide)).trans ((hrf8 .x22 (by decide)).trans ((hrf7 .x22 (by decide)).trans ((hrf6 .x22 (by decide)).trans ((hrf5 .x22 (by decide)).trans ((hrf4 .x22 (by decide)).trans ((hrf3 .x22 (by decide)).trans ((hrf2 .x22 (by decide)).trans ((hrf1 .x22 (by decide)).trans hinv_sx2.2.2.2.2.2.1)))))))), hx10_f9, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨f11, rf11, hpcf11, hmf11, hx11_f11, hrf11⟩ := step_alu_ex (regions := regions) (s := f10) (idx := 1498) (rd := .x11) (val := BitVec.ofNat 64 tb) (by omega) hpcf10 dec_1498 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrf10 .x22 (by decide)).trans ((hrf9 .x22 (by decide)).trans ((hrf8 .x22 (by decide)).trans ((hrf7 .x22 (by decide)).trans ((hrf6 .x22 (by decide)).trans ((hrf5 .x22 (by decide)).trans ((hrf4 .x22 (by decide)).trans ((hrf3 .x22 (by decide)).trans ((hrf2 .x22 (by decide)).trans ((hrf1 .x22 (by decide)).trans hinv_sx2.2.2.2.2.2.1))))))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨f12, rf12, hpcf12, hmf12, hx1_f12, hrf12⟩ := step_jal_ex (regions := regions) (s := f11) (idx := 1499) (target := lbl_bi_fdiv_pos) (by omega) hpcf11 dec_1499 (pc_jal_bwd (off := 2093200) (by decide) (by decide) (by omega) (by simp [lbl_bi_fdiv_pos])) (by decide)
  have hmf12_sx2 : f12.mem = sx2.mem := hmf12.trans (hmf11.trans (hmf10.trans (hmf9.trans (hmf8.trans (hmf7.trans (hmf6.trans (hmf5.trans (hmf4.trans (hmf3.trans (hmf2.trans hmf1))))))))))
  have hd_f12 : getS f12 (triAddr mBase L j j) L = d :=
    (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmf12_sx2]).trans ((hinv_sx2.2.2.2.2.2.2.2.2.2.2.2.2 j j hjk le_rfl).trans (minorB_diag (gramMat B) hjk))
  have hhnum_f12 : getS f12 tb (2 * L) = -sj + rad :=
    (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmf12_sx2]).trans hhnum_sx2
  obtain ⟨fd, rfd, hpcfd, hregfd, hmemfd, hfd_lo, hfd_hi⟩ :=
    run_bi_fdiv_pos (pe_slot_buf ctx.htb (slot := 4) (w := 2) (by omega))
      (pe_slot0_buf2 ctx.htb).toRead
      (triAddr_buf ctx.hm hjk le_rfl)
      (pe_slot_buf ctx.htb (slot := 6) (w := 2) (by omega) |>.sub (off := 0) (n := L + 1) (by omega) |> fun h => by simpa using h)
      (pe_slot_buf ctx.htb (slot := 11) (w := 2) (by omega))
      ctx.hhdr.toHdrOk (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inr (by omega)) hM_jj_t4 (Or.inr (by omega)) hM_jj_tb_hi.symm
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) hM_jj_tb_sc
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      hM_jj_hdr
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (by rw [hd_f12]; exact hd_pos)
      (by rw [hhnum_f12]; have ⟨h1, _⟩ := abs_lt.mp hfit_hi_num; have h2 := pe_two_pow_add_one_lt (b := 64 * L - 1) (c := 64 * (2 * L) - 1) (by omega) (by omega); linarith)
      hpcf12 hx1_f12
      ((hrf12 .x10 (by decide)).trans ((hrf11 .x10 (by decide)).trans hx10_f10))
      ((hrf12 .x11 (by decide)).trans hx11_f11)
      ((hrf12 .x12 (by decide)).trans ((hrf11 .x12 (by decide)).trans ((hrf10 .x12 (by decide)).trans ((hrf9 .x12 (by decide)).trans ((hrf8 .x12 (by decide)).trans hx12_f7)))))
      ((hrf12 .x9 (by decide)).trans ((hrf11 .x9 (by decide)).trans ((hrf10 .x9 (by decide)).trans ((hrf9 .x9 (by decide)).trans ((hrf8 .x9 (by decide)).trans ((hrf7 .x9 (by decide)).trans ((hrf6 .x9 (by decide)).trans ((hrf5 .x9 (by decide)).trans ((hrf4 .x9 (by decide)).trans ((hrf3 .x9 (by decide)).trans ((hrf2 .x9 (by decide)).trans ((hrf1 .x9 (by decide)).trans hinv_sx2.2.1))))))))))))
      ((hrf12 .x18 (by decide)).trans ((hrf11 .x18 (by decide)).trans ((hrf10 .x18 (by decide)).trans ((hrf9 .x18 (by decide)).trans ((hrf8 .x18 (by decide)).trans ((hrf7 .x18 (by decide)).trans ((hrf6 .x18 (by decide)).trans ((hrf5 .x18 (by decide)).trans ((hrf4 .x18 (by decide)).trans ((hrf3 .x18 (by decide)).trans ((hrf2 .x18 (by decide)).trans ((hrf1 .x18 (by decide)).trans hinv_sx2.2.2.1))))))))))))
      ((hrf12 .x21 (by decide)).trans ((hrf11 .x21 (by decide)).trans ((hrf10 .x21 (by decide)).trans ((hrf9 .x21 (by decide)).trans ((hrf8 .x21 (by decide)).trans ((hrf7 .x21 (by decide)).trans ((hrf6 .x21 (by decide)).trans ((hrf5 .x21 (by decide)).trans ((hrf4 .x21 (by decide)).trans ((hrf3 .x21 (by decide)).trans ((hrf2 .x21 (by decide)).trans ((hrf1 .x21 (by decide)).trans hinv_sx2.2.2.2.2.1))))))))))))
      ((hrf12 .x22 (by decide)).trans ((hrf11 .x22 (by decide)).trans ((hrf10 .x22 (by decide)).trans ((hrf9 .x22 (by decide)).trans ((hrf8 .x22 (by decide)).trans ((hrf7 .x22 (by decide)).trans ((hrf6 .x22 (by decide)).trans ((hrf5 .x22 (by decide)).trans ((hrf4 .x22 (by decide)).trans ((hrf3 .x22 (by decide)).trans ((hrf2 .x22 (by decide)).trans ((hrf1 .x22 (by decide)).trans hinv_sx2.2.2.2.2.2.1))))))))))))
  have hhi_fd_2L : getS fd (tb + 4 * (8 * L)) (2 * L) = hi := by
    rw [hhnum_f12, hd_f12] at hfd_lo hfd_hi; exact pe_fdiv_unique hd_pos hfd_lo hfd_hi
  have hhi_fit : |hi| < (2 ^ (64 * L - 1) : Int) :=
    pe_fdiv_abs_lt hd_pos (by positivity) hfit_hi_num
  have hhi_fd_L : getS fd (tb + 4 * (8 * L)) L = hi :=
    (pe_getS_trunc_eq (by omega) (by rw [hhi_fd_2L]; have := abs_lt.mp hhi_fit; omega) (by rw [hhi_fd_2L]; have := abs_lt.mp hhi_fit; omega)).trans hhi_fd_2L
  have hcs_fd : ∀ r, IsCalleeSaved r → r ≠ .x1 → fd.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregfd r hr).trans ((hrf12 r h1).trans ((hrf11 r hn.2.2.1).trans ((hrf10 r hn.2.1).trans ((hrf9 r hn.2.1).trans ((hrf8 r hn.2.1).trans ((hrf7 r hn.2.2.2.1).trans ((hrf6 r hn.2.2.2.2).trans ((hrf5 r hn.2.2.2.2).trans ((hrf4 r hn.2.2.2.2).trans ((hrf3 r hn.2.2.2.2).trans ((hrf2 r hn.2.2.2.2).trans ((hrf1 r hn.1).trans (hcs_sx2 r hr h1)))))))))))))
  have hmem_fd_s : MemExcept s fd (PrimalEnumTmpMod L sb tb) :=
    hmem_sx2_s.trans ((MemExcept.of_mem_eq hmf12_sx2 _).trans (hmemfd.mono fun _ ha => pe_cdivMod_tmpMod (by omega) ctx.htb_hdr ha))
  have hinv_fd := peInv_preserve_tmp ctx hinv hcs_fd hmem_fd_s
  -- 1500..1507: tb[46] := tb[4] (L)
  obtain ⟨h1, rh1, hpch1, hmh1, hx10_h1, hrh1⟩ := step_alu_ex (regions := regions) (s := fd) (idx := 1500) (rd := .x10) (val := 46#64) (by omega) hpcfd dec_1500 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨h2, rh2, hpch2, hmh2, hx10_h2, hrh2⟩ := step_alu_ex (regions := regions) (s := h1) (idx := 1501) (rd := .x10) (val := BitVec.ofNat 64 46 * BitVec.ofNat 64 (8 * L)) (by omega) hpch1 dec_1501 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_h1, (hrh1 .x18 (by decide)).trans hinv_fd.2.2.1]) (by decide)
  obtain ⟨h3, rh3, hpch3, hmh3, hx10_h3, hrh3⟩ := step_alu_ex (regions := regions) (s := h2) (idx := 1502) (rd := .x10) (val := BitVec.ofNat 64 (tb + 46 * (8 * L))) (by omega) hpch2 dec_1502 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrh2 .x22 (by decide)).trans ((hrh1 .x22 (by decide)).trans hinv_fd.2.2.2.2.2.1), hx10_h2, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨h4, rh4, hpch4, hmh4, hx11_h4, hrh4⟩ := step_alu_ex (regions := regions) (s := h3) (idx := 1503) (rd := .x11) (val := 4#64) (by omega) hpch3 dec_1503 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨h5, rh5, hpch5, hmh5, hx11_h5, hrh5⟩ := step_alu_ex (regions := regions) (s := h4) (idx := 1504) (rd := .x11) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 (8 * L)) (by omega) hpch4 dec_1504 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_h4, (hrh4 .x18 (by decide)).trans ((hrh3 .x18 (by decide)).trans ((hrh2 .x18 (by decide)).trans ((hrh1 .x18 (by decide)).trans hinv_fd.2.2.1)))]) (by decide)
  obtain ⟨h6, rh6, hpch6, hmh6, hx11_h6, hrh6⟩ := step_alu_ex (regions := regions) (s := h5) (idx := 1505) (rd := .x11) (val := BitVec.ofNat 64 (tb + 4 * (8 * L))) (by omega) hpch5 dec_1505 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrh5 .x22 (by decide)).trans ((hrh4 .x22 (by decide)).trans ((hrh3 .x22 (by decide)).trans ((hrh2 .x22 (by decide)).trans ((hrh1 .x22 (by decide)).trans hinv_fd.2.2.2.2.2.1)))), hx11_h5, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨h7, rh7, hpch7, hmh7, hx12_h7, hrh7⟩ := step_alu_ex (regions := regions) (s := h6) (idx := 1506) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpch6 dec_1506 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrh6 .x9 (by decide)).trans ((hrh5 .x9 (by decide)).trans ((hrh4 .x9 (by decide)).trans ((hrh3 .x9 (by decide)).trans ((hrh2 .x9 (by decide)).trans ((hrh1 .x9 (by decide)).trans hinv_fd.2.1))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨h8, rh8, hpch8, hmh8, hx1_h8, hrh8⟩ := step_jal_ex (regions := regions) (s := h7) (idx := 1507) (target := lbl_bi_copy) (by omega) hpch7 dec_1507 (pc_jal_bwd (off := 2091520) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hmh8_fd : h8.mem = fd.mem := hmh8.trans (hmh7.trans (hmh6.trans (hmh5.trans (hmh4.trans (hmh3.trans (hmh2.trans hmh1))))))
  obtain ⟨hicp, rhicp, hpchicp, hreghicp, hmemhicp, _, hShicp⟩ :=
    run_bi_copy (pe_slot_buf1 ctx.htb (slot := 46) (by omega))
      (pe_slot_buf1 ctx.htb (slot := 4) (by omega)).toRead (Or.inr (Or.inr (by omega))) (by omega) (by omega)
      hpch8 hx1_h8
      ((hrh8 .x10 (by decide)).trans ((hrh7 .x10 (by decide)).trans ((hrh6 .x10 (by decide)).trans ((hrh5 .x10 (by decide)).trans ((hrh4 .x10 (by decide)).trans hx10_h3)))))
      ((hrh8 .x11 (by decide)).trans ((hrh7 .x11 (by decide)).trans hx11_h6))
      ((hrh8 .x12 (by decide)).trans hx12_h7)
  have hhi_hicp : getS hicp (tb + 46 * (8 * L)) L = hi :=
    hShicp.trans ((getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmh8_fd]).trans hhi_fd_L)
  have hlo_hicp : getS hicp (tb + 45 * (8 * L)) L = lo := by
    rw [show getS hicp _ L = getS locp _ L from getS_congr fun l hl => by
      rw [hmemhicp _ (by omega) (Or.inl (by omega)), pe_rdW_of_mem_eq (s1 := h8) (s2 := fd) (by simp [hmh8_fd]),
          hmemfd _ (by omega) (by rintro (h|h|h|h|h|h) <;> [simp only [InRange] at h; simp only [InRange] at h; exact ctx.htb_hdr.elim (fun h1 => by have ⟨_, _⟩ := pe_sdivHdr_bounds h; omega) (fun h1 => by have ⟨_, _⟩ := pe_sdivHdr_bounds h; omega); exact ctx.htb_hdr.elim (fun h1 => by omega) (fun h1 => by omega); exact ctx.htb_hdr.elim (fun h1 => by omega) (fun h1 => by omega); simp only [InRange] at h] <;> omega),
          pe_rdW_of_mem_eq (s1 := f12) (s2 := sx2) (by simp [hmf12_sx2]),
          hmemsx2 _ (by omega) (Or.inr (by omega)), pe_rdW_of_mem_eq (s1 := sx2j) (s2 := hadd) (by simp [hmsx2j]),
          hmemhadd _ (by omega) (Or.inr (by omega)), pe_rdW_of_mem_eq (s1 := b9) (s2 := locp) (by simp [hmb9_locp])], hlo_locp]
  have hcs_hicp : ∀ r, IsCalleeSaved r → r ≠ .x1 → hicp.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hreghicp r hn.1).trans ((hrh8 r h1).trans ((hrh7 r hn.2.2.2).trans ((hrh6 r hn.2.2.1).trans ((hrh5 r hn.2.2.1).trans ((hrh4 r hn.2.2.1).trans ((hrh3 r hn.2.1).trans ((hrh2 r hn.2.1).trans ((hrh1 r hn.2.1).trans (hcs_fd r hr h1)))))))))
  have hmem_hicp_s : MemExcept s hicp (PrimalEnumTmpMod L sb tb) :=
    hmem_fd_s.trans ((MemExcept.of_mem_eq hmh8_fd _).trans (MemExcept.of_memOnlyIn hmemhicp fun _ h1 h2 => pe_tb_tmpMod44 ctx.htb_hdr (by omega) (by omega)))
  have hinv_hicp := peInv_preserve_tmp ctx hinv hcs_hicp hmem_hicp_s
  have h408_hicp : rdW hicp (sb + 408) = BitVec.ofNat 64 j := by
    rw [hmemhicp.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
        pe_rdW_of_mem_eq (s1 := h8) (s2 := fd) (by simp [hmh8_fd]),
        hmemfd _ (by omega) (by rintro (h|h|h|h|h|h) <;> [exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); (have ⟨_, _⟩ := pe_sdivHdr_bounds h; omega); omega; omega; exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega)]),
        pe_rdW_of_mem_eq (s1 := f12) (s2 := sx2) (by simp [hmf12_sx2]), h408_sx2]
  -- 1508..1516: bi_cmp_s(tb[45], tb[46], L); BLT x0 x10 -> 1787
  obtain ⟨cm1, rcm1, hpccm1, hmcm1, hx10_cm1, hrcm1⟩ := step_alu_ex (regions := regions) (s := hicp) (idx := 1508) (rd := .x10) (val := 45#64) (by omega) hpchicp dec_1508 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨cm2, rcm2, hpccm2, hmcm2, hx10_cm2, hrcm2⟩ := step_alu_ex (regions := regions) (s := cm1) (idx := 1509) (rd := .x10) (val := BitVec.ofNat 64 45 * BitVec.ofNat 64 (8 * L)) (by omega) hpccm1 dec_1509 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_cm1, (hrcm1 .x18 (by decide)).trans hinv_hicp.2.2.1]) (by decide)
  obtain ⟨cm3, rcm3, hpccm3, hmcm3, hx10_cm3, hrcm3⟩ := step_alu_ex (regions := regions) (s := cm2) (idx := 1510) (rd := .x10) (val := BitVec.ofNat 64 (tb + 45 * (8 * L))) (by omega) hpccm2 dec_1510 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrcm2 .x22 (by decide)).trans ((hrcm1 .x22 (by decide)).trans hinv_hicp.2.2.2.2.2.1), hx10_cm2, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨cm4, rcm4, hpccm4, hmcm4, hx11_cm4, hrcm4⟩ := step_alu_ex (regions := regions) (s := cm3) (idx := 1511) (rd := .x11) (val := 46#64) (by omega) hpccm3 dec_1511 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨cm5, rcm5, hpccm5, hmcm5, hx11_cm5, hrcm5⟩ := step_alu_ex (regions := regions) (s := cm4) (idx := 1512) (rd := .x11) (val := BitVec.ofNat 64 46 * BitVec.ofNat 64 (8 * L)) (by omega) hpccm4 dec_1512 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_cm4, (hrcm4 .x18 (by decide)).trans ((hrcm3 .x18 (by decide)).trans ((hrcm2 .x18 (by decide)).trans ((hrcm1 .x18 (by decide)).trans hinv_hicp.2.2.1)))]) (by decide)
  obtain ⟨cm6, rcm6, hpccm6, hmcm6, hx11_cm6, hrcm6⟩ := step_alu_ex (regions := regions) (s := cm5) (idx := 1513) (rd := .x11) (val := BitVec.ofNat 64 (tb + 46 * (8 * L))) (by omega) hpccm5 dec_1513 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrcm5 .x22 (by decide)).trans ((hrcm4 .x22 (by decide)).trans ((hrcm3 .x22 (by decide)).trans ((hrcm2 .x22 (by decide)).trans ((hrcm1 .x22 (by decide)).trans hinv_hicp.2.2.2.2.2.1)))), hx11_cm5, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨cm7, rcm7, hpccm7, hmcm7, hx12_cm7, hrcm7⟩ := step_alu_ex (regions := regions) (s := cm6) (idx := 1514) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpccm6 dec_1514 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrcm6 .x9 (by decide)).trans ((hrcm5 .x9 (by decide)).trans ((hrcm4 .x9 (by decide)).trans ((hrcm3 .x9 (by decide)).trans ((hrcm2 .x9 (by decide)).trans ((hrcm1 .x9 (by decide)).trans hinv_hicp.2.1))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨cm8, rcm8, hpccm8, hmcm8, hx1_cm8, hrcm8⟩ := step_jal_ex (regions := regions) (s := cm7) (idx := 1515) (target := lbl_bi_cmp_s) (by omega) hpccm7 dec_1515 (pc_jal_bwd (off := 2091816) (by decide) (by decide) (by omega) (by simp [lbl_bi_cmp_s])) (by decide)
  have hmcm8_hicp : cm8.mem = hicp.mem := hmcm8.trans (hmcm7.trans (hmcm6.trans (hmcm5.trans (hmcm4.trans (hmcm3.trans (hmcm2.trans hmcm1))))))
  obtain ⟨cmp, rcmp, hpccmp, hmcmps, hregcmp, hcmp_res⟩ :=
    run_bi_cmp_s (pe_slot_buf1 ctx.htb (slot := 45) (by omega)).toRead
      (pe_slot_buf1 ctx.htb (slot := 46) (by omega)).toRead
      (by omega) (by omega) (by omega) hpccm8 hx1_cm8
      ((hrcm8 .x10 (by decide)).trans ((hrcm7 .x10 (by decide)).trans ((hrcm6 .x10 (by decide)).trans ((hrcm5 .x10 (by decide)).trans ((hrcm4 .x10 (by decide)).trans hx10_cm3)))))
      ((hrcm8 .x11 (by decide)).trans ((hrcm7 .x11 (by decide)).trans hx11_cm6))
      ((hrcm8 .x12 (by decide)).trans hx12_cm7)
  have hcmps_s : MemExcept s cmp (PrimalEnumTmpMod L sb tb) :=
    hmem_hicp_s.trans (MemExcept.of_mem_eq (hmcmps.trans hmcm8_hicp) _)
  have hcs_cmp : ∀ r, IsCalleeSaved r → r ≠ .x1 → cmp.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregcmp r hn.1 hn.2.1).trans ((hrcm8 r h1).trans ((hrcm7 r hn.2.2.2).trans ((hrcm6 r hn.2.2.1).trans ((hrcm5 r hn.2.2.1).trans ((hrcm4 r hn.2.2.1).trans ((hrcm3 r hn.2.1).trans ((hrcm2 r hn.2.1).trans ((hrcm1 r hn.2.1).trans (hcs_hicp r hr h1)))))))))
  have hlo_cm8 : getS cm8 (tb + 45 * (8 * L)) L = lo := (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmcm8_hicp]).trans hlo_hicp
  have hhi_cm8 : getS cm8 (tb + 46 * (8 * L)) L = hi := (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmcm8_hicp]).trans hhi_hicp
  have h408_cmp : rdW cmp (sb + 408) = BitVec.ofNat 64 j := by
    rw [pe_rdW_of_mem_eq (s1 := cmp) (s2 := hicp) (by simp [hmcmps, hmcm8_hicp]), h408_hicp]
  have hpres_e_cmp : ∀ bank idx, ((bank < 5 ∧ idx < k) ∨ (bank = 4 ∧ idx = k)) →
      peReadE cmp eBase k L bank idx = peReadE s eBase k L bank idx := fun bank idx hidx => by
    have hge := eAddr_ge eBase k L bank idx; have hle := eAddr_le_end (eBase := eBase) (L := L) hidx
    exact getS_congr fun l hl => hcmps_s _ (by omega) (not_tmpMod_eBase ctx.he_tb ctx.he_hdr (by omega) (by omega))
  have r_to_cmp :=
    GuardedRunsLe.of_exact (rn1 |>.thenDo rn2 |>.thenDo rn3 |>.thenDo rn4 |>.thenDo rn5 |>.thenDo rn6 |>.thenDo rn7 |>.thenDo rn8)
    |>.thenDo rns
    |>.thenDo (GuardedRunsLe.of_exact (ra1 |>.thenDo ra2 |>.thenDo ra3 |>.thenDo ra4 |>.thenDo ra5 |>.thenDo ra6 |>.thenDo ra7 |>.thenDo ra8 |>.thenDo ra9))
    |>.thenDo rlsub
    |>.thenDo (GuardedRunsLe.of_exact rsx1j)
    |>.thenDo rsx1
    |>.thenDo (GuardedRunsLe.of_exact (rc1 |>.thenDo rc2 |>.thenDo rc3 |>.thenDo rc4 |>.thenDo rc5 |>.thenDo rc6 |>.thenDo rc7 |>.thenDo rc8 |>.thenDo rc9 |>.thenDo rc10 |>.thenDo rc11 |>.thenDo rc12))
    |>.thenDo rcd
    |>.thenDo (GuardedRunsLe.of_exact (rl1 |>.thenDo rl2 |>.thenDo rl3 |>.thenDo rl4 |>.thenDo rl5 |>.thenDo rl6 |>.thenDo rl7 |>.thenDo rl8))
    |>.thenDo rlocp
    |>.thenDo (GuardedRunsLe.of_exact (rb1 |>.thenDo rb2 |>.thenDo rb3 |>.thenDo rb4 |>.thenDo rb5 |>.thenDo rb6 |>.thenDo rb7 |>.thenDo rb8 |>.thenDo rb9))
    |>.thenDo rhadd
    |>.thenDo (GuardedRunsLe.of_exact rsx2j)
    |>.thenDo rsx2
    |>.thenDo (GuardedRunsLe.of_exact (rf1 |>.thenDo rf2 |>.thenDo rf3 |>.thenDo rf4 |>.thenDo rf5 |>.thenDo rf6 |>.thenDo rf7 |>.thenDo rf8 |>.thenDo rf9 |>.thenDo rf10 |>.thenDo rf11 |>.thenDo rf12))
    |>.thenDo rfd
    |>.thenDo (GuardedRunsLe.of_exact (rh1 |>.thenDo rh2 |>.thenDo rh3 |>.thenDo rh4 |>.thenDo rh5 |>.thenDo rh6 |>.thenDo rh7 |>.thenDo rh8))
    |>.thenDo rhicp
    |>.thenDo (GuardedRunsLe.of_exact (rcm1 |>.thenDo rcm2 |>.thenDo rcm3 |>.thenDo rcm4 |>.thenDo rcm5 |>.thenDo rcm6 |>.thenDo rcm7 |>.thenDo rcm8))
    |>.thenDo rcmp
  by_cases hgt : hi < lo
  · -- Branch taken: BLT x0 x10 -> 1787 (pe_up)
    have hlt0 : (0#64 : BitVec 64).slt (cmp.getReg .x10) = true := by
      rw [hcmp_res, hlo_cm8, hhi_cm8]; split_ifs <;> try omega
      decide
    obtain ⟨br, rbr, hpcbr, hmbr, hrbr⟩ := step_br_ex (regions := regions) (s := cmp) (idx := 1516) (target := 1787)
      (by omega) hpccmp dec_1516 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [getReg_x0, hlt0]; simp only [ite_true, hpccmp]
          rw [show (1084 : BitVec 13) = BitVec.ofNat 13 1084 from rfl]
          exact congrArg cmp.setPC (pc_branch_fwd (idx := 1516) (target := 1787) (off := 1084) (by decide) (by decide)))
    refine ⟨br, (r_to_cmp.thenDo (GuardedRunsLe.of_exact rbr)).mono (by simp only [cPeFresh2]; omega) (by simp only [instructionCycles, cPeFresh2]; omega),
      fun r hr h1 => (hrbr r).trans (hcs_cmp r hr h1),
      (hcmps_s.mono fun _ h => pe_tmpMod_loopMod h).trans (MemExcept.of_mem_eq hmbr _),
      fun u hu _ => (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmbr]).trans (hpres_e_cmp 0 u (Or.inl ⟨by decide, hu⟩)),
      fun u hu => (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmbr]).trans (hpres_e_cmp 1 u (Or.inl ⟨by decide, hu⟩)),
      fun u hu _ => (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmbr]).trans (hpres_e_cmp 3 u (Or.inl ⟨by decide, hu⟩)),
      fun u hu => (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmbr]).trans (hpres_e_cmp 4 u (by omega)),
      getS_congr fun l hl => by rw [pe_rdW_of_mem_eq hmbr]; exact hcmps_s _ (by omega) (not_tmpMod_best (by omega) (by omega)),
      by rw [pe_rdW_of_mem_eq (s1 := br) (s2 := cmp) (by simp [hmbr]), h408_cmp],
      fun _ => hpcbr, fun hle => (by omega : False).elim⟩
  · -- Branch not taken: lo ≤ hi; write lo[j], hi[j], x[j] and jump to 1568
    have hle : lo ≤ hi := by omega
    have hge0 : (0#64 : BitVec 64).slt (cmp.getReg .x10) = false := by
      rw [hcmp_res, hlo_cm8, hhi_cm8]; split_ifs <;> try omega
      all_goals decide
    obtain ⟨br, rbr, hpcbr, hmbr, hrbr⟩ := step_br_ex (regions := regions) (s := cmp) (idx := 1516) (target := 1517)
      (by omega) hpccmp dec_1516 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [getReg_x0, hge0]; simp only [Bool.false_eq_true, ite_false, hpccmp]; exact congrArg cmp.setPC (pc_add4 1516))
    have hcs_br : ∀ r, IsCalleeSaved r → r ≠ .x1 → br.getReg r = s.getReg r := fun r hr h1 => (hrbr r).trans (hcs_cmp r hr h1)
    have hmem_br_s : MemExcept s br (PrimalEnumLoopMod eBase k L sb tb) := (hcmps_s.mono fun _ h => pe_tmpMod_loopMod h).trans (MemExcept.of_mem_eq hmbr _)
    have hinv_br := peInv_preserve ctx hinv hcs_br hmem_br_s
    have h408_br : rdW br (sb + 408) = BitVec.ofNat 64 j := by rw [pe_rdW_of_mem_eq (s1 := br) (s2 := cmp) (by simp [hmbr]), h408_cmp]
    have hlo_br : getS br (tb + 45 * (8 * L)) L = lo := (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmbr, hmcmps, hmcm8_hicp]).trans hlo_hicp
    have hhi_br : getS br (tb + 46 * (8 * L)) L = hi := (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmbr, hmcmps, hmcm8_hicp]).trans hhi_hicp
    -- 1517..1527: lo[j] := tb[45]
    have he2_le := eAddr_le_end (eBase := eBase) (L := L) (bank := 2) (Or.inl ⟨by decide, hjk⟩)
    have he2_ge := eAddr_ge eBase k L 2 j
    obtain ⟨w1, rw1, hpcw1, hmw1, hx5_w1, hrw1⟩ := step_ld_ex (regions := regions) (s := br) (idx := 1517) (addr := sb + 408) (by omega) hpcbr dec_1517 (by rw [hinv_br.2.2.2.2.1, show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
    obtain ⟨w2, rw2, hpcw2, hmw2, hx28_w2, hrw2⟩ := step_alu_ex (regions := regions) (s := w1) (idx := 1518) (rd := .x28) (val := 2#64) (by omega) hpcw1 dec_1518 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨w3, rw3, hpcw3, hmw3, hx28_w3, hrw3⟩ := step_alu_ex (regions := regions) (s := w2) (idx := 1519) (rd := .x28) (val := BitVec.ofNat 64 2 * BitVec.ofNat 64 k) (by omega) hpcw2 dec_1519 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_w2, (hrw2 .x8 (by decide)).trans ((hrw1 .x8 (by decide)).trans hinv_br.1)]) (by decide)
    obtain ⟨w4, rw4, hpcw4, hmw4, hx28_w4, hrw4⟩ := step_alu_ex (regions := regions) (s := w3) (idx := 1520) (rd := .x28) (val := BitVec.ofNat 64 2 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) (by omega) hpcw3 dec_1520 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_w3, (hrw3 .x5 (by decide)).trans ((hrw2 .x5 (by decide)).trans (hx5_w1.trans h408_br))]) (by decide)
    obtain ⟨w5, rw5, hpcw5, hmw5, hx28_w5, hrw5⟩ := step_alu_ex (regions := regions) (s := w4) (idx := 1521) (rd := .x28) (val := (BitVec.ofNat 64 2 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) * BitVec.ofNat 64 (8 * L)) (by omega) hpcw4 dec_1521 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_w4, (hrw4 .x18 (by decide)).trans ((hrw3 .x18 (by decide)).trans ((hrw2 .x18 (by decide)).trans ((hrw1 .x18 (by decide)).trans hinv_br.2.2.1)))]) (by decide)
    obtain ⟨w6, rw6, hpcw6, hmw6, hx10_w6, hrw6⟩ := step_alu_ex (regions := regions) (s := w5) (idx := 1522) (rd := .x10) (val := BitVec.ofNat 64 (eAddr eBase k L 2 j)) (by omega) hpcw5 dec_1522 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrw5 .x23 (by decide)).trans ((hrw4 .x23 (by decide)).trans ((hrw3 .x23 (by decide)).trans ((hrw2 .x23 (by decide)).trans ((hrw1 .x23 (by decide)).trans hinv_br.2.2.2.2.2.2.1)))), hx28_w5, pe_bv64_eAddr_eq (by unfold eAddr at he2_le; omega)]) (by decide)
    obtain ⟨w7, rw7, hpcw7, hmw7, hx11_w7, hrw7⟩ := step_alu_ex (regions := regions) (s := w6) (idx := 1523) (rd := .x11) (val := 45#64) (by omega) hpcw6 dec_1523 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨w8, rw8, hpcw8, hmw8, hx11_w8, hrw8⟩ := step_alu_ex (regions := regions) (s := w7) (idx := 1524) (rd := .x11) (val := BitVec.ofNat 64 45 * BitVec.ofNat 64 (8 * L)) (by omega) hpcw7 dec_1524 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_w7, (hrw7 .x18 (by decide)).trans ((hrw6 .x18 (by decide)).trans ((hrw5 .x18 (by decide)).trans ((hrw4 .x18 (by decide)).trans ((hrw3 .x18 (by decide)).trans ((hrw2 .x18 (by decide)).trans ((hrw1 .x18 (by decide)).trans hinv_br.2.2.1))))))]) (by decide)
    obtain ⟨w9, rw9, hpcw9, hmw9, hx11_w9, hrw9⟩ := step_alu_ex (regions := regions) (s := w8) (idx := 1525) (rd := .x11) (val := BitVec.ofNat 64 (tb + 45 * (8 * L))) (by omega) hpcw8 dec_1525 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrw8 .x22 (by decide)).trans ((hrw7 .x22 (by decide)).trans ((hrw6 .x22 (by decide)).trans ((hrw5 .x22 (by decide)).trans ((hrw4 .x22 (by decide)).trans ((hrw3 .x22 (by decide)).trans ((hrw2 .x22 (by decide)).trans ((hrw1 .x22 (by decide)).trans hinv_br.2.2.2.2.2.1))))))), hx11_w8, ← BitVec.ofNat_mul, bv64_add]) (by decide)
    obtain ⟨w10, rw10, hpcw10, hmw10, hx12_w10, hrw10⟩ := step_alu_ex (regions := regions) (s := w9) (idx := 1526) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpcw9 dec_1526 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrw9 .x9 (by decide)).trans ((hrw8 .x9 (by decide)).trans ((hrw7 .x9 (by decide)).trans ((hrw6 .x9 (by decide)).trans ((hrw5 .x9 (by decide)).trans ((hrw4 .x9 (by decide)).trans ((hrw3 .x9 (by decide)).trans ((hrw2 .x9 (by decide)).trans ((hrw1 .x9 (by decide)).trans hinv_br.2.1)))))))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨w11, rw11, hpcw11, hmw11, hx1_w11, hrw11⟩ := step_jal_ex (regions := regions) (s := w10) (idx := 1527) (target := lbl_bi_copy) (by omega) hpcw10 dec_1527 (pc_jal_bwd (off := 2091440) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
    have hmw11_br : w11.mem = br.mem := hmw11.trans (hmw10.trans (hmw9.trans (hmw8.trans (hmw7.trans (hmw6.trans (hmw5.trans (hmw4.trans (hmw3.trans (hmw2.trans hmw1)))))))))
    obtain ⟨wc1, rwc1, hpcwc1, hregwc1, hmemwc1, _, hSwc1⟩ :=
      run_bi_copy (eAddr_buf ctx.he (Or.inl ⟨by decide, hjk⟩)) (pe_slot_buf1 ctx.htb (slot := 45) (by omega)).toRead
        (ctx.he_tb.elim (fun h => Or.inr (Or.inl (by omega))) (fun h => Or.inr (Or.inr (by omega))))
        (by omega) (by omega) hpcw11 hx1_w11
        ((hrw11 .x10 (by decide)).trans ((hrw10 .x10 (by decide)).trans ((hrw9 .x10 (by decide)).trans ((hrw8 .x10 (by decide)).trans ((hrw7 .x10 (by decide)).trans hx10_w6)))))
        ((hrw11 .x11 (by decide)).trans ((hrw10 .x11 (by decide)).trans hx11_w9))
        ((hrw11 .x12 (by decide)).trans hx12_w10)
    have hlo_wc1 : peReadE wc1 eBase k L 2 j = lo :=
      hSwc1.trans ((getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmw11_br]).trans hlo_br)
    have hcs_wc1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → wc1.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregwc1 r hn.1).trans ((hrw11 r h1).trans ((hrw10 r hn.2.2.2.2.1).trans ((hrw9 r hn.2.2.2.1).trans ((hrw8 r hn.2.2.2.1).trans ((hrw7 r hn.2.2.2.1).trans ((hrw6 r hn.2.2.1).trans ((hrw5 r hn.2.2.2.2.2).trans ((hrw4 r hn.2.2.2.2.2).trans ((hrw3 r hn.2.2.2.2.2).trans ((hrw2 r hn.2.2.2.2.2).trans ((hrw1 r hn.2.1).trans (hcs_br r hr h1))))))))))))
    have hmem_wc1_s : MemExcept s wc1 (PrimalEnumLoopMod eBase k L sb tb) :=
      hmem_br_s.trans ((MemExcept.of_mem_eq hmw11_br _).trans (MemExcept.of_memOnlyIn hmemwc1 fun _ h1 h2 => ⟨Or.inl ⟨by omega, by omega⟩, ctx.he_hdr.elim (fun h => by omega) (fun h => by omega)⟩))
    have hinv_wc1 := peInv_preserve ctx hinv hcs_wc1 hmem_wc1_s
    have h408_wc1 : rdW wc1 (sb + 408) = BitVec.ofNat 64 j := by
      rw [hmemwc1.rdW_eq (by omega) (ctx.he_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
          pe_rdW_of_mem_eq (s1 := w11) (s2 := br) (by simp [hmw11_br]), h408_br]
    have hhi_wc1 : getS wc1 (tb + 46 * (8 * L)) L = hi := by
      rw [show getS wc1 _ L = getS br _ L from getS_congr fun l hl => by
        rw [hmemwc1 _ (by omega) (ctx.he_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
            pe_rdW_of_mem_eq (s1 := w11) (s2 := br) (by simp [hmw11_br])], hhi_br]
    have hlo45_wc1 : getS wc1 (tb + 45 * (8 * L)) L = lo := by
      rw [show getS wc1 _ L = getS br _ L from getS_congr fun l hl => by
        rw [hmemwc1 _ (by omega) (ctx.he_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
            pe_rdW_of_mem_eq (s1 := w11) (s2 := br) (by simp [hmw11_br])], hlo_br]
    -- 1528..1538: hi[j] := tb[46]
    have he3_le := eAddr_le_end (eBase := eBase) (L := L) (bank := 3) (Or.inl ⟨by decide, hjk⟩)
    have he3_ge := eAddr_ge eBase k L 3 j
    obtain ⟨v1, rv1, hpcv1, hmv1, hx5_v1, hrv1⟩ := step_ld_ex (regions := regions) (s := wc1) (idx := 1528) (addr := sb + 408) (by omega) hpcwc1 dec_1528 (by rw [hinv_wc1.2.2.2.2.1, show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
    obtain ⟨v2, rv2, hpcv2, hmv2, hx28_v2, hrv2⟩ := step_alu_ex (regions := regions) (s := v1) (idx := 1529) (rd := .x28) (val := 3#64) (by omega) hpcv1 dec_1529 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨v3, rv3, hpcv3, hmv3, hx28_v3, hrv3⟩ := step_alu_ex (regions := regions) (s := v2) (idx := 1530) (rd := .x28) (val := BitVec.ofNat 64 3 * BitVec.ofNat 64 k) (by omega) hpcv2 dec_1530 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_v2, (hrv2 .x8 (by decide)).trans ((hrv1 .x8 (by decide)).trans hinv_wc1.1)]) (by decide)
    obtain ⟨v4, rv4, hpcv4, hmv4, hx28_v4, hrv4⟩ := step_alu_ex (regions := regions) (s := v3) (idx := 1531) (rd := .x28) (val := BitVec.ofNat 64 3 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) (by omega) hpcv3 dec_1531 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_v3, (hrv3 .x5 (by decide)).trans ((hrv2 .x5 (by decide)).trans (hx5_v1.trans h408_wc1))]) (by decide)
    obtain ⟨v5, rv5, hpcv5, hmv5, hx28_v5, hrv5⟩ := step_alu_ex (regions := regions) (s := v4) (idx := 1532) (rd := .x28) (val := (BitVec.ofNat 64 3 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) * BitVec.ofNat 64 (8 * L)) (by omega) hpcv4 dec_1532 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_v4, (hrv4 .x18 (by decide)).trans ((hrv3 .x18 (by decide)).trans ((hrv2 .x18 (by decide)).trans ((hrv1 .x18 (by decide)).trans hinv_wc1.2.2.1)))]) (by decide)
    obtain ⟨v6, rv6, hpcv6, hmv6, hx10_v6, hrv6⟩ := step_alu_ex (regions := regions) (s := v5) (idx := 1533) (rd := .x10) (val := BitVec.ofNat 64 (eAddr eBase k L 3 j)) (by omega) hpcv5 dec_1533 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrv5 .x23 (by decide)).trans ((hrv4 .x23 (by decide)).trans ((hrv3 .x23 (by decide)).trans ((hrv2 .x23 (by decide)).trans ((hrv1 .x23 (by decide)).trans hinv_wc1.2.2.2.2.2.2.1)))), hx28_v5, pe_bv64_eAddr_eq (by unfold eAddr at he3_le; omega)]) (by decide)
    obtain ⟨v7, rv7, hpcv7, hmv7, hx11_v7, hrv7⟩ := step_alu_ex (regions := regions) (s := v6) (idx := 1534) (rd := .x11) (val := 46#64) (by omega) hpcv6 dec_1534 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨v8, rv8, hpcv8, hmv8, hx11_v8, hrv8⟩ := step_alu_ex (regions := regions) (s := v7) (idx := 1535) (rd := .x11) (val := BitVec.ofNat 64 46 * BitVec.ofNat 64 (8 * L)) (by omega) hpcv7 dec_1535 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_v7, (hrv7 .x18 (by decide)).trans ((hrv6 .x18 (by decide)).trans ((hrv5 .x18 (by decide)).trans ((hrv4 .x18 (by decide)).trans ((hrv3 .x18 (by decide)).trans ((hrv2 .x18 (by decide)).trans ((hrv1 .x18 (by decide)).trans hinv_wc1.2.2.1))))))]) (by decide)
    obtain ⟨v9, rv9, hpcv9, hmv9, hx11_v9, hrv9⟩ := step_alu_ex (regions := regions) (s := v8) (idx := 1536) (rd := .x11) (val := BitVec.ofNat 64 (tb + 46 * (8 * L))) (by omega) hpcv8 dec_1536 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrv8 .x22 (by decide)).trans ((hrv7 .x22 (by decide)).trans ((hrv6 .x22 (by decide)).trans ((hrv5 .x22 (by decide)).trans ((hrv4 .x22 (by decide)).trans ((hrv3 .x22 (by decide)).trans ((hrv2 .x22 (by decide)).trans ((hrv1 .x22 (by decide)).trans hinv_wc1.2.2.2.2.2.1))))))), hx11_v8, ← BitVec.ofNat_mul, bv64_add]) (by decide)
    obtain ⟨v10, rv10, hpcv10, hmv10, hx12_v10, hrv10⟩ := step_alu_ex (regions := regions) (s := v9) (idx := 1537) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpcv9 dec_1537 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrv9 .x9 (by decide)).trans ((hrv8 .x9 (by decide)).trans ((hrv7 .x9 (by decide)).trans ((hrv6 .x9 (by decide)).trans ((hrv5 .x9 (by decide)).trans ((hrv4 .x9 (by decide)).trans ((hrv3 .x9 (by decide)).trans ((hrv2 .x9 (by decide)).trans ((hrv1 .x9 (by decide)).trans hinv_wc1.2.1)))))))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨v11, rv11, hpcv11, hmv11, hx1_v11, hrv11⟩ := step_jal_ex (regions := regions) (s := v10) (idx := 1538) (target := lbl_bi_copy) (by omega) hpcv10 dec_1538 (pc_jal_bwd (off := 2091396) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
    have hmv11_wc1 : v11.mem = wc1.mem := hmv11.trans (hmv10.trans (hmv9.trans (hmv8.trans (hmv7.trans (hmv6.trans (hmv5.trans (hmv4.trans (hmv3.trans (hmv2.trans hmv1)))))))))
    obtain ⟨wc2, rwc2, hpcwc2, hregwc2, hmemwc2, _, hSwc2⟩ :=
      run_bi_copy (eAddr_buf ctx.he (Or.inl ⟨by decide, hjk⟩)) (pe_slot_buf1 ctx.htb (slot := 46) (by omega)).toRead
        (ctx.he_tb.elim (fun h => Or.inr (Or.inl (by omega))) (fun h => Or.inr (Or.inr (by omega))))
        (by omega) (by omega) hpcv11 hx1_v11
        ((hrv11 .x10 (by decide)).trans ((hrv10 .x10 (by decide)).trans ((hrv9 .x10 (by decide)).trans ((hrv8 .x10 (by decide)).trans ((hrv7 .x10 (by decide)).trans hx10_v6)))))
        ((hrv11 .x11 (by decide)).trans ((hrv10 .x11 (by decide)).trans hx11_v9))
        ((hrv11 .x12 (by decide)).trans hx12_v10)
    have hhi_wc2 : peReadE wc2 eBase k L 3 j = hi :=
      hSwc2.trans ((getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmv11_wc1]).trans hhi_wc1)
    have hcs_wc2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → wc2.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregwc2 r hn.1).trans ((hrv11 r h1).trans ((hrv10 r hn.2.2.2.2.1).trans ((hrv9 r hn.2.2.2.1).trans ((hrv8 r hn.2.2.2.1).trans ((hrv7 r hn.2.2.2.1).trans ((hrv6 r hn.2.2.1).trans ((hrv5 r hn.2.2.2.2.2).trans ((hrv4 r hn.2.2.2.2.2).trans ((hrv3 r hn.2.2.2.2.2).trans ((hrv2 r hn.2.2.2.2.2).trans ((hrv1 r hn.2.1).trans (hcs_wc1 r hr h1))))))))))))
    have hmem_wc2_s : MemExcept s wc2 (PrimalEnumLoopMod eBase k L sb tb) :=
      hmem_wc1_s.trans ((MemExcept.of_mem_eq hmv11_wc1 _).trans (MemExcept.of_memOnlyIn hmemwc2 fun _ h1 h2 => ⟨Or.inl ⟨by omega, by omega⟩, ctx.he_hdr.elim (fun h => by omega) (fun h => by omega)⟩))
    have hinv_wc2 := peInv_preserve ctx hinv hcs_wc2 hmem_wc2_s
    have h408_wc2 : rdW wc2 (sb + 408) = BitVec.ofNat 64 j := by
      rw [hmemwc2.rdW_eq (by omega) (ctx.he_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
          pe_rdW_of_mem_eq (s1 := v11) (s2 := wc1) (by simp [hmv11_wc1]), h408_wc1]
    have hlo45_wc2 : getS wc2 (tb + 45 * (8 * L)) L = lo := by
      rw [show getS wc2 _ L = getS wc1 _ L from getS_congr fun l hl => by
        rw [hmemwc2 _ (by omega) (ctx.he_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
            pe_rdW_of_mem_eq (s1 := v11) (s2 := wc1) (by simp [hmv11_wc1])], hlo45_wc1]
    -- 1539..1547: x[j] := tb[45]; JAL 1568
    have he0_le := eAddr_le_end (eBase := eBase) (L := L) (bank := 0) (Or.inl ⟨by decide, hjk⟩)
    have he0_ge := eAddr_ge eBase k L 0 j
    obtain ⟨x1, rx1, hpcx1, hmx1, hx5_x1, hrx1⟩ := step_ld_ex (regions := regions) (s := wc2) (idx := 1539) (addr := sb + 408) (by omega) hpcwc2 dec_1539 (by rw [hinv_wc2.2.2.2.2.1, show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
    obtain ⟨x2, rx2, hpcx2, hmx2, hx28_x2, hrx2⟩ := step_alu_ex (regions := regions) (s := x1) (idx := 1540) (rd := .x28) (val := BitVec.ofNat 64 j * BitVec.ofNat 64 (8 * L)) (by omega) hpcx1 dec_1540 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_x1, h408_wc2, (hrx1 .x18 (by decide)).trans hinv_wc2.2.2.1]) (by decide)
    obtain ⟨x3, rx3, hpcx3, hmx3, hx10_x3, hrx3⟩ := step_alu_ex (regions := regions) (s := x2) (idx := 1541) (rd := .x10) (val := BitVec.ofNat 64 (eAddr eBase k L 0 j)) (by omega) hpcx2 dec_1541 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrx2 .x23 (by decide)).trans ((hrx1 .x23 (by decide)).trans hinv_wc2.2.2.2.2.2.2.1), hx28_x2, pe_bv64_eAddr0_eq (by unfold eAddr at he0_le; simp only [zero_mul, zero_add] at he0_le; omega)]) (by decide)
    obtain ⟨x4, rx4, hpcx4, hmx4, hx11_x4, hrx4⟩ := step_alu_ex (regions := regions) (s := x3) (idx := 1542) (rd := .x11) (val := 45#64) (by omega) hpcx3 dec_1542 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨x5, rx5, hpcx5, hmx5, hx11_x5, hrx5⟩ := step_alu_ex (regions := regions) (s := x4) (idx := 1543) (rd := .x11) (val := BitVec.ofNat 64 45 * BitVec.ofNat 64 (8 * L)) (by omega) hpcx4 dec_1543 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_x4, (hrx4 .x18 (by decide)).trans ((hrx3 .x18 (by decide)).trans ((hrx2 .x18 (by decide)).trans ((hrx1 .x18 (by decide)).trans hinv_wc2.2.2.1)))]) (by decide)
    obtain ⟨x6, rx6, hpcx6, hmx6, hx11_x6, hrx6⟩ := step_alu_ex (regions := regions) (s := x5) (idx := 1544) (rd := .x11) (val := BitVec.ofNat 64 (tb + 45 * (8 * L))) (by omega) hpcx5 dec_1544 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrx5 .x22 (by decide)).trans ((hrx4 .x22 (by decide)).trans ((hrx3 .x22 (by decide)).trans ((hrx2 .x22 (by decide)).trans ((hrx1 .x22 (by decide)).trans hinv_wc2.2.2.2.2.2.1)))), hx11_x5, ← BitVec.ofNat_mul, bv64_add]) (by decide)
    obtain ⟨x7, rx7, hpcx7, hmx7, hx12_x7, hrx7⟩ := step_alu_ex (regions := regions) (s := x6) (idx := 1545) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpcx6 dec_1545 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrx6 .x9 (by decide)).trans ((hrx5 .x9 (by decide)).trans ((hrx4 .x9 (by decide)).trans ((hrx3 .x9 (by decide)).trans ((hrx2 .x9 (by decide)).trans ((hrx1 .x9 (by decide)).trans hinv_wc2.2.1))))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨x8, rx8, hpcx8, hmx8, hx1_x8, hrx8⟩ := step_jal_ex (regions := regions) (s := x7) (idx := 1546) (target := lbl_bi_copy) (by omega) hpcx7 dec_1546 (pc_jal_bwd (off := 2091364) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
    have hmx8_wc2 : x8.mem = wc2.mem := hmx8.trans (hmx7.trans (hmx6.trans (hmx5.trans (hmx4.trans (hmx3.trans (hmx2.trans hmx1))))))
    obtain ⟨wc3, rwc3, hpcwc3, hregwc3, hmemwc3, _, hSwc3⟩ :=
      run_bi_copy (eAddr_buf ctx.he (Or.inl ⟨by decide, hjk⟩)) (pe_slot_buf1 ctx.htb (slot := 45) (by omega)).toRead
        (ctx.he_tb.elim (fun h => Or.inr (Or.inl (by omega))) (fun h => Or.inr (Or.inr (by omega))))
        (by omega) (by omega) hpcx8 hx1_x8
        ((hrx8 .x10 (by decide)).trans ((hrx7 .x10 (by decide)).trans ((hrx6 .x10 (by decide)).trans ((hrx5 .x10 (by decide)).trans ((hrx4 .x10 (by decide)).trans hx10_x3)))))
        ((hrx8 .x11 (by decide)).trans ((hrx7 .x11 (by decide)).trans hx11_x6))
        ((hrx8 .x12 (by decide)).trans hx12_x7)
    obtain ⟨ej, rej, hpcej, hmej, hrej⟩ := step_j_ex (regions := regions) (s := wc3) (idx := 1547) (target := 1568) (by omega) hpcwc3 dec_1547 (pc_jal_fwd (off := 84) (by decide) (by decide))
    have hcs_ej : ∀ r, IsCalleeSaved r → r ≠ .x1 → ej.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrej r).trans ((hregwc3 r hn.1).trans ((hrx8 r h1).trans ((hrx7 r hn.2.2.2.2.1).trans ((hrx6 r hn.2.2.2.1).trans ((hrx5 r hn.2.2.2.1).trans ((hrx4 r hn.2.2.2.1).trans ((hrx3 r hn.2.2.1).trans ((hrx2 r hn.2.2.2.2.2).trans ((hrx1 r hn.2.1).trans (hcs_wc2 r hr h1))))))))))
    have hmem_ej_s : MemExcept s ej (PrimalEnumLoopMod eBase k L sb tb) :=
      hmem_wc2_s.trans ((MemExcept.of_mem_eq hmx8_wc2 _).trans ((MemExcept.of_memOnlyIn hmemwc3 fun _ h1 h2 => ⟨Or.inl ⟨by omega, by omega⟩, ctx.he_hdr.elim (fun h => by omega) (fun h => by omega)⟩).trans (MemExcept.of_mem_eq hmej _)))
    have hdisj_e : ∀ b1 i1 b2 i2, ((b1 < 5 ∧ i1 < k) ∨ (b1 = 4 ∧ i1 = k)) → ((b2 < 5 ∧ i2 < k) ∨ (b2 = 4 ∧ i2 = k)) →
        (b1 ≠ b2 ∨ i1 ≠ i2) → eAddr eBase k L b1 i1 + 8 * L ≤ eAddr eBase k L b2 i2 ∨ eAddr eBase k L b2 i2 + 8 * L ≤ eAddr eBase k L b1 i1 :=
      fun b1 i1 b2 i2 h1 h2 hn => eAddr_disj h1 h2 hn
    have r_tail :=
      GuardedRunsLe.of_exact rbr
      |>.thenDo (GuardedRunsLe.of_exact (rw1 |>.thenDo rw2 |>.thenDo rw3 |>.thenDo rw4 |>.thenDo rw5 |>.thenDo rw6 |>.thenDo rw7 |>.thenDo rw8 |>.thenDo rw9 |>.thenDo rw10 |>.thenDo rw11))
      |>.thenDo rwc1
      |>.thenDo (GuardedRunsLe.of_exact (rv1 |>.thenDo rv2 |>.thenDo rv3 |>.thenDo rv4 |>.thenDo rv5 |>.thenDo rv6 |>.thenDo rv7 |>.thenDo rv8 |>.thenDo rv9 |>.thenDo rv10 |>.thenDo rv11))
      |>.thenDo rwc2
      |>.thenDo (GuardedRunsLe.of_exact (rx1 |>.thenDo rx2 |>.thenDo rx3 |>.thenDo rx4 |>.thenDo rx5 |>.thenDo rx6 |>.thenDo rx7 |>.thenDo rx8))
      |>.thenDo rwc3
      |>.thenDo (GuardedRunsLe.of_exact rej)
    refine ⟨ej, (r_to_cmp.thenDo r_tail).mono (by simp only [cPeFresh2]; omega) (by simp only [instructionCycles, cPeFresh2]; omega),
      hcs_ej, hmem_ej_s,
      fun u hu hne => by
        have hge := eAddr_ge eBase k L 0 u; have hle := eAddr_le_end (eBase := eBase) (L := L) (bank := 0) (Or.inl ⟨by decide, hu⟩)
        have hd0 := hdisj_e 0 u 0 j (Or.inl ⟨by decide, hu⟩) (Or.inl ⟨by decide, hjk⟩) (Or.inr hne)
        have hd3 := hdisj_e 0 u 3 j (Or.inl ⟨by decide, hu⟩) (Or.inl ⟨by decide, hjk⟩) (Or.inl (by decide))
        have hd2 := hdisj_e 0 u 2 j (Or.inl ⟨by decide, hu⟩) (Or.inl ⟨by decide, hjk⟩) (Or.inl (by decide))
        exact (getS_congr fun l hl => by
          rw [pe_rdW_of_mem_eq (s1 := ej) (s2 := wc3) (by simp [hmej]),
              hmemwc3 _ (by omega) (hd0.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))), pe_rdW_of_mem_eq (s1 := x8) (s2 := wc2) (by simp [hmx8_wc2]),
              hmemwc2 _ (by omega) (hd3.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))), pe_rdW_of_mem_eq (s1 := v11) (s2 := wc1) (by simp [hmv11_wc1]),
              hmemwc1 _ (by omega) (hd2.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))), pe_rdW_of_mem_eq (s1 := w11) (s2 := br) (by simp [hmw11_br]),
              pe_rdW_of_mem_eq (s1 := br) (s2 := cmp) (by simp [hmbr])]).trans (hpres_e_cmp 0 u (Or.inl ⟨by decide, hu⟩)),
      fun u hu => by
        have hge := eAddr_ge eBase k L 1 u; have hle := eAddr_le_end (eBase := eBase) (L := L) (bank := 1) (Or.inl ⟨by decide, hu⟩)
        have hd0 := hdisj_e 1 u 0 j (Or.inl ⟨by decide, hu⟩) (Or.inl ⟨by decide, hjk⟩) (Or.inl (by decide))
        have hd3 := hdisj_e 1 u 3 j (Or.inl ⟨by decide, hu⟩) (Or.inl ⟨by decide, hjk⟩) (Or.inl (by decide))
        have hd2 := hdisj_e 1 u 2 j (Or.inl ⟨by decide, hu⟩) (Or.inl ⟨by decide, hjk⟩) (Or.inl (by decide))
        exact (getS_congr fun l hl => by
          rw [pe_rdW_of_mem_eq (s1 := ej) (s2 := wc3) (by simp [hmej]),
              hmemwc3 _ (by omega) (hd0.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))), pe_rdW_of_mem_eq (s1 := x8) (s2 := wc2) (by simp [hmx8_wc2]),
              hmemwc2 _ (by omega) (hd3.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))), pe_rdW_of_mem_eq (s1 := v11) (s2 := wc1) (by simp [hmv11_wc1]),
              hmemwc1 _ (by omega) (hd2.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))), pe_rdW_of_mem_eq (s1 := w11) (s2 := br) (by simp [hmw11_br]),
              pe_rdW_of_mem_eq (s1 := br) (s2 := cmp) (by simp [hmbr])]).trans (hpres_e_cmp 1 u (Or.inl ⟨by decide, hu⟩)),
      fun u hu hne => by
        have hge := eAddr_ge eBase k L 3 u; have hle := eAddr_le_end (eBase := eBase) (L := L) (bank := 3) (Or.inl ⟨by decide, hu⟩)
        have hd0 := hdisj_e 3 u 0 j (Or.inl ⟨by decide, hu⟩) (Or.inl ⟨by decide, hjk⟩) (Or.inl (by decide))
        have hd3 := hdisj_e 3 u 3 j (Or.inl ⟨by decide, hu⟩) (Or.inl ⟨by decide, hjk⟩) (Or.inr hne)
        have hd2 := hdisj_e 3 u 2 j (Or.inl ⟨by decide, hu⟩) (Or.inl ⟨by decide, hjk⟩) (Or.inl (by decide))
        exact (getS_congr fun l hl => by
          rw [pe_rdW_of_mem_eq (s1 := ej) (s2 := wc3) (by simp [hmej]),
              hmemwc3 _ (by omega) (hd0.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))), pe_rdW_of_mem_eq (s1 := x8) (s2 := wc2) (by simp [hmx8_wc2]),
              hmemwc2 _ (by omega) (hd3.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))), pe_rdW_of_mem_eq (s1 := v11) (s2 := wc1) (by simp [hmv11_wc1]),
              hmemwc1 _ (by omega) (hd2.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))), pe_rdW_of_mem_eq (s1 := w11) (s2 := br) (by simp [hmw11_br]),
              pe_rdW_of_mem_eq (s1 := br) (s2 := cmp) (by simp [hmbr])]).trans (hpres_e_cmp 3 u (Or.inl ⟨by decide, hu⟩)),
      fun u hu => by
        have hidx : (4 < 5 ∧ u < k) ∨ (4 = 4 ∧ u = k) := by omega
        have hge := eAddr_ge eBase k L 4 u; have hle := eAddr_le_end (eBase := eBase) (L := L) hidx
        have hd0 := hdisj_e 4 u 0 j hidx (Or.inl ⟨by decide, hjk⟩) (Or.inl (by decide))
        have hd3 := hdisj_e 4 u 3 j hidx (Or.inl ⟨by decide, hjk⟩) (Or.inl (by decide))
        have hd2 := hdisj_e 4 u 2 j hidx (Or.inl ⟨by decide, hjk⟩) (Or.inl (by decide))
        exact (getS_congr fun l hl => by
          rw [pe_rdW_of_mem_eq (s1 := ej) (s2 := wc3) (by simp [hmej]),
              hmemwc3 _ (by omega) (hd0.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))), pe_rdW_of_mem_eq (s1 := x8) (s2 := wc2) (by simp [hmx8_wc2]),
              hmemwc2 _ (by omega) (hd3.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))), pe_rdW_of_mem_eq (s1 := v11) (s2 := wc1) (by simp [hmv11_wc1]),
              hmemwc1 _ (by omega) (hd2.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))), pe_rdW_of_mem_eq (s1 := w11) (s2 := br) (by simp [hmw11_br]),
              pe_rdW_of_mem_eq (s1 := br) (s2 := cmp) (by simp [hmbr])]).trans (hpres_e_cmp 4 u hidx),
      getS_congr fun l hl => by
        rw [pe_rdW_of_mem_eq hmej,
            hmemwc3 _ (by omega) (ctx.he_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
            pe_rdW_of_mem_eq hmx8_wc2,
            hmemwc2 _ (by omega) (ctx.he_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
            pe_rdW_of_mem_eq hmv11_wc1,
            hmemwc1 _ (by omega) (ctx.he_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
            pe_rdW_of_mem_eq hmw11_br, pe_rdW_of_mem_eq hmbr]
        exact hcmps_s _ (by omega) (not_tmpMod_best (by omega) (by omega)),
      by rw [pe_rdW_of_mem_eq (s1 := ej) (s2 := wc3) (by simp [hmej]),
             hmemwc3.rdW_eq (by omega) (ctx.he_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
             pe_rdW_of_mem_eq (s1 := x8) (s2 := wc2) (by simp [hmx8_wc2]), h408_wc2],
      fun hlt => (by omega : False).elim,
      fun _ => ⟨hpcej,
        by rw [show peReadE ej eBase k L 2 j = peReadE wc1 eBase k L 2 j from getS_congr fun l hl => by
                 have hd1 := hdisj_e 2 j 0 j (Or.inl ⟨by decide, hjk⟩) (Or.inl ⟨by decide, hjk⟩) (Or.inl (by decide))
                 have hd2 := hdisj_e 2 j 3 j (Or.inl ⟨by decide, hjk⟩) (Or.inl ⟨by decide, hjk⟩) (Or.inl (by decide))
                 rw [pe_rdW_of_mem_eq (s1 := ej) (s2 := wc3) (by simp [hmej]),
                     hmemwc3 _ (by omega) (hd1.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))),
                     pe_rdW_of_mem_eq (s1 := x8) (s2 := wc2) (by simp [hmx8_wc2]),
                     hmemwc2 _ (by omega) (hd2.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))),
                     pe_rdW_of_mem_eq (s1 := v11) (s2 := wc1) (by simp [hmv11_wc1])], hlo_wc1],
        by rw [show peReadE ej eBase k L 3 j = peReadE wc2 eBase k L 3 j from getS_congr fun l hl => by
                 have hd1 := hdisj_e 3 j 0 j (Or.inl ⟨by decide, hjk⟩) (Or.inl ⟨by decide, hjk⟩) (Or.inl (by decide))
                 rw [pe_rdW_of_mem_eq (s1 := ej) (s2 := wc3) (by simp [hmej]),
                     hmemwc3 _ (by omega) (hd1.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))),
                     pe_rdW_of_mem_eq (s1 := x8) (s2 := wc2) (by simp [hmx8_wc2])], hhi_wc2],
        by rw [show peReadE ej eBase k L 0 j = peReadE wc3 eBase k L 0 j from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmej]]
           exact hSwc3.trans ((getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmx8_wc2]).trans hlo45_wc2)⟩⟩


end HermiteSVP.Gen
