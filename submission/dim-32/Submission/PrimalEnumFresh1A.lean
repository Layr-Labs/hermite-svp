import Submission.PrimalEnumCore

set_option autoImplicit false

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Cycle/step upper bound for `pe_fresh_part1` prefix (`1286..1340`, up to `BGE x0 x10`). -/
def cPeFresh1Prefix (L : Nat) : Nat :=
  70 + (120 + 64 * L + L * (13 + 21 * L)) +
    (180 + 180 * L + 128 * L * (76 + 40 * L)) +
    (4 + 10 * L) + (4 + 15 * L) + (14 + 10 * L)

set_option maxHeartbeats 800000 in
/-- Prefix of `pe_fresh_part1` (`1286..1340`): computes `tb[33] = d_{j+1} * best`,
`tb[24] = f`, and compares `f` against `0` in `x10`. Compiles in parallel with `EnumCommon`. -/
theorem pe_fresh_part1_to_cmp {regions : MemoryRegions} {bBase mBase eBase k L sb tb a c j : Nat}
    {B : Fin k → Fin k → Int} {best pjp1 : Int}
    (ctx : PrimalEnumCtx regions bBase mBase eBase k L sb tb a c B)
    (hj_lo : a ≤ j) (hj_hi : j < c)
    (hbest_pos : 0 < best)
    (hfit_f_mul : |bD (gramMat B) (j + 1) * best| < (2 ^ (64 * (2 * L) - 1) : Int) - 1)
    (hfit_qf : (bD (gramMat B) (j + 1) * best + bD (gramMat B) a - 1) / bD (gramMat B) a < (2 ^ (64 * L - 1) : Int))
    (hfit_f : |(bD (gramMat B) (j + 1) * best + bD (gramMat B) a - 1) / bD (gramMat B) a - pjp1| < (2 ^ (64 * L - 1) : Int))
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1286))
    (hinv : PrimalEnumInv ctx s)
    (h408 : rdW s (sb + 408) = BitVec.ofNat 64 j)
    (hbest : getS s (tb + 16 * (8 * L)) L = best)
    (hpjp1 : peReadE s eBase k L 4 (j + 1) = pjp1)
    (hzero : getS s (tb + 28 * (8 * L)) L = 0) :
    let f : Int := (bD (gramMat B) (j + 1) * best + bD (gramMat B) a - 1) / bD (gramMat B) a - pjp1
    ∃ cmp : State,
      GuardedRunsLe regions s cmp (cPeFresh1Prefix L) (cPeFresh1Prefix L) ∧
      cmp.pc = BitVec.ofNat 64 (4096 + 4 * 1340) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → cmp.getReg r = s.getReg r) ∧
      MemExcept s cmp (PrimalEnumTmpMod L sb tb) ∧
      (∀ bank idx, ((bank < 5 ∧ idx < k) ∨ (bank = 4 ∧ idx = k)) →
        peReadE cmp eBase k L bank idx = peReadE s eBase k L bank idx) ∧
      rdW cmp (sb + 408) = BitVec.ofNat 64 j ∧
      getS cmp (tb + 24 * (8 * L)) L = f ∧
      getS cmp (tb + 33 * (8 * L)) (2 * L) = bD (gramMat B) (j + 1) * best ∧
      cmp.getReg .x10 = (if f < 0 then BitVec.ofInt 64 (-1) else if f = 0 then 0#64 else 1#64) := by
  intro f
  have hjk : j < k := lt_of_lt_of_le hj_hi ctx.hck
  have hjp1_le_k : j + 1 ≤ k := by omega
  have hL30 := ctx.hL30; have hk33 := ctx.hk33; have hdet := ctx.hdet
  have hh_lt := ctx.hhdr.lt_pow64
  have htb_lt : tb + 47 * (8 * L) ≤ 2 ^ 64 := by have := ctx.htb.lt_pow64; nlinarith only [this]
  have hm_lt : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by have := ctx.hm.lt_pow64; nlinarith only [this]
  have he_lt : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by have := ctx.he.lt_pow64; nlinarith only [this]
  have h21 := hinv.2.2.2.2.1; have h22 := hinv.2.2.2.2.2.1
  have h23 := hinv.2.2.2.2.2.2.1; have h24 := hinv.2.2.2.2.2.2.2.1
  have h8 := hinv.1; have h9 := hinv.2.1; have h18 := hinv.2.2.1
  have h312 := hinv.2.2.2.2.2.2.2.2.2.2.1
  have htone := hinv.2.2.2.2.2.2.2.2.2.2.2.1
  have hM := hinv.2.2.2.2.2.2.2.2.2.2.2.2
  have h408r := ctx.hhdr.slot (off := 51) (by decide)
  have h424w := ctx.hhdr.slot (off := 53) (by decide)
  have h312r := ctx.hhdr.slot (off := 39) (by decide)
  have hda_pos : 0 < bD (gramMat B) a := bD_gram_pos B hdet (by omega)
  have hdj_pos : 0 < bD (gramMat B) j := bD_gram_pos B hdet (by omega)
  have hdjp1_pos : 0 < bD (gramMat B) (j + 1) := bD_gram_pos B hdet (by omega)
  let drefAddr := if a = 0 then tb + 30 * (8 * L) else triAddr mBase L (a - 1) (a - 1)
  have h_dref_buf : BufOk regions drefAddr L false := by
    dsimp only [drefAddr]; split_ifs with ha0
    · exact ctx.h_tone
    · exact triAddr_buf ctx.hm (by omega) le_rfl
  have h_dref_val : getS s drefAddr L = bD (gramMat B) a := by
    dsimp only [drefAddr]; split_ifs with ha0
    · subst ha0; rw [htone, bD_zero]
    · rw [hM (a - 1) (a - 1) (by omega) le_rfl, minorB_diag (gramMat B) (by omega), show a - 1 + 1 = a by omega]
  have h_dref_tb_hi : drefAddr + 8 * L ≤ tb + 6 * (8 * L) ∨ tb + 6 * (8 * L) + 8 * (L + 1) ≤ drefAddr := by
    dsimp only [drefAddr]; split_ifs
    · exact Or.inr (by omega)
    · have hle := triAddr_le_end (mBase := mBase) (L := L) (show a - 1 < k by omega) le_rfl
      have hge := triAddr_ge mBase L (a - 1) (a - 1)
      exact ctx.hm_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
  have h_dref_tb_sc : tb + 11 * (8 * L) + 16 * L ≤ drefAddr ∨ drefAddr + 8 * L ≤ tb + 11 * (8 * L) := by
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
  have h_dref_t4 : tb + 4 * (8 * L) + 16 * L ≤ drefAddr ∨ drefAddr + 8 * L ≤ tb + 4 * (8 * L) := by
    dsimp only [drefAddr]; split_ifs
    · exact Or.inl (by omega)
    · have hle := triAddr_le_end (mBase := mBase) (L := L) (show a - 1 < k by omega) le_rfl
      have hge := triAddr_ge mBase L (a - 1) (a - 1)
      exact ctx.hm_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))
  have h_dref_t33 : tb + 33 * (8 * L) + 16 * L ≤ drefAddr ∨ drefAddr + 8 * L ≤ tb + 33 * (8 * L) := by
    dsimp only [drefAddr]; split_ifs
    · exact Or.inr (by omega)
    · have hle := triAddr_le_end (mBase := mBase) (L := L) (show a - 1 < k by omega) le_rfl
      have hge := triAddr_ge mBase L (a - 1) (a - 1)
      exact ctx.hm_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))
  -- 1286..1300: tb[33] := M[j][j] * T_BEST(16)
  have htri_j_le := triAddr_le_end (mBase := mBase) (L := L) hjk le_rfl
  have htri_j_ge := triAddr_ge mBase L j j
  obtain ⟨m1, rm1, hpcm1, hmm1, hx5_m1, hrm1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1286) (addr := sb + 408) (by omega) hpc dec_1286 (by rw [h21, show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
  obtain ⟨m2, rm2, hpcm2, hmm2, hx28_m2, hrm2⟩ := step_alu_ex (regions := regions) (s := m1) (idx := 1287) (rd := .x28) (val := BitVec.ofNat 64 j + 1#64) (by omega) hpcm1 dec_1287 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_m1, h408]; rfl) (by decide)
  obtain ⟨m3, rm3, hpcm3, hmm3, hx28_m3, hrm3⟩ := step_alu_ex (regions := regions) (s := m2) (idx := 1288) (rd := .x28) (val := BitVec.ofNat 64 j * (BitVec.ofNat 64 j + 1#64)) (by omega) hpcm2 dec_1288 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm2 .x5 (by decide)).trans (hx5_m1.trans h408), hx28_m2]) (by decide)
  obtain ⟨m4, rm4, hpcm4, hmm4, hx28_m4, hrm4⟩ := step_alu_ex (regions := regions) (s := m3) (idx := 1289) (rd := .x28) (val := BitVec.ofNat 64 (j * (j + 1) / 2)) (by omega) hpcm3 dec_1289 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m3]; rw [show BitVec.toNat (1 : BitVec 6) = 1 by decide]; congr 2; exact pe_bv64_tri_idx (m := j) (by omega)) (by decide)
  obtain ⟨m5, rm5, hpcm5, hmm5, hx28_m5, hrm5⟩ := step_alu_ex (regions := regions) (s := m4) (idx := 1290) (rd := .x28) (val := BitVec.ofNat 64 (j * (j + 1) / 2) + BitVec.ofNat 64 j) (by omega) hpcm4 dec_1290 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m4, (hrm4 .x5 (by decide)).trans ((hrm3 .x5 (by decide)).trans ((hrm2 .x5 (by decide)).trans (hx5_m1.trans h408)))]) (by decide)
  obtain ⟨m6, rm6, hpcm6, hmm6, hx28_m6, hrm6⟩ := step_alu_ex (regions := regions) (s := m5) (idx := 1291) (rd := .x28) (val := (BitVec.ofNat 64 (j * (j + 1) / 2) + BitVec.ofNat 64 j) * BitVec.ofNat 64 (8 * L)) (by omega) hpcm5 dec_1291 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m5, (hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans h18))))]) (by decide)
  obtain ⟨m7, rm7, hpcm7, hmm7, hx12_m7, hrm7⟩ := step_alu_ex (regions := regions) (s := m6) (idx := 1292) (rd := .x12) (val := BitVec.ofNat 64 (triAddr mBase L j j)) (by omega) hpcm6 dec_1292 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm6 .x24 (by decide)).trans ((hrm5 .x24 (by decide)).trans ((hrm4 .x24 (by decide)).trans ((hrm3 .x24 (by decide)).trans ((hrm2 .x24 (by decide)).trans ((hrm1 .x24 (by decide)).trans h24))))), hx28_m6, pe_bv64_tri_addr (by unfold triAddr triIdx at htri_j_le; omega)]) (by decide)
  obtain ⟨m8, rm8, hpcm8, hmm8, hx10_m8, hrm8⟩ := step_alu_ex (regions := regions) (s := m7) (idx := 1293) (rd := .x10) (val := BitVec.ofNat 64 33) (by omega) hpcm7 dec_1293 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨m9, rm9, hpcm9, hmm9, hx10_m9, hrm9⟩ := step_alu_ex (regions := regions) (s := m8) (idx := 1294) (rd := .x10) (val := BitVec.ofNat 64 33 * BitVec.ofNat 64 (8 * L)) (by omega) hpcm8 dec_1294 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_m8, (hrm8 .x18 (by decide)).trans ((hrm7 .x18 (by decide)).trans ((hrm6 .x18 (by decide)).trans ((hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans h18)))))))]) (by decide)
  obtain ⟨m10, rm10, hpcm10, hmm10, hx10_m10, hrm10⟩ := step_alu_ex (regions := regions) (s := m9) (idx := 1295) (rd := .x10) (val := BitVec.ofNat 64 (tb + 33 * (8 * L))) (by omega) hpcm9 dec_1295 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm9 .x22 (by decide)).trans ((hrm8 .x22 (by decide)).trans ((hrm7 .x22 (by decide)).trans ((hrm6 .x22 (by decide)).trans ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans h22)))))))), hx10_m9, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨m11, rm11, hpcm11, hmm11, hx11_m11, hrm11⟩ := step_alu_ex (regions := regions) (s := m10) (idx := 1296) (rd := .x11) (val := BitVec.ofNat 64 16) (by omega) hpcm10 dec_1296 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨m12, rm12, hpcm12, hmm12, hx11_m12, hrm12⟩ := step_alu_ex (regions := regions) (s := m11) (idx := 1297) (rd := .x11) (val := BitVec.ofNat 64 16 * BitVec.ofNat 64 (8 * L)) (by omega) hpcm11 dec_1297 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_m11, (hrm11 .x18 (by decide)).trans ((hrm10 .x18 (by decide)).trans ((hrm9 .x18 (by decide)).trans ((hrm8 .x18 (by decide)).trans ((hrm7 .x18 (by decide)).trans ((hrm6 .x18 (by decide)).trans ((hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans h18))))))))))]) (by decide)
  obtain ⟨m13, rm13, hpcm13, hmm13, hx11_m13, hrm13⟩ := step_alu_ex (regions := regions) (s := m12) (idx := 1298) (rd := .x11) (val := BitVec.ofNat 64 (tb + 16 * (8 * L))) (by omega) hpcm12 dec_1298 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm12 .x22 (by decide)).trans ((hrm11 .x22 (by decide)).trans ((hrm10 .x22 (by decide)).trans ((hrm9 .x22 (by decide)).trans ((hrm8 .x22 (by decide)).trans ((hrm7 .x22 (by decide)).trans ((hrm6 .x22 (by decide)).trans ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans h22))))))))))), hx11_m12, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨m14, rm14, hpcm14, hmm14, hx13_m14, hrm14⟩ := step_alu_ex (regions := regions) (s := m13) (idx := 1299) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcm13 dec_1299 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm13 .x9 (by decide)).trans ((hrm12 .x9 (by decide)).trans ((hrm11 .x9 (by decide)).trans ((hrm10 .x9 (by decide)).trans ((hrm9 .x9 (by decide)).trans ((hrm8 .x9 (by decide)).trans ((hrm7 .x9 (by decide)).trans ((hrm6 .x9 (by decide)).trans ((hrm5 .x9 (by decide)).trans ((hrm4 .x9 (by decide)).trans ((hrm3 .x9 (by decide)).trans ((hrm2 .x9 (by decide)).trans ((hrm1 .x9 (by decide)).trans h9)))))))))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨m15, rm15, hpcm15, hmm15, hx1_m15, hrm15⟩ := step_jal_ex (regions := regions) (s := m14) (idx := 1300) (target := lbl_bi_mul_s) (by omega) hpcm14 dec_1300 (pc_jal_bwd (off := 2093028) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_s])) (by decide)
  have hmm15_s : m15.mem = s.mem := hmm15.trans (hmm14.trans (hmm13.trans (hmm12.trans (hmm11.trans (hmm10.trans (hmm9.trans (hmm8.trans (hmm7.trans (hmm6.trans (hmm5.trans (hmm4.trans (hmm3.trans (hmm2.trans hmm1)))))))))))))
  have hcs_m15 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m15.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrm15 r h1).trans ((hrm14 r hn.2.2.2.2.1).trans ((hrm13 r hn.2.2.1).trans ((hrm12 r hn.2.2.1).trans ((hrm11 r hn.2.2.1).trans ((hrm10 r hn.2.1).trans ((hrm9 r hn.2.1).trans ((hrm8 r hn.2.1).trans ((hrm7 r hn.2.2.2.1).trans ((hrm6 r hn.2.2.2.2.2).trans ((hrm5 r hn.2.2.2.2.2).trans ((hrm4 r hn.2.2.2.2.2).trans ((hrm3 r hn.2.2.2.2.2).trans ((hrm2 r hn.2.2.2.2.2).trans (hrm1 r hn.1))))))))))))))
  obtain ⟨pm1, rpm1, hpcpm1, hregpm1, hmempm1, hmulpm1⟩ :=
    run_bi_mul_s (pe_slot_buf ctx.htb (slot := 33) (w := 2) (by omega))
      (pe_slot_buf1 ctx.htb (slot := 16) (by omega)).toRead
      (triAddr_buf ctx.hm hjk le_rfl)
      (pe_slot_buf1 ctx.htb (slot := 9) (by omega))
      (pe_slot_buf1 ctx.htb (slot := 10) (by omega))
      ctx.hhdr.toHdrOk (by omega) (by omega) (by omega)
      (Or.inr (by omega)) (Or.inl (by omega))
      (ctx.hm_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
      (ctx.hm_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.hm_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      hpcm15 hx1_m15
      ((hrm15 .x10 (by decide)).trans ((hrm14 .x10 (by decide)).trans ((hrm13 .x10 (by decide)).trans ((hrm12 .x10 (by decide)).trans ((hrm11 .x10 (by decide)).trans hx10_m10)))))
      ((hrm15 .x11 (by decide)).trans ((hrm14 .x11 (by decide)).trans hx11_m13))
      ((hrm15 .x12 (by decide)).trans ((hrm14 .x12 (by decide)).trans ((hrm13 .x12 (by decide)).trans ((hrm12 .x12 (by decide)).trans ((hrm11 .x12 (by decide)).trans ((hrm10 .x12 (by decide)).trans ((hrm9 .x12 (by decide)).trans ((hrm8 .x12 (by decide)).trans hx12_m7))))))))
      ((hrm15 .x13 (by decide)).trans hx13_m14)
      ((hcs_m15 .x18 (by simp [IsCalleeSaved]) (by decide)).trans h18)
      ((hcs_m15 .x21 (by simp [IsCalleeSaved]) (by decide)).trans h21)
      ((hcs_m15 .x22 (by simp [IsCalleeSaved]) (by decide)).trans h22)
  have hcs_pm1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → pm1.getReg r = s.getReg r := fun r hr h1 => (hregpm1 r hr).trans (hcs_m15 r hr h1)
  have hmem_pm1_s : MemExcept s pm1 (PrimalEnumTmpMod L sb tb) :=
    (MemExcept.of_mem_eq hmm15_s _).trans (hmempm1.mono fun _ ha => pe_muls_tmpMod ctx.htb_hdr (Or.inr (Or.inr ⟨by omega, by omega⟩)) ha)
  have hinv_pm1 := peInv_preserve_tmp ctx hinv hcs_pm1 hmem_pm1_s
  have h33_val : getS pm1 (tb + 33 * (8 * L)) (2 * L) = bD (gramMat B) (j + 1) * best := by
    rw [hmulpm1, show getS m15 (tb + 16 * (8 * L)) L = best from (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmm15_s]).trans hbest,
        show getS m15 (triAddr mBase L j j) L = bD (gramMat B) (j + 1) from (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmm15_s]).trans ((hM j j hjk le_rfl).trans (minorB_diag (gramMat B) hjk))]
    ring
  -- 1301..1308: tb[4] := cdiv_pos(tb[33], d_a, L)
  obtain ⟨c1, rc1, hpcc1, hmc1, hx10_c1, hrc1⟩ := step_alu_ex (regions := regions) (s := pm1) (idx := 1301) (rd := .x10) (val := BitVec.ofNat 64 4) (by omega) hpcpm1 dec_1301 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx10_c2, hrc2⟩ := step_alu_ex (regions := regions) (s := c1) (idx := 1302) (rd := .x10) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 (8 * L)) (by omega) hpcc1 dec_1302 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_c1, (hrc1 .x18 (by decide)).trans hinv_pm1.2.2.1]) (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx10_c3, hrc3⟩ := step_alu_ex (regions := regions) (s := c2) (idx := 1303) (rd := .x10) (val := BitVec.ofNat 64 (tb + 4 * (8 * L))) (by omega) hpcc2 dec_1303 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans hinv_pm1.2.2.2.2.2.1), hx10_c2, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx11_c4, hrc4⟩ := step_alu_ex (regions := regions) (s := c3) (idx := 1304) (rd := .x11) (val := BitVec.ofNat 64 33) (by omega) hpcc3 dec_1304 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨c5, rc5, hpcc5, hmc5, hx11_c5, hrc5⟩ := step_alu_ex (regions := regions) (s := c4) (idx := 1305) (rd := .x11) (val := BitVec.ofNat 64 33 * BitVec.ofNat 64 (8 * L)) (by omega) hpcc4 dec_1305 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_c4, (hrc4 .x18 (by decide)).trans ((hrc3 .x18 (by decide)).trans ((hrc2 .x18 (by decide)).trans ((hrc1 .x18 (by decide)).trans hinv_pm1.2.2.1)))]) (by decide)
  obtain ⟨c6, rc6, hpcc6, hmc6, hx11_c6, hrc6⟩ := step_alu_ex (regions := regions) (s := c5) (idx := 1306) (rd := .x11) (val := BitVec.ofNat 64 (tb + 33 * (8 * L))) (by omega) hpcc5 dec_1306 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc5 .x22 (by decide)).trans ((hrc4 .x22 (by decide)).trans ((hrc3 .x22 (by decide)).trans ((hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans hinv_pm1.2.2.2.2.2.1)))), hx11_c5, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨c7, rc7, hpcc7, hmc7, hx12_c7, hrc7⟩ := step_ld_ex (regions := regions) (s := c6) (idx := 1307) (addr := sb + 312) (by omega) hpcc6 dec_1307 (by rw [(hrc6 .x21 (by decide)).trans ((hrc5 .x21 (by decide)).trans ((hrc4 .x21 (by decide)).trans ((hrc3 .x21 (by decide)).trans ((hrc2 .x21 (by decide)).trans ((hrc1 .x21 (by decide)).trans hinv_pm1.2.2.2.2.1))))), show (312 : BitVec 12) = BitVec.ofNat 12 312 from rfl, bv64_add_sext12_nat (off := 312) (by decide)]) h312r.1 h312r.2.1 h312r.2.2.2 (by decide)
  obtain ⟨c8, rc8, hpcc8, hmc8, hx1_c8, hrc8⟩ := step_jal_ex (regions := regions) (s := c7) (idx := 1308) (target := lbl_bi_cdiv_pos) (by omega) hpcc7 dec_1308 (pc_jal_bwd (off := 2093820) (by decide) (by decide) (by omega) (by simp [lbl_bi_cdiv_pos])) (by decide)
  have hmc8_pm1 : c8.mem = pm1.mem := hmc8.trans (hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1))))))
  have h_dref_c8 : getS c8 drefAddr L = bD (gramMat B) a := by
    rw [show getS c8 drefAddr L = getS pm1 drefAddr L from getS_congr (fun _ _ => by simp [rdW, MachineState.getMem, hmc8_pm1])]
    dsimp only [drefAddr]; split_ifs with ha0
    · subst ha0; rw [hinv_pm1.2.2.2.2.2.2.2.2.2.2.2.1, bD_zero]
    · rw [hinv_pm1.2.2.2.2.2.2.2.2.2.2.2.2 (a - 1) (a - 1) (by omega) le_rfl, minorB_diag (gramMat B) (by omega), show a - 1 + 1 = a by omega]
  have h33_c8 : getS c8 (tb + 33 * (8 * L)) (2 * L) = bD (gramMat B) (j + 1) * best :=
    (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmc8_pm1]).trans h33_val
  obtain ⟨cd, rcd, hpccd, hregcd, hmemcd, hcd_lo, hcd_hi⟩ :=
    run_bi_cdiv_pos (pe_slot_buf ctx.htb (slot := 4) (w := 2) (by omega))
      (pe_slot_buf ctx.htb (slot := 33) (w := 2) (by omega)).toRead h_dref_buf
      (pe_slot_buf ctx.htb (slot := 6) (w := 2) (by omega) |>.sub (off := 0) (n := L + 1) (by omega) |> fun h => by simpa using h)
      (pe_slot_buf ctx.htb (slot := 11) (w := 2) (by omega))
      ctx.hhdr.toHdrOk (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega)) h_dref_t4
      (Or.inl (by omega)) h_dref_tb_hi.symm
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) h_dref_tb_sc
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      h_dref_hdr
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (by rw [h_dref_c8]; exact hda_pos)
      (by rw [h33_c8]; have := abs_lt.mp hfit_f_mul; omega)
      (by rw [h33_c8]; have := abs_lt.mp hfit_f_mul; omega)
      hpcc8 hx1_c8
      ((hrc8 .x10 (by decide)).trans ((hrc7 .x10 (by decide)).trans ((hrc6 .x10 (by decide)).trans ((hrc5 .x10 (by decide)).trans ((hrc4 .x10 (by decide)).trans hx10_c3)))))
      ((hrc8 .x11 (by decide)).trans ((hrc7 .x11 (by decide)).trans hx11_c6))
      ((hrc8 .x12 (by decide)).trans hx12_c7 |>.trans (by rw [pe_rdW_of_mem_eq (s1 := c6) (s2 := pm1) (by simp [hmc6, hmc5, hmc4, hmc3, hmc2, hmc1])]; simpa [drefAddr] using hinv_pm1.2.2.2.2.2.2.2.2.2.2.1))
      ((hrc8 .x9 (by decide)).trans ((hrc7 .x9 (by decide)).trans ((hrc6 .x9 (by decide)).trans ((hrc5 .x9 (by decide)).trans ((hrc4 .x9 (by decide)).trans ((hrc3 .x9 (by decide)).trans ((hrc2 .x9 (by decide)).trans ((hrc1 .x9 (by decide)).trans hinv_pm1.2.1))))))))
      ((hrc8 .x18 (by decide)).trans ((hrc7 .x18 (by decide)).trans ((hrc6 .x18 (by decide)).trans ((hrc5 .x18 (by decide)).trans ((hrc4 .x18 (by decide)).trans ((hrc3 .x18 (by decide)).trans ((hrc2 .x18 (by decide)).trans ((hrc1 .x18 (by decide)).trans hinv_pm1.2.2.1))))))))
      ((hrc8 .x21 (by decide)).trans ((hrc7 .x21 (by decide)).trans ((hrc6 .x21 (by decide)).trans ((hrc5 .x21 (by decide)).trans ((hrc4 .x21 (by decide)).trans ((hrc3 .x21 (by decide)).trans ((hrc2 .x21 (by decide)).trans ((hrc1 .x21 (by decide)).trans hinv_pm1.2.2.2.2.1))))))))
      ((hrc8 .x22 (by decide)).trans ((hrc7 .x22 (by decide)).trans ((hrc6 .x22 (by decide)).trans ((hrc5 .x22 (by decide)).trans ((hrc4 .x22 (by decide)).trans ((hrc3 .x22 (by decide)).trans ((hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans hinv_pm1.2.2.2.2.2.1))))))))
  have hcs_cd : ∀ r, IsCalleeSaved r → r ≠ .x1 → cd.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregcd r hr).trans ((hrc8 r h1).trans ((hrc7 r hn.2.2).trans ((hrc6 r hn.2.1).trans ((hrc5 r hn.2.1).trans ((hrc4 r hn.2.1).trans ((hrc3 r hn.1).trans ((hrc2 r hn.1).trans ((hrc1 r hn.1).trans (hcs_pm1 r hr h1)))))))))
  have hmem_cd_s : MemExcept s cd (PrimalEnumTmpMod L sb tb) :=
    hmem_pm1_s.trans ((MemExcept.of_mem_eq hmc8_pm1 _).trans (hmemcd.mono fun _ ha => pe_cdivMod_tmpMod (by omega) ctx.htb_hdr ha))
  have hinv_cd := peInv_preserve_tmp ctx hinv hcs_cd hmem_cd_s
  let qf : Int := (bD (gramMat B) (j + 1) * best + bD (gramMat B) a - 1) / bD (gramMat B) a
  have hq_cd_2L : getS cd (tb + 4 * (8 * L)) (2 * L) = qf := by
    rw [h33_c8, h_dref_c8] at hcd_lo hcd_hi
    exact pe_cdiv_unique hda_pos hcd_lo hcd_hi
  have hqf_pos : 0 < qf := by
    have hpos : 0 < bD (gramMat B) (j + 1) * best := mul_pos hdjp1_pos hbest_pos
    have hmod := Int.mul_ediv_add_emod (bD (gramMat B) (j + 1) * best + bD (gramMat B) a - 1) (bD (gramMat B) a)
    have hr1 := Int.emod_lt_of_pos (bD (gramMat B) (j + 1) * best + bD (gramMat B) a - 1) hda_pos
    dsimp only [qf]; nlinarith only [hpos, hmod, hr1, hda_pos]
  have hqf_fit : qf < (2 ^ (64 * L - 1) : Int) := hfit_qf
  have hq_cd_L : getS cd (tb + 4 * (8 * L)) L = qf :=
    (pe_getS_trunc_eq (by omega) (by rw [hq_cd_2L]; omega) (by rw [hq_cd_2L]; omega)).trans hq_cd_2L
  -- 1309..1316: tb[35] := tb[4] (L)
  obtain ⟨cp1, rcp1, hpccp1, hmcp1, hx10_cp1, hrcp1⟩ := step_alu_ex (regions := regions) (s := cd) (idx := 1309) (rd := .x10) (val := BitVec.ofNat 64 35) (by omega) hpccd dec_1309 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨cp2, rcp2, hpccp2, hmcp2, hx10_cp2, hrcp2⟩ := step_alu_ex (regions := regions) (s := cp1) (idx := 1310) (rd := .x10) (val := BitVec.ofNat 64 35 * BitVec.ofNat 64 (8 * L)) (by omega) hpccp1 dec_1310 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_cp1, (hrcp1 .x18 (by decide)).trans hinv_cd.2.2.1]) (by decide)
  obtain ⟨cp3, rcp3, hpccp3, hmcp3, hx10_cp3, hrcp3⟩ := step_alu_ex (regions := regions) (s := cp2) (idx := 1311) (rd := .x10) (val := BitVec.ofNat 64 (tb + 35 * (8 * L))) (by omega) hpccp2 dec_1311 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrcp2 .x22 (by decide)).trans ((hrcp1 .x22 (by decide)).trans hinv_cd.2.2.2.2.2.1), hx10_cp2, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨cp4, rcp4, hpccp4, hmcp4, hx11_cp4, hrcp4⟩ := step_alu_ex (regions := regions) (s := cp3) (idx := 1312) (rd := .x11) (val := BitVec.ofNat 64 4) (by omega) hpccp3 dec_1312 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨cp5, rcp5, hpccp5, hmcp5, hx11_cp5, hrcp5⟩ := step_alu_ex (regions := regions) (s := cp4) (idx := 1313) (rd := .x11) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 (8 * L)) (by omega) hpccp4 dec_1313 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_cp4, (hrcp4 .x18 (by decide)).trans ((hrcp3 .x18 (by decide)).trans ((hrcp2 .x18 (by decide)).trans ((hrcp1 .x18 (by decide)).trans hinv_cd.2.2.1)))]) (by decide)
  obtain ⟨cp6, rcp6, hpccp6, hmcp6, hx11_cp6, hrcp6⟩ := step_alu_ex (regions := regions) (s := cp5) (idx := 1314) (rd := .x11) (val := BitVec.ofNat 64 (tb + 4 * (8 * L))) (by omega) hpccp5 dec_1314 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrcp5 .x22 (by decide)).trans ((hrcp4 .x22 (by decide)).trans ((hrcp3 .x22 (by decide)).trans ((hrcp2 .x22 (by decide)).trans ((hrcp1 .x22 (by decide)).trans hinv_cd.2.2.2.2.2.1)))), hx11_cp5, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨cp7, rcp7, hpccp7, hmcp7, hx12_cp7, hrcp7⟩ := step_alu_ex (regions := regions) (s := cp6) (idx := 1315) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpccp6 dec_1315 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrcp6 .x9 (by decide)).trans ((hrcp5 .x9 (by decide)).trans ((hrcp4 .x9 (by decide)).trans ((hrcp3 .x9 (by decide)).trans ((hrcp2 .x9 (by decide)).trans ((hrcp1 .x9 (by decide)).trans hinv_cd.2.1))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨cp8, rcp8, hpccp8, hmcp8, hx1_cp8, hrcp8⟩ := step_jal_ex (regions := regions) (s := cp7) (idx := 1316) (target := lbl_bi_copy) (by omega) hpccp7 dec_1316 (pc_jal_bwd (off := 2092284) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hmcp8_cd : cp8.mem = cd.mem := hmcp8.trans (hmcp7.trans (hmcp6.trans (hmcp5.trans (hmcp4.trans (hmcp3.trans (hmcp2.trans hmcp1))))))
  obtain ⟨cp, rcp, hpccp, hregcp, hmemcp, _, hScp⟩ :=
    run_bi_copy (pe_slot_buf1 ctx.htb (slot := 35) (by omega))
      (pe_slot_buf1 ctx.htb (slot := 4) (by omega)).toRead (Or.inr (Or.inr (by omega))) (by omega) (by omega)
      hpccp8 hx1_cp8
      ((hrcp8 .x10 (by decide)).trans ((hrcp7 .x10 (by decide)).trans ((hrcp6 .x10 (by decide)).trans ((hrcp5 .x10 (by decide)).trans ((hrcp4 .x10 (by decide)).trans hx10_cp3)))))
      ((hrcp8 .x11 (by decide)).trans ((hrcp7 .x11 (by decide)).trans hx11_cp6))
      ((hrcp8 .x12 (by decide)).trans hx12_cp7)
  have h35_cp : getS cp (tb + 35 * (8 * L)) L = qf :=
    hScp.trans ((getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmcp8_cd]).trans hq_cd_L)
  have hcs_cp : ∀ r, IsCalleeSaved r → r ≠ .x1 → cp.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregcp r hn.1).trans ((hrcp8 r h1).trans ((hrcp7 r hn.2.2.2).trans ((hrcp6 r hn.2.2.1).trans ((hrcp5 r hn.2.2.1).trans ((hrcp4 r hn.2.2.1).trans ((hrcp3 r hn.2.1).trans ((hrcp2 r hn.2.1).trans ((hrcp1 r hn.2.1).trans (hcs_cd r hr h1)))))))))
  have hmem_cp_s : MemExcept s cp (PrimalEnumTmpMod L sb tb) :=
    hmem_cd_s.trans ((MemExcept.of_mem_eq hmcp8_cd _).trans (MemExcept.of_memOnlyIn hmemcp fun _ h1 h2 => pe_tb_tmpMod33 ctx.htb_hdr (by omega) (by omega)))
  have hinv_cp := peInv_preserve_tmp ctx hinv hcs_cp hmem_cp_s
  -- 1317..1331: tb[24] := tb[35] - P[j+1]
  have hp_idx : (4 < 5 ∧ j + 1 < k) ∨ (4 = 4 ∧ j + 1 = k) := by omega
  have hp_ge := eAddr_ge eBase k L 4 (j + 1)
  have hp_le := eAddr_le_end (eBase := eBase) (L := L) hp_idx
  have h408_cp : rdW cp (sb + 408) = BitVec.ofNat 64 j := by
    rw [hmemcp.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
        pe_rdW_of_mem_eq (s1 := cp8) (s2 := cd) (by simp [hmcp8_cd]),
        hmemcd (sb + 408) (by omega) (by rintro (h|h|h|h|h|h) <;> [exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); (have ⟨_, _⟩ := pe_sdivHdr_bounds h; omega); omega; omega; exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega)]),
        pe_rdW_of_mem_eq (s1 := c8) (s2 := pm1) (by simp [hmc8_pm1]),
        hmempm1 (sb + 408) (by omega) (by rintro (h|h|h) <;> [exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); (have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega); exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega)]),
        pe_rdW_of_mem_eq (s1 := m15) (s2 := s) (by simp [hmm15_s]), h408]
  obtain ⟨u1, ru1, hpcu1, hmu1, hx5_u1, hru1⟩ := step_ld_ex (regions := regions) (s := cp) (idx := 1317) (addr := sb + 408) (by omega) hpccp dec_1317 (by rw [hinv_cp.2.2.2.2.1, show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
  obtain ⟨u2, ru2, hpcu2, hmu2, hx5_u2, hru2⟩ := step_alu_ex (regions := regions) (s := u1) (idx := 1318) (rd := .x5) (val := BitVec.ofNat 64 (j + 1)) (by omega) hpcu1 dec_1318 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_u1, h408_cp, bv64_add_one (by omega)]) (by decide)
  obtain ⟨u3, ru3, hpcu3, hmu3, hx28_u3, hru3⟩ := step_alu_ex (regions := regions) (s := u2) (idx := 1319) (rd := .x28) (val := 4#64) (by omega) hpcu2 dec_1319 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨u4, ru4, hpcu4, hmu4, hx28_u4, hru4⟩ := step_alu_ex (regions := regions) (s := u3) (idx := 1320) (rd := .x28) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 k) (by omega) hpcu3 dec_1320 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_u3, (hru3 .x8 (by decide)).trans ((hru2 .x8 (by decide)).trans ((hru1 .x8 (by decide)).trans hinv_cp.1))]) (by decide)
  obtain ⟨u5, ru5, hpcu5, hmu5, hx28_u5, hru5⟩ := step_alu_ex (regions := regions) (s := u4) (idx := 1321) (rd := .x28) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 k + BitVec.ofNat 64 (j + 1)) (by omega) hpcu4 dec_1321 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_u4, (hru4 .x5 (by decide)).trans ((hru3 .x5 (by decide)).trans hx5_u2)]) (by decide)
  obtain ⟨u6, ru6, hpcu6, hmu6, hx28_u6, hru6⟩ := step_alu_ex (regions := regions) (s := u5) (idx := 1322) (rd := .x28) (val := (BitVec.ofNat 64 4 * BitVec.ofNat 64 k + BitVec.ofNat 64 (j + 1)) * BitVec.ofNat 64 (8 * L)) (by omega) hpcu5 dec_1322 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_u5, (hru5 .x18 (by decide)).trans ((hru4 .x18 (by decide)).trans ((hru3 .x18 (by decide)).trans ((hru2 .x18 (by decide)).trans ((hru1 .x18 (by decide)).trans hinv_cp.2.2.1))))]) (by decide)
  obtain ⟨u7, ru7, hpcu7, hmu7, hx12_u7, hru7⟩ := step_alu_ex (regions := regions) (s := u6) (idx := 1323) (rd := .x12) (val := BitVec.ofNat 64 (eAddr eBase k L 4 (j + 1))) (by omega) hpcu6 dec_1323 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru6 .x23 (by decide)).trans ((hru5 .x23 (by decide)).trans ((hru4 .x23 (by decide)).trans ((hru3 .x23 (by decide)).trans ((hru2 .x23 (by decide)).trans ((hru1 .x23 (by decide)).trans hinv_cp.2.2.2.2.2.2.1))))), hx28_u6, pe_bv64_eAddr_eq (by unfold eAddr at hp_le; omega)]) (by decide)
  obtain ⟨u8, ru8, hpcu8, hmu8, hx10_u8, hru8⟩ := step_alu_ex (regions := regions) (s := u7) (idx := 1324) (rd := .x10) (val := BitVec.ofNat 64 24) (by omega) hpcu7 dec_1324 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨u9, ru9, hpcu9, hmu9, hx10_u9, hru9⟩ := step_alu_ex (regions := regions) (s := u8) (idx := 1325) (rd := .x10) (val := BitVec.ofNat 64 24 * BitVec.ofNat 64 (8 * L)) (by omega) hpcu8 dec_1325 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_u8, (hru8 .x18 (by decide)).trans ((hru7 .x18 (by decide)).trans ((hru6 .x18 (by decide)).trans ((hru5 .x18 (by decide)).trans ((hru4 .x18 (by decide)).trans ((hru3 .x18 (by decide)).trans ((hru2 .x18 (by decide)).trans ((hru1 .x18 (by decide)).trans hinv_cp.2.2.1)))))))]) (by decide)
  obtain ⟨u10, ru10, hpcu10, hmu10, hx10_u10, hru10⟩ := step_alu_ex (regions := regions) (s := u9) (idx := 1326) (rd := .x10) (val := BitVec.ofNat 64 (tb + 24 * (8 * L))) (by omega) hpcu9 dec_1326 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru9 .x22 (by decide)).trans ((hru8 .x22 (by decide)).trans ((hru7 .x22 (by decide)).trans ((hru6 .x22 (by decide)).trans ((hru5 .x22 (by decide)).trans ((hru4 .x22 (by decide)).trans ((hru3 .x22 (by decide)).trans ((hru2 .x22 (by decide)).trans ((hru1 .x22 (by decide)).trans hinv_cp.2.2.2.2.2.1)))))))), hx10_u9, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨u11, ru11, hpcu11, hmu11, hx11_u11, hru11⟩ := step_alu_ex (regions := regions) (s := u10) (idx := 1327) (rd := .x11) (val := BitVec.ofNat 64 35) (by omega) hpcu10 dec_1327 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨u12, ru12, hpcu12, hmu12, hx11_u12, hru12⟩ := step_alu_ex (regions := regions) (s := u11) (idx := 1328) (rd := .x11) (val := BitVec.ofNat 64 35 * BitVec.ofNat 64 (8 * L)) (by omega) hpcu11 dec_1328 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_u11, (hru11 .x18 (by decide)).trans ((hru10 .x18 (by decide)).trans ((hru9 .x18 (by decide)).trans ((hru8 .x18 (by decide)).trans ((hru7 .x18 (by decide)).trans ((hru6 .x18 (by decide)).trans ((hru5 .x18 (by decide)).trans ((hru4 .x18 (by decide)).trans ((hru3 .x18 (by decide)).trans ((hru2 .x18 (by decide)).trans ((hru1 .x18 (by decide)).trans hinv_cp.2.2.1))))))))))]) (by decide)
  obtain ⟨u13, ru13, hpcu13, hmu13, hx11_u13, hru13⟩ := step_alu_ex (regions := regions) (s := u12) (idx := 1329) (rd := .x11) (val := BitVec.ofNat 64 (tb + 35 * (8 * L))) (by omega) hpcu12 dec_1329 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru12 .x22 (by decide)).trans ((hru11 .x22 (by decide)).trans ((hru10 .x22 (by decide)).trans ((hru9 .x22 (by decide)).trans ((hru8 .x22 (by decide)).trans ((hru7 .x22 (by decide)).trans ((hru6 .x22 (by decide)).trans ((hru5 .x22 (by decide)).trans ((hru4 .x22 (by decide)).trans ((hru3 .x22 (by decide)).trans ((hru2 .x22 (by decide)).trans ((hru1 .x22 (by decide)).trans hinv_cp.2.2.2.2.2.1))))))))))), hx11_u12, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨u14, ru14, hpcu14, hmu14, hx13_u14, hru14⟩ := step_alu_ex (regions := regions) (s := u13) (idx := 1330) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcu13 dec_1330 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru13 .x9 (by decide)).trans ((hru12 .x9 (by decide)).trans ((hru11 .x9 (by decide)).trans ((hru10 .x9 (by decide)).trans ((hru9 .x9 (by decide)).trans ((hru8 .x9 (by decide)).trans ((hru7 .x9 (by decide)).trans ((hru6 .x9 (by decide)).trans ((hru5 .x9 (by decide)).trans ((hru4 .x9 (by decide)).trans ((hru3 .x9 (by decide)).trans ((hru2 .x9 (by decide)).trans ((hru1 .x9 (by decide)).trans hinv_cp.2.1)))))))))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨u15, ru15, hpcu15, hmu15, hx1_u15, hru15⟩ := step_jal_ex (regions := regions) (s := u14) (idx := 1331) (target := lbl_bi_sub) (by omega) hpcu14 dec_1331 (pc_jal_bwd (off := 2092432) (by decide) (by decide) (by omega) (by simp [lbl_bi_sub])) (by decide)
  have hmu15_cp : u15.mem = cp.mem := hmu15.trans (hmu14.trans (hmu13.trans (hmu12.trans (hmu11.trans (hmu10.trans (hmu9.trans (hmu8.trans (hmu7.trans (hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1)))))))))))))
  obtain ⟨sb1, rsb1, hpcsb1, hregsb1, hmemsb1, hUsb1⟩ :=
    run_bi_sub (pe_slot_buf1 ctx.htb (slot := 24) (by omega))
      (pe_slot_buf1 ctx.htb (slot := 35) (by omega)).toRead
      (eAddr_buf ctx.he hp_idx).toRead
      (Or.inr (Or.inl (by omega)))
      (Or.inr (ctx.he_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))))
      (by omega) (by omega) hpcu15 hx1_u15
      ((hru15 .x10 (by decide)).trans ((hru14 .x10 (by decide)).trans ((hru13 .x10 (by decide)).trans ((hru12 .x10 (by decide)).trans ((hru11 .x10 (by decide)).trans hx10_u10)))))
      ((hru15 .x11 (by decide)).trans ((hru14 .x11 (by decide)).trans hx11_u13))
      ((hru15 .x12 (by decide)).trans ((hru14 .x12 (by decide)).trans ((hru13 .x12 (by decide)).trans ((hru12 .x12 (by decide)).trans ((hru11 .x12 (by decide)).trans ((hru10 .x12 (by decide)).trans ((hru9 .x12 (by decide)).trans ((hru8 .x12 (by decide)).trans hx12_u7))))))))
      ((hru15 .x13 (by decide)).trans hx13_u14)
  have hf_sb1 : getS sb1 (tb + 24 * (8 * L)) L = f := by
    have hp_u15 : getS u15 (eAddr eBase k L 4 (j + 1)) L = pjp1 := by
      rw [show getS u15 _ L = getS cp _ L from getS_congr (fun _ _ => by simp [rdW, MachineState.getMem, hmu15_cp]),
          show getS cp _ L = peReadE s eBase k L 4 (j + 1) from getS_congr fun l hl => by
            exact hmem_cp_s _ (by omega) (not_tmpMod_eBase ctx.he_tb ctx.he_hdr (by omega) (by omega))]
      exact hpjp1
    have h35_u15 : getS u15 (tb + 35 * (8 * L)) L = qf :=
      (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmu15_cp]).trans h35_cp
    have hf_b := abs_lt.mp hfit_f
    exact (pe_getS_sub_eq (by omega) hUsb1 (by rw [h35_u15, hp_u15]; omega) (by rw [h35_u15, hp_u15]; omega)).trans (by rw [h35_u15, hp_u15])
  have hcs_sb1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → sb1.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregsb1 r hn.1).trans ((hru15 r h1).trans ((hru14 r hn.2.2.2.2.2.1).trans ((hru13 r hn.2.2.2.1).trans ((hru12 r hn.2.2.2.1).trans ((hru11 r hn.2.2.2.1).trans ((hru10 r hn.2.2.1).trans ((hru9 r hn.2.2.1).trans ((hru8 r hn.2.2.1).trans ((hru7 r hn.2.2.2.2.1).trans ((hru6 r hn.2.2.2.2.2.2).trans ((hru5 r hn.2.2.2.2.2.2).trans ((hru4 r hn.2.2.2.2.2.2).trans ((hru3 r hn.2.2.2.2.2.2).trans ((hru2 r hn.2.1).trans ((hru1 r hn.2.1).trans (hcs_cp r hr h1))))))))))))))))
  have hmem_sb1_s : MemExcept s sb1 (PrimalEnumTmpMod L sb tb) :=
    hmem_cp_s.trans ((MemExcept.of_mem_eq hmu15_cp _).trans (MemExcept.of_memOnlyIn hmemsb1 fun _ h1 h2 => pe_tb_tmpMod0 ctx.htb_hdr (by omega) (by omega) (by simp only [InRange]; omega)))
  have hinv_sb1 := peInv_preserve_tmp ctx hinv hcs_sb1 hmem_sb1_s
  -- 1332..1340: bi_cmp_s(tb[24], T_ZERO(28), L); BGE x0 x10 -> 1787
  obtain ⟨cm1, rcm1, hpccm1, hmcm1, hx10_cm1, hrcm1⟩ := step_alu_ex (regions := regions) (s := sb1) (idx := 1332) (rd := .x10) (val := BitVec.ofNat 64 24) (by omega) hpcsb1 dec_1332 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨cm2, rcm2, hpccm2, hmcm2, hx10_cm2, hrcm2⟩ := step_alu_ex (regions := regions) (s := cm1) (idx := 1333) (rd := .x10) (val := BitVec.ofNat 64 24 * BitVec.ofNat 64 (8 * L)) (by omega) hpccm1 dec_1333 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_cm1, (hrcm1 .x18 (by decide)).trans hinv_sb1.2.2.1]) (by decide)
  obtain ⟨cm3, rcm3, hpccm3, hmcm3, hx10_cm3, hrcm3⟩ := step_alu_ex (regions := regions) (s := cm2) (idx := 1334) (rd := .x10) (val := BitVec.ofNat 64 (tb + 24 * (8 * L))) (by omega) hpccm2 dec_1334 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrcm2 .x22 (by decide)).trans ((hrcm1 .x22 (by decide)).trans hinv_sb1.2.2.2.2.2.1), hx10_cm2, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨cm4, rcm4, hpccm4, hmcm4, hx11_cm4, hrcm4⟩ := step_alu_ex (regions := regions) (s := cm3) (idx := 1335) (rd := .x11) (val := BitVec.ofNat 64 28) (by omega) hpccm3 dec_1335 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨cm5, rcm5, hpccm5, hmcm5, hx11_cm5, hrcm5⟩ := step_alu_ex (regions := regions) (s := cm4) (idx := 1336) (rd := .x11) (val := BitVec.ofNat 64 28 * BitVec.ofNat 64 (8 * L)) (by omega) hpccm4 dec_1336 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_cm4, (hrcm4 .x18 (by decide)).trans ((hrcm3 .x18 (by decide)).trans ((hrcm2 .x18 (by decide)).trans ((hrcm1 .x18 (by decide)).trans hinv_sb1.2.2.1)))]) (by decide)
  obtain ⟨cm6, rcm6, hpccm6, hmcm6, hx11_cm6, hrcm6⟩ := step_alu_ex (regions := regions) (s := cm5) (idx := 1337) (rd := .x11) (val := BitVec.ofNat 64 (tb + 28 * (8 * L))) (by omega) hpccm5 dec_1337 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrcm5 .x22 (by decide)).trans ((hrcm4 .x22 (by decide)).trans ((hrcm3 .x22 (by decide)).trans ((hrcm2 .x22 (by decide)).trans ((hrcm1 .x22 (by decide)).trans hinv_sb1.2.2.2.2.2.1)))), hx11_cm5, ← BitVec.ofNat_mul, bv64_add]) (by decide)
  obtain ⟨cm7, rcm7, hpccm7, hmcm7, hx12_cm7, hrcm7⟩ := step_alu_ex (regions := regions) (s := cm6) (idx := 1338) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpccm6 dec_1338 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrcm6 .x9 (by decide)).trans ((hrcm5 .x9 (by decide)).trans ((hrcm4 .x9 (by decide)).trans ((hrcm3 .x9 (by decide)).trans ((hrcm2 .x9 (by decide)).trans ((hrcm1 .x9 (by decide)).trans hinv_sb1.2.1))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨cm8, rcm8, hpccm8, hmcm8, hx1_cm8, hrcm8⟩ := step_jal_ex (regions := regions) (s := cm7) (idx := 1339) (target := lbl_bi_cmp_s) (by omega) hpccm7 dec_1339 (pc_jal_bwd (off := 2092520) (by decide) (by decide) (by omega) (by simp [lbl_bi_cmp_s])) (by decide)
  have hmcm8_sb1 : cm8.mem = sb1.mem := hmcm8.trans (hmcm7.trans (hmcm6.trans (hmcm5.trans (hmcm4.trans (hmcm3.trans (hmcm2.trans hmcm1))))))
  obtain ⟨cmp, rcmp, hpccmp, hmcmps, hregcmp, hcmp_res⟩ :=
    run_bi_cmp_s (pe_slot_buf1 ctx.htb (slot := 24) (by omega)).toRead
      (pe_slot_buf1 ctx.htb (slot := 28) (by omega)).toRead
      (by omega) (by omega) (by omega) hpccm8 hx1_cm8
      ((hrcm8 .x10 (by decide)).trans ((hrcm7 .x10 (by decide)).trans ((hrcm6 .x10 (by decide)).trans ((hrcm5 .x10 (by decide)).trans ((hrcm4 .x10 (by decide)).trans hx10_cm3)))))
      ((hrcm8 .x11 (by decide)).trans ((hrcm7 .x11 (by decide)).trans hx11_cm6))
      ((hrcm8 .x12 (by decide)).trans hx12_cm7)
  have hcmps_s : MemExcept s cmp (PrimalEnumTmpMod L sb tb) :=
    hmem_sb1_s.trans (MemExcept.of_mem_eq (hmcmps.trans hmcm8_sb1) _)
  have hcs_cmp : ∀ r, IsCalleeSaved r → r ≠ .x1 → cmp.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregcmp r hn.1 hn.2.1).trans ((hrcm8 r h1).trans ((hrcm7 r hn.2.2.2).trans ((hrcm6 r hn.2.2.1).trans ((hrcm5 r hn.2.2.1).trans ((hrcm4 r hn.2.2.1).trans ((hrcm3 r hn.2.1).trans ((hrcm2 r hn.2.1).trans ((hrcm1 r hn.2.1).trans (hcs_sb1 r hr h1)))))))))
  have hf_cm8 : getS cm8 (tb + 24 * (8 * L)) L = f := (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmcm8_sb1]).trans hf_sb1
  have hz_cm8 : getS cm8 (tb + 28 * (8 * L)) L = 0 := by
    rw [show getS cm8 _ L = getS s _ L from getS_congr fun l hl => by
      rw [pe_rdW_of_mem_eq (s1 := cm8) (s2 := sb1) (by simp [hmcm8_sb1])]
      exact hmem_sb1_s _ (by omega) (fun h => not_enumMod_zero_one ctx.he_tb ctx.htb_hdr ⟨by omega, by omega⟩ (pe_tmpMod_loopMod h).1), hzero]
  have hpres_e_cmp : ∀ bank idx, ((bank < 5 ∧ idx < k) ∨ (bank = 4 ∧ idx = k)) →
      peReadE cmp eBase k L bank idx = peReadE s eBase k L bank idx := fun bank idx hidx => by
    have hge := eAddr_ge eBase k L bank idx; have hle := eAddr_le_end (eBase := eBase) (L := L) hidx
    exact getS_congr fun l hl => hcmps_s _ (by omega) (not_tmpMod_eBase ctx.he_tb ctx.he_hdr (by omega) (by omega))
  have h408_cmp : rdW cmp (sb + 408) = BitVec.ofNat 64 j := by
    rw [pe_rdW_of_mem_eq (s1 := cmp) (s2 := sb1) (by simp [hmcmps, hmcm8_sb1]),
        hmemsb1.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
        pe_rdW_of_mem_eq (s1 := u15) (s2 := cp) (by simp [hmu15_cp]), h408_cp]
  have r_to_cmp :=
    GuardedRunsLe.of_exact ((((((((((((((rm1.thenDo rm2).thenDo rm3).thenDo rm4).thenDo rm5).thenDo rm6).thenDo rm7).thenDo rm8).thenDo rm9).thenDo rm10).thenDo rm11).thenDo rm12).thenDo rm13).thenDo rm14).thenDo rm15)
    |>.thenDo rpm1
    |>.thenDo (GuardedRunsLe.of_exact (((((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rc6).thenDo rc7).thenDo rc8))
    |>.thenDo rcd
    |>.thenDo (GuardedRunsLe.of_exact (((((((rcp1.thenDo rcp2).thenDo rcp3).thenDo rcp4).thenDo rcp5).thenDo rcp6).thenDo rcp7).thenDo rcp8))
    |>.thenDo rcp
    |>.thenDo (GuardedRunsLe.of_exact ((((((((((((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6).thenDo ru7).thenDo ru8).thenDo ru9).thenDo ru10).thenDo ru11).thenDo ru12).thenDo ru13).thenDo ru14).thenDo ru15))
    |>.thenDo rsb1
    |>.thenDo (GuardedRunsLe.of_exact (((((((rcm1.thenDo rcm2).thenDo rcm3).thenDo rcm4).thenDo rcm5).thenDo rcm6).thenDo rcm7).thenDo rcm8))
    |>.thenDo rcmp
  have hf_cmp : getS cmp (tb + 24 * (8 * L)) L = f :=
    (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmcmps, hmcm8_sb1]).trans hf_sb1
  have h33_cmp : getS cmp (tb + 33 * (8 * L)) (2 * L) = bD (gramMat B) (j + 1) * best := by
    rw [show getS cmp _ (2 * L) = getS sb1 _ (2 * L) from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmcmps, hmcm8_sb1],
        show getS sb1 _ (2 * L) = getS cp _ (2 * L) from getS_congr fun l hl => by rw [hmemsb1 _ (by omega) (Or.inr (by omega))]; simp [rdW, MachineState.getMem, hmu15_cp],
        show getS cp _ (2 * L) = getS cd _ (2 * L) from getS_congr fun l hl => by rw [hmemcp _ (by omega) (Or.inl (by omega))]; simp [rdW, MachineState.getMem, hmcp8_cd],
        show getS cd _ (2 * L) = getS c8 _ (2 * L) from getS_congr fun l hl => hmemcd _ (by omega) (by rintro (h|h|h|h|h|h) <;> first | (simp only [InRange] at h; omega) | (have ⟨_, _⟩ := pe_sdivHdr_bounds h; rcases ctx.htb_hdr with h1|h1 <;> omega) | (rcases ctx.htb_hdr with h1|h1 <;> omega)),
        h33_c8]
  have hx10_cmp : cmp.getReg .x10 = (if f < 0 then BitVec.ofInt 64 (-1) else if f = 0 then 0#64 else 1#64) := by
    rw [hcmp_res, hf_cm8, hz_cm8]; split_ifs <;> first | rfl | omega
  exact ⟨cmp, r_to_cmp.mono (by simp only [cPeFresh1Prefix]; omega) (by simp only [instructionCycles, cPeFresh1Prefix]; omega),
    hpccmp, hcs_cmp, hcmps_s, hpres_e_cmp, h408_cmp, hf_cmp, h33_cmp, hx10_cmp⟩

end HermiteSVP.Gen
