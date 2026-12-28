import Submission.LLLCacheLov

namespace HermiteSVP.Gen
open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

private theorem run_rebuild_cache {regions : MemoryRegions} {bBase mBase k L sb tb : Nat}
    (hb : BufOk regions bBase (k * k) true)
    (hm : BufOk regions mBase (k * (k + 1) / 2 * L) true)
    (h_ta : BufOk regions tb (2 * L) true)
    (h_tb : BufOk regions (tb + 2 * (8 * L)) (2 * L) true)
    (h_tq : BufOk regions (tb + 4 * (8 * L)) (2 * L) true)
    (h_tr : BufOk regions (tb + 6 * (8 * L)) (3 * L) true)
    (h_sa : BufOk regions (tb + 9 * (8 * L)) L true)
    (h_sb : BufOk regions (tb + 10 * (8 * L)) L true)
    (h_tsc : BufOk regions (tb + 11 * (8 * L)) (2 * L) true)
    (h_tsd : BufOk regions (tb + 13 * (8 * L)) L true)
    (h_tse : BufOk regions (tb + 14 * (8 * L)) L true)
    (h_tsf : BufOk regions (tb + 15 * (8 * L)) L true)
    (h_tone : BufOk regions (tb + 30 * (8 * L)) L false)
    (h_tdm : BufOk regions (tb + 31 * (8 * L)) L true)
    (h_dm1 : BufOk regions (tb + 32 * (8 * L)) L true)
    (h_mim : BufOk regions (tb + 33 * (8 * L)) L true)
    (h_mjm : BufOk regions (tb + 34 * (8 * L)) L true)
    (h_llld : BufOk regions (tb + 36 * (8 * L)) (2 * L) true)
    (h_lllr : BufOk regions (tb + 38 * (8 * L)) (2 * L) true)
    (h_bars : BufOk regions (tb + 40 * (8 * L)) L true)
    (h_tdent : BufOk regions (tb + 42 * (8 * L)) L true)
    (h_t2num : BufOk regions (tb + 43 * (8 * L)) (2 * L) true)
    (hhdr : HdrOk regions sb)
    (hL6 : L = 6) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) (hk5 : k ≤ 8)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 45 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 256 ≤ bBase)
    (hb_m : bBase + 8 * (k * k) ≤ mBase ∨ mBase + k * (k + 1) / 2 * (8 * L) ≤ bBase)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 45 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 256 ≤ mBase)
    (htb_hdr : tb + 45 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1934))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 bBase)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 mBase)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 (8 * k))
    (htone : getS s (tb + 30 * (8 * L)) L = 1)
    (hdet : (Matrix.of (readB s bBase k)).det ≠ 0)
    (hgs : ∀ t (ht : t < k), gsSqQ (readB s bBase k) t ht ≤ (2 : ℚ)^39)
    (hrows : ∀ r (hr : r < k), rowSqQ (readB s bBase k) r hr ≤ 3 * (2 : ℚ)^39) :
    ∃ sf : State, GuardedRunsLe regions s sf (cBareiss k L + 2) (cBareiss k L + 2) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1005) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (BareissMod mBase k L sb tb) ∧
      readB sf bBase k = readB s bBase k ∧
      rdW sf (sb + 64) = rdW s (sb + 64) ∧
      getS sf (tb + 30 * (8 * L)) L = 1 ∧
      (∀ r c, r < k → c ≤ r → getS sf (triAddr mBase L r c) L = minorB (gramMat (readB sf bBase k)) c r c) := by
  have hh_lt := hhdr.lt_pow64; have hb_lt := hb.lt_pow64; have hm_lt := hm.lt_pow64
  have htb_lt : tb + 45 * (8 * L) ≤ 2 ^ 64 := by have := h_t2num.lt_pow64; omega
  have hL2 : 2 ≤ L := by omega
  have hL49 : L < 2 ^ 49 := by omega
  have hk20 : k < 2 ^ 20 := by omega
  obtain ⟨bc, rbc, hpcbc, hmbc, hx1_bc, hrbc⟩ := step_jal_ex (regions := regions) (s := s) (idx := 1934) (target := lbl_bareiss_gs) (by omega) hpc dec_1934 (pc_jal_bwd (off := 2092508) (by decide) (by decide) (by omega) (by simp [lbl_bareiss_gs])) (by decide)
  have hB_bc : readB bc bBase k = readB s bBase k := by funext r c; simp [readB, rdW, MachineState.getMem, hmbc]
  have hrows63 : ∀ r (hr : r < k), rowSqQ (readB s bBase k) r hr ≤ (2 : ℚ) ^ 63 :=
    fun r hr => (hrows r hr).trans (by norm_num)
  have hbnds := lll_bareiss_bounds (readB s bBase k) hdet hk8 hgs hrows63
  obtain ⟨bar, rbar, hpc_bar, hreg_bar, hmem_bar, hM_bar⟩ :=
    run_bareiss_gs hb.toRead hm h_ta h_tb h_tq (h_tr.sub (off := 0) (n := L + 1) (by omega) |> fun h => by simpa using h)
      h_sa h_sb h_tsc h_tsd h_tse h_tone h_tdm h_dm1 h_mim h_mjm h_bars hhdr hL2 hL49 hk20 (by omega)
      (hb_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hb_hdr hb_m
      (hm_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hm_hdr
      (htb_hdr.elim (fun h => Or.inl (by simp only [hL6] at h ⊢; omega)) Or.inr)
      (by rw [hB_bc]; exact hdet)
      (by rw [show getS bc _ L = getS s _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmbc]]; exact htone)
      (by rw [hB_bc, hL6]; exact hbnds.1) (by rw [hB_bc, hL6]; exact hbnds.2)
      hpcbc hx1_bc
      ((hrbc .x8 (by decide)).trans hx8)
      ((hrbc .x9 (by decide)).trans hx9)
      ((hrbc .x18 (by decide)).trans hx18)
      ((hrbc .x19 (by decide)).trans hx19)
      ((hrbc .x21 (by decide)).trans hx21)
      ((hrbc .x22 (by decide)).trans hx22)
      ((hrbc .x24 (by decide)).trans hx24)
      ((hrbc .x27 (by decide)).trans hx27)
  have hcs_bar : ∀ r, IsCalleeSaved r → r ≠ .x1 → bar.getReg r = s.getReg r := fun r hr h1 =>
    (hreg_bar r hr).trans (hrbc r h1)
  have hnot_bar_64 : ¬BareissMod mBase k L sb tb (sb + 64) := by
    simp only [BareissMod, BareissHdr, InRange]; rcases hm_hdr with h1|h1 <;> rcases htb_hdr with h2|h2 <;> omega
  have hnot_bar_30 : ∀ l, l < L → ¬BareissMod mBase k L sb tb (tb + 30 * (8 * L) + 8 * l) := by
    intro l hl; simp only [BareissMod, BareissHdr, InRange]; rcases hm_tb with h1|h1 <;> rcases htb_hdr with h2|h2 <;> omega
  have hnot_bar_b : ∀ r c, r < k → c < k → ¬BareissMod mBase k L sb tb (bAddr bBase k r c) := by
    intro r c hr hc
    have hrc := bAddr_le_end (bBase := bBase) hr hc
    have hge : bBase ≤ bAddr bBase k r c := Nat.le_add_right _ _
    intro h; simp only [BareissMod, BareissHdr, InRange] at h
    rcases hb_m with h1|h1 <;> rcases hb_tb with h2|h2 <;> rcases hb_hdr with h3|h3 <;> omega
  have h64_bar : rdW bar (sb + 64) = rdW s (sb + 64) := by
    rw [hmem_bar _ (by omega) hnot_bar_64]; simp [rdW, MachineState.getMem, hmbc]
  have hB_bar : readB bar bBase k = readB s bBase k := by
    funext r c
    have hrc := bAddr_le_end (bBase := bBase) r.isLt c.isLt
    change (rdW bar _).toInt = (rdW s _).toInt
    rw [hmem_bar _ (by omega) (hnot_bar_b r.val c.val r.isLt c.isLt)]
    simp [rdW, MachineState.getMem, hmbc]
  have htone_bar : getS bar (tb + 30 * (8 * L)) L = 1 := by
    rw [show getS bar _ L = getS s _ L from getS_congr fun l hl => by
      rw [hmem_bar _ (by omega) (hnot_bar_30 l hl)]; simp [rdW, MachineState.getMem, hmbc]]
    exact htone
  obtain ⟨sf, rj, hpcf, hmf, hrf⟩ := step_j_ex (regions := regions) (s := bar) (idx := 1935) (target := 1005) (by omega) hpc_bar dec_1935 (pc_jal_bwd (off := 2093432) (by decide) (by decide) (by omega) (by decide))
  have hBf : readB sf bBase k = readB s bBase k := by
    rw [← hB_bar]; funext r c; simp [readB, rdW, MachineState.getMem, hmf]
  refine ⟨sf, (((GuardedRunsLe.of_exact rbc).thenDo rbar).thenDo (GuardedRunsLe.of_exact rj)).mono (by simp only [cBareiss]; omega) (by simp only [cBareiss]; omega),
    hpcf, fun r hr h1 => (hrf r).trans (hcs_bar r hr h1),
    (MemExcept.of_mem_eq hmbc _).trans (hmem_bar.trans (MemExcept.of_mem_eq hmf _)), hBf,
    by simpa [rdW, MachineState.getMem, hmf] using h64_bar,
    by rw [show getS sf _ L = getS bar _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmf], htone_bar], ?_⟩
  intro r c hr hc
  rw [show getS sf _ L = getS bar _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmf], hM_bar r c hr hc, hB_bc, hBf]

/-- Actual cost of a size-reduction and Lovász visit at row i. -/
def cVisitAt (k L i : Nat) : Nat := 8 + i*cSrStep k L + cLov k L

def cSuffix (k L i : Nat) : Nat := (k-i)*(8+cLov k L) + (k*(k-1)/2 - i*(i-1)/2)*cSrStep k L

def cSwapCharge : Nat := 25027834

def cCredit (k L i swaps : Nat) : Nat := 2 + (2632-swaps)*cSwapCharge + cSuffix k L i

def cLllCached (k L : Nat) : Nat := 6 + cBareiss k L + 2 + cCredit k L 1 0

private theorem cached_advance_credit {k L i swaps : Nat} (hL : L = 6) (hi : 1 ≤ i) (hik : i < k) (hk : k ≤ 8) :
    cVisitAt k L i + cCredit k L (i+1) swaps ≤ cCredit k L i swaps := by
  subst L
  have hk1 : 1 ≤ k := by omega
  interval_cases k <;> interval_cases i <;> norm_num [cVisitAt, cCredit, cSuffix, cSwapCharge, cSrStep, cInc, cRdiv, cLov, cLov1, cLov2] <;> omega

private theorem cached_swap_credit {k L i swaps : Nat} (hL : L = 6) (hi : 1 ≤ i) (hik : i < k) (hk : k ≤ 8) (hs : swaps+1 ≤ 2632) :
    cVisitAt k L i + (cBareiss k L+2) + cCredit k L (max 1 (i-1)) (swaps+1) ≤ cCredit k L i swaps := by
  subst L
  have hk1 : 1 ≤ k := by omega
  interval_cases k <;> interval_cases i <;> norm_num [cVisitAt, cCredit, cSuffix, cSwapCharge, cSrStep, cInc, cRdiv, cLov, cLov1, cLov2, cBareiss, bmISum, bmLSum, bmJSum] <;> omega

private theorem lll_lp_loop {regions : MemoryRegions} {bBase mBase k L sb tb : Nat}
    {B0 : Fin k → Fin k → Int}
    (hb : BufOk regions bBase (k * k) true)
    (hm : BufOk regions mBase (k * (k + 1) / 2 * L) true)
    (h_ta : BufOk regions tb (2 * L) true)
    (h_tb : BufOk regions (tb + 2 * (8 * L)) (2 * L) true)
    (h_tq : BufOk regions (tb + 4 * (8 * L)) (2 * L) true)
    (h_tr : BufOk regions (tb + 6 * (8 * L)) (3 * L) true)
    (h_sa : BufOk regions (tb + 9 * (8 * L)) L true)
    (h_sb : BufOk regions (tb + 10 * (8 * L)) L true)
    (h_tsc : BufOk regions (tb + 11 * (8 * L)) (2 * L) true)
    (h_tsd : BufOk regions (tb + 13 * (8 * L)) L true)
    (h_tse : BufOk regions (tb + 14 * (8 * L)) L true)
    (h_tsf : BufOk regions (tb + 15 * (8 * L)) L true)
    (h_tone : BufOk regions (tb + 30 * (8 * L)) L false)
    (h_tdm : BufOk regions (tb + 31 * (8 * L)) L true)
    (h_dm1 : BufOk regions (tb + 32 * (8 * L)) L true)
    (h_mim : BufOk regions (tb + 33 * (8 * L)) L true)
    (h_mjm : BufOk regions (tb + 34 * (8 * L)) L true)
    (h_llld : BufOk regions (tb + 36 * (8 * L)) (2 * L) true)
    (h_lllr : BufOk regions (tb + 38 * (8 * L)) (2 * L) true)
    (h_bars : BufOk regions (tb + 40 * (8 * L)) L true)
    (h_tdent : BufOk regions (tb + 42 * (8 * L)) L true)
    (h_t2num : BufOk regions (tb + 43 * (8 * L)) (2 * L) true)
    (hhdr : HdrOk regions sb)
    (hL6 : L = 6) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) (hk5 : k ≤ 8)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 45 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 256 ≤ bBase)
    (hb_m : bBase + 8 * (k * k) ≤ mBase ∨ mBase + k * (k + 1) / 2 * (8 * L) ≤ bBase)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 45 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 256 ≤ mBase)
    (htb_hdr : tb + 45 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    (hphi0 : lllPhi (gramMat B0) ≤ 2 ^ 1092) :
    ∀ (fuel i swaps : Nat) (s : State),
      1 ≤ i → i ≤ k →
      (100 : Int) ^ swaps * lllPhi (gramMat (readB s bBase k)) ≤ (75 : Int) ^ swaps * lllPhi (gramMat B0) →
      swaps ≤ 2632 →
      2 * (2632 - swaps) + (k - i) ≤ fuel →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 1005) →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x9 = BitVec.ofNat 64 L →
      s.getReg .x18 = BitVec.ofNat 64 (8 * L) →
      s.getReg .x19 = BitVec.ofNat 64 bBase →
      s.getReg .x21 = BitVec.ofNat 64 sb →
      s.getReg .x22 = BitVec.ofNat 64 tb →
      s.getReg .x24 = BitVec.ofNat 64 mBase →
      s.getReg .x25 = BitVec.ofNat 64 75 →
      s.getReg .x26 = BitVec.ofNat 64 100 →
      s.getReg .x27 = BitVec.ofNat 64 (8 * k) →
      rdW s (sb + 64) = BitVec.ofNat 64 i →
      getS s (tb + 30 * (8 * L)) L = 1 →
      SameRowLat B0 (readB s bBase k) →
      (Matrix.of (readB s bBase k)).det ^ 2 = (Matrix.of B0).det ^ 2 →
      (Matrix.of (readB s bBase k)).det ≠ 0 →
      (∀ t (ht : t < k), gsSqQ (readB s bBase k) t ht ≤ (2 : ℚ) ^ 39) →
      (∀ a b, 1 ≤ a → a < i → b < a →
        2 * |minorB (gramMat (readB s bBase k)) b a b| ≤ bD (gramMat (readB s bBase k)) (b + 1)) →
      (∀ a, 1 ≤ a → a < i →
        (75 : Int) * bD (gramMat (readB s bBase k)) a ^ 2 -
          (100 : Int) * minorB (gramMat (readB s bBase k)) (a - 1) a (a - 1) ^ 2 ≤
          (100 : Int) * (bD (gramMat (readB s bBase k)) (a + 1) * bD (gramMat (readB s bBase k)) (a - 1))) →
      (∀ r (hr : r < k), rowSqQ (readB s bBase k) r hr ≤ 3 * (2 : ℚ) ^ 39) →
      (∀ r c, r < k → c ≤ r → getS s (triAddr mBase L r c) L = minorB (gramMat (readB s bBase k)) c r c) →
      ∃ sf : State, GuardedRunsLe regions s sf (cCredit k L i swaps) (cCredit k L i swaps) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 1198) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
        MemExcept s sf (LLLMod bBase mBase k L sb tb) ∧
        SameRowLat B0 (readB sf bBase k) ∧
        (Matrix.of (readB sf bBase k)).det ^ 2 = (Matrix.of B0).det ^ 2 ∧
        (Matrix.of (readB sf bBase k)).det ≠ 0 ∧
        (∀ t (ht : t < k), gsSqQ (readB sf bBase k) t ht ≤ (2 : ℚ) ^ 39) ∧
        (∀ a b, 1 ≤ a → a < k → b < a →
          2 * |minorB (gramMat (readB sf bBase k)) b a b| ≤ bD (gramMat (readB sf bBase k)) (b + 1)) ∧
        (∀ a, 1 ≤ a → a < k →
          (75 : Int) * bD (gramMat (readB sf bBase k)) a ^ 2 -
            (100 : Int) * minorB (gramMat (readB sf bBase k)) (a - 1) a (a - 1) ^ 2 ≤
            (100 : Int) * (bD (gramMat (readB sf bBase k)) (a + 1) * bD (gramMat (readB sf bBase k)) (a - 1))) ∧
        (∀ r (hr : r < k), rowSqQ (readB sf bBase k) r hr ≤ 3 * (2 : ℚ) ^ 39) := by
  have hh_lt := hhdr.lt_pow64; have hb_lt := hb.lt_pow64; have hm_lt := hm.lt_pow64
  have htb_lt : tb + 45 * (8 * L) ≤ 2 ^ 64 := by have := h_t2num.lt_pow64; omega
  have h64r := hhdr.toRead.word (show 8 < 32 by decide)
  have h72w := hhdr.word (show 9 < 32 by decide)
  have hLpos : 0 < L := by omega
  have hL2 : 2 ≤ L := by omega
  have hL49 : L < 2 ^ 49 := by omega
  have hk20 : k < 2 ^ 20 := by omega
  intro fuel
  induction fuel with
  | zero =>
    intro i swaps s hi1 hik _ hsw hfuel hpc hx8 _ _ _ hx21 _ _ _ _ _ h64 _ hlat hdsq hdet hgs hred hlov hrows hM
    have hi_eq : i = k := by omega
    subst i
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1005) (addr := sb + 64) (by omega) hpc dec_1005 (by rw [hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 1006) (target := 1198) (by omega) hpc1 dec_1006 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h64, (hr1 .x8 (by decide)).trans hx8, bv64_bge_true_nat le_rfl (by omega)]; simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc1]
          rw [show (768 : BitVec 13) = BitVec.ofNat 13 768 from rfl]
          exact congrArg s1.setPC (pc_branch_fwd (idx := 1006) (target := 1198) (off := 768) (by decide) (by decide)))
    have hmeq : s2.mem = s.mem := hm2.trans hm1
    have hBeq : readB s2 bBase k = readB s bBase k := by funext r c; simp [readB, rdW, MachineState.getMem, hmeq]
    refine ⟨s2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by simp only [cCredit]; omega) (by simp only [cCredit]; omega), hpc2,
      fun r hr h1 => (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)),
      MemExcept.of_mem_eq hmeq _, by rw [hBeq]; exact hlat, by rw [hBeq]; exact hdsq, by rw [hBeq]; exact hdet, by rw [hBeq]; exact hgs, by rw [hBeq]; exact hred, by rw [hBeq]; exact hlov, by rw [hBeq]; exact hrows⟩
  | succ fuel ih =>
    intro i swaps s hi1 hik hdec hsw hfuel hpc hx8 hx9 hx18 hx19 hx21 hx22 hx24 hx25 hx26 hx27 h64 htone hlat hdsq hdet hgs hred hlov hrows hM
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1005) (addr := sb + 64) (by omega) hpc dec_1005 (by rw [hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
    by_cases hdone : i = k
    · subst i
      obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 1006) (target := 1198) (by omega) hpc1 dec_1006 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx5_1, h64, (hr1 .x8 (by decide)).trans hx8, bv64_bge_true_nat le_rfl (by omega)]; simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc1]
            rw [show (768 : BitVec 13) = BitVec.ofNat 13 768 from rfl]
            exact congrArg s1.setPC (pc_branch_fwd (idx := 1006) (target := 1198) (off := 768) (by decide) (by decide)))
      have hmeq : s2.mem = s.mem := hm2.trans hm1
      have hBeq : readB s2 bBase k = readB s bBase k := by funext r c; simp [readB, rdW, MachineState.getMem, hmeq]
      refine ⟨s2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by simp only [cCredit]; omega) (by simp only [cCredit]; omega), hpc2,
        fun r hr h1 => (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)),
        MemExcept.of_mem_eq hmeq _, by rw [hBeq]; exact hlat, by rw [hBeq]; exact hdsq, by rw [hBeq]; exact hdet, by rw [hBeq]; exact hgs, by rw [hBeq]; exact hred, by rw [hBeq]; exact hlov, by rw [hBeq]; exact hrows⟩
    · have hi_lt : i < k := by omega
      obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 1006) (target := 1007) (by omega) hpc1 dec_1006 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx5_1, h64, (hr1 .x8 (by decide)).trans hx8, bv64_bge_false_nat hi_lt (by omega)]; simp only [not_true_eq_false, ite_false, hpc1]; exact congrArg s1.setPC (pc_add4 1006))
      have hcs2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s2.getReg r = s.getReg r := fun r hr h1 =>
        (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide))
      have hmeq2 : s2.mem = s.mem := hm2.trans hm1
      have hB2 : readB s2 bBase k = readB s bBase k := by funext r c; simp [readB, rdW, MachineState.getMem, hmeq2]
      let bar := execInstrBr s2 (.ADDI .x0 .x0 0)
      have rbar : GuardedRuns regions image s2 bar 1 1 :=
        step_pure (idx := 1007) (by omega) hpc2 dec_1007 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      have hpc_bar : bar.pc = BitVec.ofNat 64 (4096 + 4 * 1008) := by
        change s2.pc + 4 = _; rw [hpc2, pc_add4 1007]
      have hmbar : bar.mem = s2.mem := rfl
      have hrbar : ∀ r, bar.getReg r = s2.getReg r := by intro r; cases r <;> rfl
      have hmem_eq : bar.mem = s.mem := hmbar.trans hmeq2
      have hcs_bar : ∀ r, IsCalleeSaved r → r ≠ .x1 → bar.getReg r = s.getReg r := fun r hr h1 =>
        (hrbar r).trans (hcs2 r hr h1)
      have h64_bar : rdW bar (sb + 64) = BitVec.ofNat 64 i := by simpa [rdW, MachineState.getMem, hmem_eq] using h64
      have hB_bar : readB bar bBase k = readB s bBase k := by funext r c; simp [readB, rdW, MachineState.getMem, hmem_eq]
      have htone_bar : getS bar (tb + 30 * (8 * L)) L = 1 := by rw [show getS bar _ L = getS s _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmem_eq], htone]
      have hM_bar : ∀ r c, r < k → c ≤ r → getS bar (triAddr mBase L r c) L = minorB (gramMat (readB s bBase k)) c r c := by
        intro r c hr hc; rw [show getS bar _ L = getS s _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmem_eq], hM r c hr hc]
      -- 1008..1010: j := i - 1
      have h21_bar := (hcs_bar .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
      obtain ⟨j1, rj1, hpcj1, hmj1, hx5_j1, hrj1⟩ := step_ld_ex (regions := regions) (s := bar) (idx := 1008) (addr := sb + 64) (by omega) hpc_bar dec_1008 (by rw [h21_bar, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64r.1 h64r.2.1 h64r.2.2 (by decide)
      obtain ⟨j2, rj2, hpcj2, hmj2, hx5_j2, hrj2⟩ := step_alu_ex (regions := regions) (s := j1) (idx := 1009) (rd := .x5) (val := BitVec.ofNat 64 (i - 1)) (by omega) hpcj1 dec_1009 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_j1, h64_bar, bv64_add_4095_eq hi1 (by omega)]) (by decide)
      obtain ⟨j3, rj3, hpcj3, hwrj3, hfrj3, hrj3⟩ := step_sd_ex (regions := regions) (s := j2) (idx := 1010) (addr := sb + 72) (by omega) hpcj2 dec_1010 (by rw [(hrj2 .x21 (by decide)).trans ((hrj1 .x21 (by decide)).trans h21_bar), show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (off := 72) (by decide)]) h72w.1 h72w.2.1 h72w.2.2
      have hcs_j3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → j3.getReg r = s.getReg r := fun r hr h1 => by
        have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
        exact (hrj3 r).trans ((hrj2 r h5).trans ((hrj1 r h5).trans (hcs_bar r hr h1)))
      have hmem_j3_bar : MemExcept bar j3 (fun a => a = sb + 72) := fun a ha hn => by
        rw [hfrj3 a ha (by omega)]; simp [rdW, MachineState.getMem, hmj2, hmj1]
      have hB_j3 : readB j3 bBase k = readB s bBase k := by
        funext r c
        have hrc := bAddr_le_end (bBase := bBase) r.isLt c.isLt
        have hge : bBase ≤ bAddr bBase k r.val c.val := Nat.le_add_right _ _
        change (rdW j3 _).toInt = _
        rw [hmem_j3_bar _ (by omega) (hb_hdr.elim (fun h => by omega) (fun h => by omega))]
        exact congrFun (congrFun hB_bar r) c
      obtain ⟨sr, rsr, hpcsr, hcssr, hmemsr, h64sr, htonesr, hlatsr, hdsqsr, hdetsr, hgssr, hphisr, hredsr, hlovsr, hrowssr, hMsr⟩ :=
        lll_sr_loop (B0 := B0) hb hm h_ta h_tb h_tq h_tr h_sa h_sb h_tsc h_tsd h_tse h_tsf h_tone h_tdm h_dm1 h_mim h_mjm h_bars h_tdent h_t2num
          hhdr hL6 hi1 hi_lt hk8 hk5 hb_tb hb_hdr hb_m hm_tb hm_hdr htb_hdr i j3 le_rfl hpcj3
          ((hcs_j3 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
          ((hcs_j3 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
          ((hcs_j3 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
          ((hcs_j3 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
          ((hcs_j3 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
          ((hcs_j3 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
          ((hcs_j3 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
          ((hcs_j3 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
          ((hmem_j3_bar _ (by omega) (by omega)).trans h64_bar)
          (by rw [hwrj3, hx5_j2, ite_eq_right (by omega)])
          (by rw [show getS j3 _ L = getS bar _ L from getS_congr fun l hl => hmem_j3_bar _ (by omega) (htb_hdr.elim (fun h => by omega) (fun h => by omega)), htone_bar])
          (by rwa [hB_j3]) (by rwa [hB_j3]) (by rwa [hB_j3]) (by rwa [hB_j3]) (by rwa [hB_j3]) (by rwa [hB_j3])
          (fun r hr _ => by rw [hB_j3]; exact hrows r hr)
          (fun l hl => by
            rw [hB_j3]
            have hD : (3 : ℚ) ≤ (srD i : ℚ) := by exact_mod_cast srD_ge3 (rem := i) (by omega)
            have hDm := mul_le_mul_of_nonneg_right hD (by norm_num : (0 : ℚ) ≤ 2 ^ 39)
            have hri := hrows i hi_lt
            rw [rowSqQ_eq_bStar_sum (readB s bBase k) hdet hi_lt] at hri
            have hle := Finset.single_le_sum (f := fun x : Fin i => gsMuQ (readB s bBase k) i x.val hi_lt (by omega) ^ 2 * gsSqQ (readB s bBase k) x.val (by omega))
              (fun x _ => mul_nonneg (sq_nonneg _) (bStar_props (readB s bBase k) hdet x.val (by omega)).2.1.le)
              (Finset.mem_univ (⟨l, hl⟩ : Fin i))
            have hsi := (bStar_props (readB s bBase k) hdet i hi_lt).2.1
            norm_num at hle hri ⊢; linarith)
          (fun l h1 h2 => by omega)
          (fun r c hr hc => by
            have hge := triAddr_ge mBase L r c
            have hle := triAddr_le_end (mBase := mBase) (L := L) hr hc
            have hm_end : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by
              have h := hm_lt; rwa [show 8 * (k * (k + 1) / 2 * L) = k * (k + 1) / 2 * (8 * L) by ring] at h
            rw [show getS j3 (triAddr mBase L r c) L = getS bar (triAddr mBase L r c) L from getS_congr fun l hl => hmem_j3_bar _ (by omega) (hm_hdr.elim (fun h => by omega) (fun h => by omega)),
                hM_bar r c hr hc, hB_j3])
      have hcs_sr : ∀ r, IsCalleeSaved r → r ≠ .x1 → sr.getReg r = s.getReg r := fun r hr h1 =>
        (hcssr r hr h1).trans (hcs_j3 r hr h1)
      obtain ⟨nxt, swapped, i', rnxt, hpcn, hcsn, hmemn, hi'1, hi'k, h64n, htonen, hlatn, hdsqn, hdetn, hgsn, hredn, hlovn, hrowsn, hbr, hM_n⟩ :=
        lll_lov_step (B0 := B0) hb hm h_ta h_tb h_sa h_sb h_tone h_tdm h_llld h_lllr hhdr hL6 hi1 hi_lt hk8 hb_tb hb_hdr hb_m hm_tb hm_hdr htb_hdr
          hpcsr ((hcs_sr .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
          ((hcs_sr .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
          ((hcs_sr .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
          ((hcs_sr .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
          ((hcs_sr .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
          ((hcs_sr .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
          ((hcs_sr .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
          ((hcs_sr .x25 (by simp [IsCalleeSaved]) (by decide)).trans hx25)
          ((hcs_sr .x26 (by simp [IsCalleeSaved]) (by decide)).trans hx26)
          ((hcs_sr .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
          h64sr htonesr hlatsr hdsqsr hdetsr hgssr hredsr hlovsr hrowssr hMsr
      have hphi_sr : lllPhi (gramMat (readB sr bBase k)) = lllPhi (gramMat (readB s bBase k)) :=
        hphisr.trans (by rw [hB_j3])
      have hmem_bar_s : MemExcept s bar (LLLMod bBase mBase k L sb tb) :=
        MemExcept.of_mem_eq hmem_eq _
      have hmem_nxt_s : MemExcept s nxt (LLLMod bBase mBase k L sb tb) :=
        hmem_bar_s.trans ((hmem_j3_bar.mono fun a ha => by simp only [LLLMod, LLLHdr, BareissHdr, InRange]; omega).trans (hmemsr.trans hmemn))
      have hcs_nxt : ∀ r, IsCalleeSaved r → r ≠ .x1 → nxt.getReg r = s.getReg r := fun r hr h1 =>
        (hcsn r hr h1).trans (hcs_sr r hr h1)
      have hrec : ∃ (swaps' : Nat),
          (100 : Int) ^ swaps' * lllPhi (gramMat (readB nxt bBase k)) ≤ (75 : Int) ^ swaps' * lllPhi (gramMat B0) ∧
          swaps' ≤ 2632 ∧
          2 * (2632 - swaps') + (k - i') ≤ fuel ∧ swaps' = swaps + (if swapped then 1 else 0) := by
        cases swapped with
        | false =>
          rcases hbr with ⟨hi'_eq, hBeq⟩
          refine ⟨swaps, by rwa [hBeq, hphi_sr], hsw, by omega, by simp⟩
        | true =>
          rcases hbr with ⟨hi'_eq, hlt_phi⟩
          have hdec' : (100 : Int) ^ (swaps + 1) * lllPhi (gramMat (readB nxt bBase k)) ≤
              (75 : Int) ^ (swaps + 1) * lllPhi (gramMat B0) := by
            rw [pow_succ, pow_succ]
            have h1 := mul_le_mul_of_nonneg_left hlt_phi.le (pow_nonneg (by decide : (0 : Int) ≤ 100) swaps)
            have h2 := mul_le_mul_of_nonneg_right hdec (by decide : (0 : Int) ≤ 75)
            rw [hphi_sr] at h1; linarith
          have hsw' : swaps + 1 ≤ 2632 :=
            lll_swaps_le_2632 (lllPhi_pos (readB nxt bBase k) hdetn) hphi0 hdec'
          refine ⟨swaps + 1, hdec', hsw', by omega, by simp⟩
      obtain ⟨swaps', hdec', hsw', hfuel', hsw_count⟩ := hrec
      have hprep : ∃ ready : State, GuardedRunsLe regions nxt ready (if swapped then cBareiss k L + 2 else 0) (if swapped then cBareiss k L + 2 else 0) ∧
          ready.pc = BitVec.ofNat 64 (4096 + 4 * 1005) ∧
          (∀ r, IsCalleeSaved r → r ≠ .x1 → ready.getReg r = nxt.getReg r) ∧
          MemExcept nxt ready (LLLMod bBase mBase k L sb tb) ∧
          readB ready bBase k = readB nxt bBase k ∧
          rdW ready (sb + 64) = rdW nxt (sb + 64) ∧ getS ready (tb + 30 * (8 * L)) L = 1 ∧
          (∀ r c, r < k → c ≤ r → getS ready (triAddr mBase L r c) L = minorB (gramMat (readB ready bBase k)) c r c) := by
        cases swapped with
        | false => exact ⟨nxt, GuardedRunsLe.zero nxt, hpcn, fun _ _ _ => rfl, MemExcept.of_mem_eq rfl _, rfl, rfl, htonen, hM_n rfl⟩
        | true =>
          obtain ⟨ready, rr, hpr, hreg, hmem, hB, h64r, htor, hMr⟩ :=
            run_rebuild_cache hb hm h_ta h_tb h_tq h_tr h_sa h_sb h_tsc h_tsd h_tse h_tsf h_tone h_tdm h_dm1 h_mim h_mjm h_llld h_lllr h_bars h_tdent h_t2num hhdr hL6 hk1 hk8 hk5
              hb_tb hb_hdr hb_m hm_tb hm_hdr htb_hdr hpcn
              ((hcs_nxt .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
              ((hcs_nxt .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
              ((hcs_nxt .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
              ((hcs_nxt .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
              ((hcs_nxt .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
              ((hcs_nxt .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
              ((hcs_nxt .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
              ((hcs_nxt .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
              htonen hdetn hgsn hrowsn
          exact ⟨ready, rr, hpr, hreg, hmem.mono fun _ ha => bareissMod_to_lllMod ha, hB, h64r, htor, hMr⟩
      obtain ⟨ready, rr, hpr, hreg, hmem, hB, h64r, htor, hMr⟩ := hprep
      have hcs_ready : ∀ r, IsCalleeSaved r → r ≠ .x1 → ready.getReg r = s.getReg r := fun r hr h1 => (hreg r hr h1).trans (hcs_nxt r hr h1)
      obtain ⟨sf, rf, hpcf, hcssf, hmemf, hlatf, hdsqf, hdetf, hgsf, hredf, hlovf, hrowsf⟩ :=
        ih i' swaps' ready hi'1 hi'k (by rwa [hB]) hsw' hfuel' hpr
          ((hcs_ready .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
          ((hcs_ready .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
          ((hcs_ready .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
          ((hcs_ready .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
          ((hcs_ready .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
          ((hcs_ready .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
          ((hcs_ready .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
          ((hcs_ready .x25 (by simp [IsCalleeSaved]) (by decide)).trans hx25)
          ((hcs_ready .x26 (by simp [IsCalleeSaved]) (by decide)).trans hx26)
          ((hcs_ready .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
          (h64r.trans h64n) htor (by rwa [hB]) (by rwa [hB]) (by rwa [hB]) (by rwa [hB]) (by rwa [hB]) (by rwa [hB]) (by rwa [hB]) hMr
      have r_step := ((((GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo rbar)).thenDo (GuardedRunsLe.of_exact ((rj1.thenDo rj2).thenDo rj3))).thenDo rsr).thenDo rnxt).thenDo rr
      have hc : 8 + i * cSrStep k L + cLov k L + (if swapped then cBareiss k L + 2 else 0) + cCredit k L i' swaps' ≤ cCredit k L i swaps := by
        cases swapped with
        | false =>
          rcases hbr with ⟨hi'_eq, _⟩
          simp only [Bool.false_eq_true, if_false, Nat.add_zero] at hsw_count ⊢
          subst swaps'; subst i'
          exact cached_advance_credit hL6 hi1 hi_lt hk5
        | true =>
          rcases hbr with ⟨hi'_eq, _⟩
          simp only [if_true] at hsw_count ⊢
          subst swaps'; subst i'
          exact cached_swap_credit hL6 hi1 hi_lt hk5 hsw'
      refine ⟨sf, (r_step.thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega),
        hpcf, fun r hr h1 => (hcssf r hr h1).trans (hcs_ready r hr h1), (hmem_nxt_s.trans hmem).trans hmemf,
        hlatf, hdsqf, hdetf, hgsf, hredf, hlovf, hrowsf⟩

/-- Full verified `lll_run` (1002..1199): reduces input basis `B0` (`rowSqQ ≤ 2^39`) to a
`75/100`-LLL-reduced basis in the same lattice. -/
theorem run_lll_run {regions : MemoryRegions} {s : State} {bBase mBase k L sb tb ret : Nat}
    (hb : BufOk regions bBase (k * k) true)
    (hm : BufOk regions mBase (k * (k + 1) / 2 * L) true)
    (h_ta : BufOk regions tb (2 * L) true)
    (h_tb : BufOk regions (tb + 2 * (8 * L)) (2 * L) true)
    (h_tq : BufOk regions (tb + 4 * (8 * L)) (2 * L) true)
    (h_tr : BufOk regions (tb + 6 * (8 * L)) (3 * L) true)
    (h_sa : BufOk regions (tb + 9 * (8 * L)) L true)
    (h_sb : BufOk regions (tb + 10 * (8 * L)) L true)
    (h_tsc : BufOk regions (tb + 11 * (8 * L)) (2 * L) true)
    (h_tsd : BufOk regions (tb + 13 * (8 * L)) L true)
    (h_tse : BufOk regions (tb + 14 * (8 * L)) L true)
    (h_tsf : BufOk regions (tb + 15 * (8 * L)) L true)
    (h_tone : BufOk regions (tb + 30 * (8 * L)) L false)
    (h_tdm : BufOk regions (tb + 31 * (8 * L)) L true)
    (h_dm1 : BufOk regions (tb + 32 * (8 * L)) L true)
    (h_mim : BufOk regions (tb + 33 * (8 * L)) L true)
    (h_mjm : BufOk regions (tb + 34 * (8 * L)) L true)
    (h_llld : BufOk regions (tb + 36 * (8 * L)) (2 * L) true)
    (h_lllr : BufOk regions (tb + 38 * (8 * L)) (2 * L) true)
    (h_bars : BufOk regions (tb + 40 * (8 * L)) L true)
    (h_tdent : BufOk regions (tb + 42 * (8 * L)) L true)
    (h_t2num : BufOk regions (tb + 43 * (8 * L)) (2 * L) true)
    (hhdr : HdrOk regions sb)
    (hL6 : L = 6) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) (hk5 : k ≤ 8) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 45 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 256 ≤ bBase)
    (hb_m : bBase + 8 * (k * k) ≤ mBase ∨ mBase + k * (k + 1) / 2 * (8 * L) ≤ bBase)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 45 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 256 ≤ mBase)
    (htb_hdr : tb + 45 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    (hdet0 : (Matrix.of (readB s bBase k)).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ (readB s bBase k) r hr ≤ 8 * (2 : ℚ) ^ 36)
    (htone : getS s (tb + 30 * (8 * L)) L = 1)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_lll_run))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 bBase)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 mBase)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 75)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 100)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 (8 * k)) :
    ∃ sf : State, GuardedRunsLe regions s sf (cLllCached k L) (cLllCached k L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (fun a => a = sb ∨ LLLMod bBase mBase k L sb tb a) ∧
      SameRowLat (readB s bBase k) (readB sf bBase k) ∧
      (Matrix.of (readB sf bBase k)).det ^ 2 = (Matrix.of (readB s bBase k)).det ^ 2 ∧
      (Matrix.of (readB sf bBase k)).det ≠ 0 ∧
      (∀ t (ht : t < k), gsSqQ (readB sf bBase k) t ht ≤ (2 : ℚ) ^ 39) ∧
      (∀ a b, 1 ≤ a → a < k → b < a →
        2 * |minorB (gramMat (readB sf bBase k)) b a b| ≤ bD (gramMat (readB sf bBase k)) (b + 1)) ∧
      (∀ a, 1 ≤ a → a < k →
        (75 : Int) * bD (gramMat (readB sf bBase k)) a ^ 2 -
          (100 : Int) * minorB (gramMat (readB sf bBase k)) (a - 1) a (a - 1) ^ 2 ≤
          (100 : Int) * (bD (gramMat (readB sf bBase k)) (a + 1) * bD (gramMat (readB sf bBase k)) (a - 1))) ∧
      (∀ r (hr : r < k), rowSqQ (readB sf bBase k) r hr ≤ 3 * (2 : ℚ) ^ 39) := by
  have hh_lt := hhdr.lt_pow64; have hb_lt := hb.lt_pow64
  have h0w := hhdr.word (show 0 < 32 by decide)
  have h0r := hhdr.toRead.word (show 0 < 32 by decide)
  have h64w := hhdr.word (show 8 < 32 by decide)
  have hgs0_sharp : ∀ t (ht : t < k), gsSqQ (readB s bBase k) t ht ≤ 8 * (2 : ℚ) ^ 36 := fun t ht => by
    have h1 := rowSqQ_eq_bStar_sum (readB s bBase k) hdet0 ht
    have hnn : 0 ≤ ∑ l : Fin t, gsMuQ (readB s bBase k) t l.val ht (by omega) ^ 2 *
        gsSqQ (readB s bBase k) l.val (by omega) :=
      Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props _ hdet0 l.val (by omega)).2.1.le
    linarith [hrows0 t ht]
  have hphi0 := lllPhi_le_2p1092 (readB s bBase k) hdet0 hk5 hgs0_sharp
  have hgs0 : ∀ t (ht : t < k), gsSqQ (readB s bBase k) t ht ≤ (2 : ℚ) ^ 39 :=
    fun t ht => (hgs0_sharp t ht).trans (by norm_num)
  obtain ⟨s1, r1, hpc1, hwr1, hfr1, hr1⟩ := step_sd_ex (regions := regions) (s := s) (idx := 1002) (addr := sb) (by omega) hpc dec_1002 (by rw [hx21, sext12_zero, BitVec.add_zero]) h0w.1 h0w.2.1 h0w.2.2
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 1003) (rd := .x5) (val := 1#64) (by omega) hpc1 dec_1003 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
  obtain ⟨s2j, r2j, hpc2j, hm2j, hr2j⟩ := step_j_ex (regions := regions) (s := s2) (idx := 1004) (target := 1933) (by omega) hpc2 dec_1004 (pc_jal_fwd (off := 3716) (by decide) (by decide))
  obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (regions := regions) (s := s2j) (idx := 1933) (addr := sb + 64) (by omega) hpc2j dec_1933 (by rw [(hr2j .x21).trans ((hr2 .x21 (by decide)).trans ((hr1 .x21).trans hx21)), show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (off := 64) (by decide)]) h64w.1 h64w.2.1 h64w.2.2
  have hcs3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s3.getReg r = s.getReg r := fun r hr h1 => by
    have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hr3 r).trans ((hr2j r).trans ((hr2 r h5).trans (hr1 r)))
  have hmem_s3 : MemExcept s s3 (fun a => a = sb ∨ a = sb + 64) := fun a ha hn => by
    rw [hfr3 a ha (by omega)]; simp [rdW, MachineState.getMem, hm2j, hm2]; exact hfr1 a ha (by omega)
  have hB3 : readB s3 bBase k = readB s bBase k := by
    funext r c
    have hrc := bAddr_le_end (bBase := bBase) r.isLt c.isLt
    have hge : bBase ≤ bAddr bBase k r.val c.val := Nat.le_add_right _ _
    change (rdW s3 _).toInt = (rdW s _).toInt
    exact congrArg BitVec.toInt (hmem_s3 _ (by omega) (hb_hdr.elim (fun h => by omega) (fun h => by omega)))
  have h64_3 : rdW s3 (sb + 64) = BitVec.ofNat 64 1 := hwr3.trans ((hr2j .x5).trans hx5_2)
  have htone3 : getS s3 (tb + 30 * (8 * L)) L = 1 := by
    rw [show getS s3 _ L = getS s _ L from getS_congr fun l hl => hmem_s3 _ (by have := h_tone.lt_pow64; omega) (htb_hdr.elim (fun h => by omega) (fun h => by omega)), htone]
  obtain ⟨pre, rpre, hpcpre, hregpre, hmpre, hBpre, h64pre, htonepre, hMpre⟩ :=
    run_rebuild_cache hb hm h_ta h_tb h_tq h_tr h_sa h_sb h_tsc h_tsd h_tse h_tsf h_tone h_tdm h_dm1 h_mim h_mjm h_llld h_lllr h_bars h_tdent h_t2num hhdr hL6 hk1 hk8 hk5
      hb_tb hb_hdr hb_m hm_tb hm_hdr htb_hdr hpc3
      ((hcs3 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
      ((hcs3 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
      ((hcs3 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
      ((hcs3 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
      ((hcs3 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
      ((hcs3 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
      ((hcs3 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
      ((hcs3 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
      htone3 (by rwa [hB3]) (by rw [hB3]; exact hgs0) (by rw [hB3]; intro r hr; exact (hrows0 r hr).trans (by norm_num))
  have hBpre' := hBpre.trans hB3
  have hcspre : ∀ r, IsCalleeSaved r → r ≠ .x1 → pre.getReg r = s.getReg r := fun r hr h1 => (hregpre r hr h1).trans (hcs3 r hr h1)
  have hmem_pre : MemExcept s pre (fun a => a = sb ∨ LLLMod bBase mBase k L sb tb a) :=
    (hmem_s3.mono fun a ha => by rcases ha with h|h; exact Or.inl h; exact Or.inr (by simp only [LLLMod, LLLHdr, h, true_or, or_true])).trans (hmpre.mono fun _ ha => Or.inr (bareissMod_to_lllMod ha))
  obtain ⟨lp, rlp, hpclp, hcslp, hmemlp, hlatf, hdsqf, hdetf, hgsf, hredf, hlovf, hrowsf⟩ :=
    lll_lp_loop (B0 := readB s bBase k) hb hm h_ta h_tb h_tq h_tr h_sa h_sb h_tsc h_tsd h_tse h_tsf
      h_tone h_tdm h_dm1 h_mim h_mjm h_llld h_lllr h_bars h_tdent h_t2num hhdr hL6 hk1 hk8 hk5
      hb_tb hb_hdr hb_m hm_tb hm_hdr htb_hdr hphi0 (2 * 2632 + 7) 1 0 pre le_rfl hk1
      (by rw [hBpre']; simp) (by decide) (by omega) hpcpre
      ((hcspre .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
      ((hcspre .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
      ((hcspre .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
      ((hcspre .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
      ((hcspre .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
      ((hcspre .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
      ((hcspre .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
      ((hcspre .x25 (by simp [IsCalleeSaved]) (by decide)).trans hx25)
      ((hcspre .x26 (by simp [IsCalleeSaved]) (by decide)).trans hx26)
      ((hcspre .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
      (h64pre.trans h64_3) htonepre
      (by rw [hBpre']; exact sameRowLat_refl _) (by rw [hBpre']) (by rw [hBpre']; exact hdet0)
      (by rw [hBpre']; exact hgs0) (fun a b h1 h2 => by omega) (fun a h1 h2 => by omega)
      (fun r hr => by rw [hBpre']; exact (hrows0 r hr).trans (by norm_num)) hMpre
  have h0_lp : rdW lp sb = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hmemlp sb (by omega) (by
      intro h
      simp only [LLLMod, LLLHdr, BareissHdr, InRange, hL6] at h hb_hdr hm_hdr htb_hdr
      rcases h with h | h | h | h | h | h | h
      · rcases hb_hdr with h1 | h1 <;> omega
      · rcases hm_hdr with h2 | h2 <;> omega
      · rcases htb_hdr with h3 | h3 <;> omega
      · rcases htb_hdr with h3 | h3 <;> omega
      · rcases htb_hdr with h3 | h3 <;> omega
      · rcases htb_hdr with h3 | h3 <;> omega
      · rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega)]
    rw [hmpre sb (by omega) (by simp only [BareissMod, BareissHdr, InRange]; rcases hm_hdr with h1|h1 <;> rcases htb_hdr with h2|h2 <;> omega), hfr3 sb (by omega) (by omega), show rdW s2j sb = rdW s1 sb by simp [rdW, MachineState.getMem, hm2j, hm2], hwr1, hra]
  obtain ⟨e1, re1, hpce1, hme1, hx1_e1, hre1⟩ := step_ld_ex (regions := regions) (s := lp) (idx := 1198) (addr := sb) (by omega) hpclp dec_1198 (by rw [(hcslp .x21 (by simp [IsCalleeSaved]) (by decide)).trans ((hcspre .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21), sext12_zero, BitVec.add_zero]) h0r.1 h0r.2.1 h0r.2.2 (by decide)
  have hra_e1 : e1.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) := hx1_e1.trans h0_lp
  obtain ⟨e2, re2, hpce2, hme2, hre2⟩ := step_ret_ex (regions := regions) (s := e1) (idx := 1199) (target := ret) (by omega) hpce1 dec_1199 hra_e1 hret
  have hBe2 : readB e2 bBase k = readB lp bBase k := by funext r c; simp [readB, rdW, MachineState.getMem, hme2, hme1]
  refine ⟨e2, ((((GuardedRunsLe.of_exact (((r1.thenDo r2).thenDo r2j).thenDo r3)).thenDo rpre).thenDo rlp).thenDo (GuardedRunsLe.of_exact (re1.thenDo re2))).mono (by simp only [cLllCached]; omega) (by simp only [instructionCycles, cLllCached]; omega),
    hpce2, fun r hr => if h1 : r = .x1 then h1 ▸ (hre2 .x1).trans (hra_e1.trans hra.symm)
      else (hre2 r).trans ((hre1 r h1).trans ((hcslp r hr h1).trans (hcspre r hr h1))),
    hmem_pre.trans ((hmemlp.mono fun _ ha => Or.inr ha).trans (MemExcept.of_mem_eq (hme2.trans hme1) _)),
    by rw [hBe2]; exact hlatf, by rw [hBe2]; exact hdsqf, by rw [hBe2]; exact hdetf,
    by rw [hBe2]; exact hgsf, by rw [hBe2]; exact hredf, by rw [hBe2]; exact hlovf, by rw [hBe2]; exact hrowsf⟩

end HermiteSVP.Gen
