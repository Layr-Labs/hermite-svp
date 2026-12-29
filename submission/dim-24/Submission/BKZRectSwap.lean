import Submission.BKZRectLovasz
namespace HermiteSVP.Gen
open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP
set_option maxHeartbeats 0
private theorem int_abs_lt_pow2_of_rat' {x : Int} {n : Nat} (h : |(x : ℚ)| < (2 : ℚ) ^ n) :
    |x| < (2 : Int) ^ n := by exact_mod_cast h
private theorem getS_of_rdW_eq' {s s' : State} {dst src L : Nat}
    (h : ∀ t < L, rdW s' (dst + 8 * t) = rdW s (src + 8 * t)) :
    getS s' dst L = getS s src L := by
  unfold getS; rw [getU_eq_of_rdW_eq h]

private theorem bStar_eq_of_prefix_eq {k m : Nat} {B1 B2 : Fin k → Fin k → Int}
    (hm : m ≤ k) (hpref : ∀ a (ha : a < m), B1 ⟨a, by omega⟩ = B2 ⟨a, by omega⟩) :
    ∀ l (hl : l < m), bStar B1 l (by omega) = bStar B2 l (by omega) := by
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro hl
    funext c
    conv_lhs => rw [bStar]
    conv_rhs => rw [bStar]
    dsimp only
    have hrow : B1 ⟨l, by omega⟩ c = B2 ⟨l, by omega⟩ c := congrFun (hpref l hl) c
    rw [hrow]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have hbt := ih t.val t.isLt (by omega)
    have hdot : gsDot (fun r => (B1 ⟨l, by omega⟩ r : ℚ)) (bStar B1 t.val (by omega)) =
        gsDot (fun r => (B2 ⟨l, by omega⟩ r : ℚ)) (bStar B2 t.val (by omega)) := by
      unfold gsDot
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only
      rw [congrFun (hpref l hl) r, hbt]
    rw [hdot, hbt]

theorem depCholeskyInv_of_prefix_eq {k m i P : Nat} {alpha : ℚ}
    {B1 B2 : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (inv : DepCholeskyInv B1 MU D i P alpha) (hmi : m ≤ i)
    (hpref : ∀ a (ha : a < m), B2 ⟨a, by have := inv.hi; omega⟩ = B1 ⟨a, by have := inv.hi; omega⟩) :
    DepCholeskyInv B2 MU D m P alpha := by
  have hik := inv.hi
  have hbs := bStar_eq_of_prefix_eq (m := m) (by omega) hpref
  have hgs : ∀ a (ha : a < m), gsSqQ B2 a (by omega) = gsSqQ B1 a (by omega) := fun a ha => by
    unfold gsSqQ; rw [hbs a ha]
  have hmu : ∀ a b (ha : a < m) (hb : b < a), gsMuQ B2 a b (by omega) (by omega) = gsMuQ B1 a b (by omega) (by omega) := by
    intro a b ha hb
    unfold gsMuQ gsDot
    have h1 : (∑ r : Fin k, (B2 ⟨a, by omega⟩ r : ℚ) * bStar B2 b (by omega) r) =
        ∑ r : Fin k, (B1 ⟨a, by omega⟩ r : ℚ) * bStar B1 b (by omega) r :=
      Finset.sum_congr rfl fun r _ => by rw [congrFun (hpref a ha) r, hbs b (by omega)]
    rw [h1, hbs b (by omega)]
  refine ⟨by omega, ?_, ?_, inv.halpha_ge, inv.halpha_le, inv.hP_big, ?_, ?_, ?_, ?_⟩
  · intro j hj; rw [hgs j hj]; exact inv.hpos j (by omega)
  · intro j hj; rw [hgs j hj]; exact inv.hlo (by omega)
  · intro a b ha hb; rw [hmu a b ha hb]; exact inv.hmu a b (by omega) hb
  · intro a ha; rw [hgs a (by omega), hgs (a + 1) (by omega)]; exact inv.hlov a (by omega)
  · intro a ha; rw [hgs a ha]; exact inv.hD_err a (by omega)
  · intro a b ha hb; rw [hmu a b ha hb]; exact inv.hMU_err a b (by omega) hb

/-- Helper: `rowSwap` preserves `rowSqQ` on all rows (just permutes `i-1` and `i`). -/
private theorem rowSqQ_rowSwap_le {k : Nat} {B : Fin k → Fin k → Int} {i : Nat} (hi1 : 1 ≤ i) (hi : i < k)
    {M : ℚ} (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ M) :
    ∀ r (hr : r < k), rowSqQ (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hi⟩) r hr ≤ M := by
  intro r hr
  unfold rowSqQ
  rw [gramMat_rowSwap]
  generalize Equiv.swap (⟨i - 1, by omega⟩ : Fin k) ⟨i, hi⟩ ⟨r, hr⟩ = j
  rcases j with ⟨jv, hjv⟩
  exact hrows jv hjv

private theorem rectGramMod_to_fpllpLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) {a : Nat} (h : RectGramMod lay a) :
    RectLLPLoopMod lay a :=
  Or.inr (Or.inr (Or.inl (Or.inr (Or.inl h))))


private theorem fl_rect_sw_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (p : FPParams)
    {i : Nat} (hi1 : 1 ≤ i) (hi : i < k+1)
    (s0 : State) :
    let rowA := lay.bBase + i * lay.bStride
    let rowB := lay.bBase + (i - 1) * lay.bStride
    ∀ (rem w : Nat) (s : State),
      (hwr : w + rem = k * FP_L_B) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 2273) →
      RectRegs lay s →
      s.getReg .x6 = BitVec.ofNat 64 rowA →
      s.getReg .x7 = BitVec.ofNat 64 rowB →
      s.getReg .x28 = BitVec.ofNat 64 (8 * w) →
      (∀ t < w, rdW s (rowA + 8 * t) = rdW s0 (rowB + 8 * t) ∧
        rdW s (rowB + 8 * t) = rdW s0 (rowA + 8 * t)) →
      (∀ a < 2 ^ 64, ¬InRange a rowB (rowB + 8 * w) → ¬InRange a rowA (rowA + 8 * w) →
        rdW s a = rdW s0 a) →
      ∃ sf : State, GuardedRunsLe regions s sf (9 * rem + 1) (9 * rem + 1) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 2282) ∧
        RectRegs lay sf ∧
        (∀ t < k * FP_L_B, rdW sf (rowA + 8 * t) = rdW s0 (rowB + 8 * t) ∧
          rdW sf (rowB + 8 * t) = rdW s0 (rowA + 8 * t)) ∧
        (∀ a < 2 ^ 64, ¬InRange a rowB (rowB + lay.bStride) → ¬InRange a rowA (rowA + lay.bStride) →
          rdW sf a = rdW s0 a) := by
  intro rowA rowB
  have hkN := lay.hkRows
  have hstride_eq : lay.bStride = 8 * (k * FP_L_B) := by simp only [RectLayout.bStride]; ring
  have hstride_lt63 : lay.bStride < 2 ^ 63 := by
    rw [hstride_eq]
    have h1 : k * FP_L_B ≤ FP_N * FP_L_W := Nat.mul_le_mul lay.hkN (by have := p.hLB_lt_Btmp; have := p.hLBtmp_le_W; omega)
    have h2 : FP_N * FP_L_W < 2 ^ 20 * 2 ^ 10 := Nat.mul_lt_mul_of_lt_of_lt p.hN_lt p.hW_lt
    omega
  have hrowB_lt_A : rowB + lay.bStride = rowA := by
    dsimp only [rowA, rowB]
    have : (i - 1 + 1) * lay.bStride = i * lay.bStride := by rw [Nat.sub_add_cancel hi1]
    rw [Nat.add_mul, one_mul] at this; omega
  have hrowA_ok : BufOk regions rowA (k * FP_L_B) true := by
    have h1 := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + i * (k * FP_L_B)) (n := k * FP_L_B) (by
      have hmul : (i + 1) * (k * FP_L_B) ≤ (k+1) * (k * FP_L_B) := Nat.mul_le_mul_right _ hi
      have hkk : (k+1) * (k * FP_L_B) = (k+1) * k * FP_L_B := by ring
      rw [Nat.add_mul, one_mul, hkk] at hmul; omega)
    have haddr : lay.sb + 8 * (32 + 21 * FP_L_W + i * (k * FP_L_B)) = rowA := by
      dsimp only [rowA]; simp only [RectLayout.bBase, RectLayout.tb, RectLayout.bStride]; ring
    rwa [haddr] at h1
  have hrowB_ok : BufOk regions rowB (k * FP_L_B) true := by
    have h1 := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + (i - 1) * (k * FP_L_B)) (n := k * FP_L_B) (by
      have hmul : i * (k * FP_L_B) ≤ (k+1) * (k * FP_L_B) := Nat.mul_le_mul_right _ hi.le
      have hkk : (k+1) * (k * FP_L_B) = (k+1) * k * FP_L_B := by ring
      have h2 : (i - 1) * (k * FP_L_B) + k * FP_L_B = i * (k * FP_L_B) := by
        have := Nat.sub_add_cancel hi1
        calc (i - 1) * (k * FP_L_B) + k * FP_L_B = (i - 1 + 1) * (k * FP_L_B) := by ring
          _ = i * (k * FP_L_B) := by rw [this]
      omega)
    have haddr : lay.sb + 8 * (32 + 21 * FP_L_W + (i - 1) * (k * FP_L_B)) = rowB := by
      dsimp only [rowB]; simp only [RectLayout.bBase, RectLayout.tb, RectLayout.bStride]; ring
    rwa [haddr] at h1
  intro rem
  induction rem with
  | zero =>
    intro w s hwr hpc hregs hx6 hx7 hx28 hsw hfr
    have hweq : 8 * w = lay.bStride := by rw [hstride_eq]; omega
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
      (idx := 2273) (target := 2282) (by omega) hpc dec_2273
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx28, hregs.hx27, bv64_bge_true_of_ge (i := 8 * w) (L := lay.bStride) (by omega) (by omega), hpc]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s.setPC) (pc_branch_fwd (idx := 2273) (off := 36) (target := 2282) (by decide) (by omega)))
    refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpc1,
      RectRegs.of_sregs (fun r _ => hr1 r) hregs,
      fun t ht => by
        rw [rdW_of_mem_eq hm1 _, rdW_of_mem_eq hm1 _]
        exact hsw t (by omega),
      fun a ha hnb hna => by
        rw [rdW_of_mem_eq hm1 _]
        exact hfr a ha (by rwa [hweq]) (by rwa [hweq])⟩
  | succ rem ih =>
    intro w s hwr hpc hregs hx6 hx7 hx28 hsw hfr
    have hw_lt : w < k * FP_L_B := by omega
    have h8w_lt : 8 * w < lay.bStride := by rw [hstride_eq]; omega
    have hwA := hrowA_ok.word hw_lt
    have hwAr := hrowA_ok.toRead.word hw_lt
    have hwB := hrowB_ok.word hw_lt
    have hwBr := hrowB_ok.toRead.word hw_lt
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
      (idx := 2273) (target := 2274) (by omega) hpc dec_2273
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx28, hregs.hx27, bv64_bge_false_of_lt h8w_lt hstride_lt63, hpc, pc_add4]; rfl)
    obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_add_nat_ex (idx := 2274) (rd := .x29)
      (by omega) hpc1 dec_2274 ((hr1 .x6).trans hx6) ((hr1 .x28).trans hx28) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx30_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 2275) (addr := rowA + 8 * w) (by omega) hpc2 dec_2275
      (by rw [hx29_2, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), add_zero])
      hwAr.1 hwAr.2.1 hwAr.2.2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx31_4, hr4⟩ := step_add_nat_ex (idx := 2276) (rd := .x31)
      (by omega) hpc3 dec_2276
      ((hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7)))
      ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28))) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4)
      (idx := 2277) (addr := rowB + 8 * w) (by omega) hpc4 dec_2277
      (by rw [hx31_4, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), add_zero])
      hwBr.1 hwBr.2.1 hwBr.2.2 (by decide)
    obtain ⟨s6, r6, hpc6, hwr6, hfr6, hr6⟩ := step_sd_ex (regions := regions) (s := s5)
      (idx := 2278) (addr := rowA + 8 * w) (by omega) hpc5 dec_2278
      (by rw [(hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide)).trans ((hr3 .x29 (by decide)).trans hx29_2)),
        show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), add_zero])
      hwA.1 hwA.2.1 hwA.2.2
    obtain ⟨s7, r7, hpc7, hwr7, hfr7, hr7⟩ := step_sd_ex (regions := regions) (s := s6)
      (idx := 2279) (addr := rowB + 8 * w) (by omega) hpc6 dec_2279
      (by rw [(hr6 .x31).trans ((hr5 .x31 (by decide)).trans hx31_4),
        show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), add_zero])
      hwB.1 hwB.2.1 hwB.2.2
    obtain ⟨s8, r8, hpc8, hm8, hx28_8, hr8⟩ := step_addi_nat_ex (idx := 2280) (rd := .x28) (off := 8)
      (by omega) hpc7 dec_2280
      ((hr7 .x28).trans ((hr6 .x28).trans ((hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28)))))))
      (by decide) (by decide) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_j_ex (regions := regions) (s := s8)
      (idx := 2281) (target := 2273) (by omega) hpc8 dec_2281
      (pc_jal_bwd (idx := 2281) (off := 2097120) (target := 2273) (by decide) (by decide) (by omega) (by omega))
    have hregs9 : RectRegs lay s9 :=
      RectRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 ∧ r ≠ .x10 ∧ r ≠ .x28 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr9 r).trans ((hr8 r hne.2.2.2.2).trans ((hr7 r).trans ((hr6 r).trans ((hr5 r hne.2.2.2.1).trans
          ((hr4 r hne.2.2.1).trans ((hr3 r hne.2.1).trans ((hr2 r hne.1).trans (hr1 r))))))))) hregs
    have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    have hm9_7 : s9.mem = s7.mem := hm9.trans hm8
    have hne_AB : rowA + 8 * w ≠ rowB + 8 * w := by omega
    have hmem_other : ∀ a < 2 ^ 64, a ≠ rowA + 8 * w → a ≠ rowB + 8 * w → rdW s9 a = rdW s a := by
      intro a ha hna hnb
      rw [rdW_of_mem_eq hm9_7 _, hfr7 a ha hnb, hfr6 a ha hna, rdW_of_mem_eq hm5_s _]
    have hA_orig : rdW s (rowA + 8 * w) = rdW s0 (rowA + 8 * w) :=
      hfr (rowA + 8 * w) (by have := hrowA_ok.lt_pow64; omega) (by simp only [InRange]; omega) (by simp only [InRange]; omega)
    have hB_orig : rdW s (rowB + 8 * w) = rdW s0 (rowB + 8 * w) :=
      hfr (rowB + 8 * w) (by have := hrowB_ok.lt_pow64; omega) (by simp only [InRange]; omega) (by simp only [InRange]; omega)
    have hsw_next : ∀ t < w + 1, rdW s9 (rowA + 8 * t) = rdW s0 (rowB + 8 * t) ∧
        rdW s9 (rowB + 8 * t) = rdW s0 (rowA + 8 * t) := by
      intro t ht
      by_cases htw : t = w
      · subst htw
        constructor
        · rw [rdW_of_mem_eq hm9_7 _, hfr7 (rowA + 8 * t) (by have := hrowA_ok.lt_pow64; omega) hne_AB,
              hwr6, hx10_5, rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1))) _, hB_orig]
        · rw [rdW_of_mem_eq hm9_7 _, hwr7,
              (hr6 .x30).trans ((hr5 .x30 (by decide)).trans ((hr4 .x30 (by decide)).trans hx30_3)),
              rdW_of_mem_eq (hm2.trans hm1) _, hA_orig]
      · constructor
        · rw [hmem_other (rowA + 8 * t) (by have := hrowA_ok.lt_pow64; omega) (by omega) (by omega)]
          exact (hsw t (by omega)).1
        · rw [hmem_other (rowB + 8 * t) (by have := hrowB_ok.lt_pow64; omega) (by omega) (by omega)]
          exact (hsw t (by omega)).2
    have hfr_next : ∀ a < 2 ^ 64, ¬InRange a rowB (rowB + 8 * (w + 1)) → ¬InRange a rowA (rowA + 8 * (w + 1)) →
        rdW s9 a = rdW s0 a := by
      intro a ha hnb hna
      have hnb1 : ¬InRange a rowB (rowB + 8 * w) := fun h => hnb (by simp only [InRange] at h ⊢; omega)
      have hna1 : ¬InRange a rowA (rowA + 8 * w) := fun h => hna (by simp only [InRange] at h ⊢; omega)
      have hneb : a ≠ rowB + 8 * w := fun h => hnb (by subst h; simp only [InRange]; omega)
      have hnea : a ≠ rowA + 8 * w := fun h => hna (by subst h; simp only [InRange]; omega)
      rw [hmem_other a ha hnea hneb, hfr a ha hnb1 hna1]
    obtain ⟨sf, rf, hpcf, hregsf, hswf, hfrf⟩ := ih (w + 1) s9 (by omega) hpc9 hregs9
      ((hr9 .x6).trans ((hr8 .x6 (by decide)).trans ((hr7 .x6).trans ((hr6 .x6).trans ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans ((hr1 .x6).trans hx6)))))))))
      ((hr9 .x7).trans ((hr8 .x7 (by decide)).trans ((hr7 .x7).trans ((hr6 .x7).trans ((hr5 .x7 (by decide)).trans ((hr4 .x7 (by decide)).trans ((hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7)))))))))
      (by rw [hr9 .x28, hx28_8]; exact congrArg (BitVec.ofNat 64) (by ring))
      hsw_next hfr_next
    have hr_body := ((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)
    exact ⟨sf, (hr_body.thenDo rf).mono (by omega) (by omega), hpcf, hregsf, hswf, hfrf⟩

/-- Full verified `fl_rect_swap` (`1254..1287` -> `983` `fl_lp`): swaps rows `i` and `i-1`,
decrements `f_i` (or recomputes `D[0]` if `i = 1`), and re-establishes `DepCholeskyInv` at `i' = max 1 (i - 1)`! -/
theorem run_fl_rect_swap {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (p : FPParams)
    (B : Fin (k+1) → Fin (k+1) → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {s : State} {i : Nat} (hi1 : 1 ≤ i) (hi : i < k+1)
    (inv : DepCholeskyInv B MU D i FP_P p.alpha)
    (hrows : ∀ r (hr : r < k+1), rowSqQ B r hr ≤ p.S1 ^ 2)
    (hzero : ∀ r, B r (Fin.last k) = 0)
    (hrow_positive : i = 1 → 1 ≤ rowSqQ B i hi)
    (hsw_cond : gsSqQ B i hi + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) <
      (999/1000 : ℚ) * gsSqQ B (i - 1) (by omega))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2268))
    (hregs : RectRegs lay s)
    (h64 : rdW s (lay.sb + 64) = BitVec.ofNat 64 i)
    (htone : getS s (lay.slot 20) FP_L_W = 1)
    (hB_mem : ∀ r c (hr : r < k+1) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ (⟨c, hc⟩ : Fin k).castSucc)
    (hD_mem : ∀ a < i, getS s (lay.dAddr a) FP_L_W = D a)
    (hMU_mem : ∀ a b, a < i → b < a → getS s (lay.muAddr a b) FP_L_MU = MU a b) :
    let B' := rowSwap B ⟨i - 1, by omega⟩ ⟨i, hi⟩
    let i' := if i = 1 then 1 else i - 1
    ∃ (sf : State) (D' : Nat → Int),
      GuardedRunsLe regions s sf (cySwap k) (cySwap k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1997) ∧
      RectRegs lay sf ∧
      MemExcept s sf (RectLLPLoopMod lay) ∧
      1 ≤ i' ∧ i' < k+1 ∧
      rdW sf (lay.sb + 64) = BitVec.ofNat 64 i' ∧
      getS sf (lay.slot 20) FP_L_W = 1 ∧
      SameRowLat B' B ∧
      DepCholeskyInv B' MU D' i' FP_P p.alpha ∧
      (∀ r (hr : r < k+1), rowSqQ B' r hr ≤ p.S1 ^ 2) ∧
      1000 * depPhi B' ≤ 999 * depPhi B ∧
      (∀ r c (hr : r < k+1) (hc : c < k), getS sf (lay.bAddr r c) FP_L_B = B' ⟨r, hr⟩ (⟨c, hc⟩ : Fin k).castSucc) ∧
      (∀ a < i', getS sf (lay.dAddr a) FP_L_W = D' a) ∧
      (∀ a b, a < i' → b < a → getS sf (lay.muAddr a b) FP_L_MU = MU a b) := by
  intro B' i'
  have hsb_lt := lay.sb_lt_pow64
  have hkN := lay.hkRows
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs64w := hhdr.word (show 8 < 32 by decide)
  have hW_pos : 0 < FP_L_W := by have := p.hP_lt_W; omega
  have hPW_lt_W : FP_P_WORDS < FP_L_W := p.hP_lt_W
  have hpad' : padRows (fun (r : Fin (k+1)) (c : Fin k) => B' r c.castSucc) = B' := by
    funext r c
    refine Fin.lastCases ?_ (fun c => ?_) c
    · simp [padRows,B',rowSwap,hzero]
    · simp [padRows,c.isLt]
  have hlat' : SameRowLat B' B := (sameRowLat_rowSwap B ⟨i - 1, by omega⟩ ⟨i, hi⟩).symm
  have hrows' : ∀ r (hr : r < k+1), rowSqQ B' r hr ≤ p.S1 ^ 2 := rowSqQ_rowSwap_le hi1 hi hrows
  have hphi' : 1000 * depPhi B' ≤ 999 * depPhi B :=
    depPhi_swap B hi1 hi inv.hpos hsw_cond
  -- 1254..1258: rowA = bBase + i * bStride; rowB = rowA - bStride; x28 = 0
  let rowA := lay.bBase + i * lay.bStride
  let rowB := lay.bBase + (i - 1) * lay.bStride
  have hrowB_add : rowB + lay.bStride = rowA := by
    dsimp only [rowA, rowB]
    have : (i - 1 + 1) * lay.bStride = i * lay.bStride := by rw [Nat.sub_add_cancel hi1]
    rw [Nat.add_mul, one_mul] at this; omega
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
    (idx := 2268) (addr := lay.sb + 64) (by omega) hpc dec_2268
    (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_mul_nat_ex (idx := 2269) (rd := .x6)
    (by omega) hpc1 dec_2269 (hx5_1.trans h64) ((hr1 .x27 (by decide)).trans hregs.hx27) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_add_nat_ex (idx := 2270) (rd := .x6)
    (by omega) hpc2 dec_2270 ((hr2 .x19 (by decide)).trans ((hr1 .x19 (by decide)).trans hregs.hx19)) hx6_2 (by decide)
  have hrowA_lt64 : rowA < 2 ^ 64 := by
    have h1 : i * lay.bStride ≤ (k+1) * lay.bStride := Nat.mul_le_mul_right _ hi.le
    have h2 : lay.btmpBase ≤ lay.sbEnd := by
      simp only [RectLayout.sbEnd, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase]; omega
    have h3 := lay.sbEnd_lt_pow64
    dsimp only [rowA]; simp only [RectLayout.btmpBase] at h2; omega
  obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_sub_nat_ex (idx := 2271) (rd := .x7)
    (by omega) hpc3 dec_2271 hx6_3
    ((hr3 .x27 (by decide)).trans ((hr2 .x27 (by decide)).trans ((hr1 .x27 (by decide)).trans hregs.hx27)))
    (by dsimp only [rowA] at hrowB_add; omega) hrowA_lt64 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx28_5, hr5⟩ := step_li_nat_ex (idx := 2272) (rd := .x28) (rd_nat := 0)
    (by omega) hpc4 dec_2272 (by decide) (by decide) (by decide)
  have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  have hregs5 : RectRegs lay s5 :=
    RectRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr5 r hne.2.2.2).trans ((hr4 r hne.2.2.1).trans ((hr3 r hne.2.1).trans ((hr2 r hne.2.1).trans (hr1 r hne.1))))) hregs
  have hx7_5 : s5.getReg .x7 = BitVec.ofNat 64 rowB := by
    rw [hr5 .x7 (by decide), hx7_4]
    exact congrArg (BitVec.ofNat 64) (Nat.sub_eq_of_eq_add hrowB_add.symm)
  obtain ⟨s6, r6, hpc6, hregs6, hsw6, hfr6⟩ := fl_rect_sw_loop lay p hi1 hi s5 (k * FP_L_B) 0 s5 (by omega)
    hpc5 hregs5 ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans hx6_3)) hx7_5 hx28_5
    (fun _ ht => by omega) (fun _ _ _ _ => rfl)
  have hmem6_s : MemExcept s s6 (fun a => InRange a lay.bBase lay.btmpBase) :=
    (MemExcept.of_mem_eq hm5_s _).trans (fun a ha hnot => hfr6 a ha
      (fun h => hnot (by
        simp only [InRange] at h ⊢
        have hlo : lay.bBase ≤ rowB := by dsimp only [rowB]; omega
        have hhi : rowB + lay.bStride ≤ lay.btmpBase := by
          rw [hrowB_add]; dsimp only [rowA]; simp only [RectLayout.btmpBase]
          have : i * lay.bStride ≤ (k+1) * lay.bStride := Nat.mul_le_mul_right _ hi.le
          omega
        omega))
      (fun h => hnot (by
        simp only [InRange] at h ⊢
        have hlo : lay.bBase ≤ rowA := by dsimp only [rowA]; omega
        have hhi : rowA + lay.bStride ≤ lay.btmpBase := by
          dsimp only [rowA]; simp only [RectLayout.btmpBase]
          have : (i + 1) * lay.bStride ≤ (k+1) * lay.bStride := Nat.mul_le_mul_right _ hi
          rw [Nat.add_mul, one_mul] at this; omega
        omega)))
  have hB_s6 : ∀ r c (hr : r < k+1) (hc : c < k), getS s6 (lay.bAddr r c) FP_L_B = B' ⟨r, hr⟩ (⟨c, hc⟩ : Fin k).castSucc := by
    intro r c hr hc
    have hlo_c : c * FP_L_B + FP_L_B ≤ k * FP_L_B := by
      have := Nat.mul_le_mul_right FP_L_B hc; rw [Nat.succ_mul] at this; omega
    have hstride_eq : lay.bStride = k * (8 * FP_L_B) := by simp only [RectLayout.bStride]; ring
    by_cases hri : r = i
    · subst hri
      have h1 : getS s6 (lay.bAddr r c) FP_L_B = getS s (lay.bAddr (r - 1) c) FP_L_B := by
        apply getS_of_rdW_eq'; intro t ht
        have haddrA : lay.bAddr r c + 8 * t = rowA + 8 * (c * FP_L_B + t) := by
          dsimp only [rowA]; simp only [RectLayout.bAddr]; ring
        have haddrB : lay.bAddr (r - 1) c + 8 * t = rowB + 8 * (c * FP_L_B + t) := by
          dsimp only [rowB]; simp only [RectLayout.bAddr]; ring
        rw [haddrA, haddrB, (hsw6 (c * FP_L_B + t) (by omega)).1, rdW_of_mem_eq hm5_s _]
      rw [h1, hB_mem (r - 1) c (by omega) hc]
      dsimp only [B', rowSwap]; simp
    · by_cases hrim1 : r = i - 1
      · subst hrim1
        have h1 : getS s6 (lay.bAddr (i - 1) c) FP_L_B = getS s (lay.bAddr i c) FP_L_B := by
          apply getS_of_rdW_eq'; intro t ht
          have haddrA : lay.bAddr i c + 8 * t = rowA + 8 * (c * FP_L_B + t) := by
            dsimp only [rowA]; simp only [RectLayout.bAddr]; ring
          have haddrB : lay.bAddr (i - 1) c + 8 * t = rowB + 8 * (c * FP_L_B + t) := by
            dsimp only [rowB]; simp only [RectLayout.bAddr]; ring
          rw [haddrB, haddrA, (hsw6 (c * FP_L_B + t) (by omega)).2, rdW_of_mem_eq hm5_s _]
        rw [h1, hB_mem i c hi hc]
        dsimp only [B', rowSwap]; simp
      · have h1 : getS s6 (lay.bAddr r c) FP_L_B = getS s (lay.bAddr r c) FP_L_B := by
          apply getS_congr; intro t ht
          have hlt64 : lay.bAddr r c + 8 * t < 2 ^ 64 := by have := (lay.bAddr_ok hr hc).lt_pow64; omega
          have hnb : ¬InRange (lay.bAddr r c + 8 * t) rowB (rowB + lay.bStride) := by
            intro h; simp only [InRange, RectLayout.bAddr] at h; dsimp only [rowB] at h
            by_cases hlt : r < i - 1
            · have hle : (r + 1) * lay.bStride ≤ (i - 1) * lay.bStride := Nat.mul_le_mul_right _ hlt
              rw [Nat.add_mul, one_mul] at hle
              have : c * (8 * FP_L_B) + 8 * t < lay.bStride := by
                have hc1 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
                rw [Nat.add_mul, one_mul] at hc1; omega
              omega
            · have hge : i * lay.bStride ≤ r * lay.bStride := Nat.mul_le_mul_right _ (by omega)
              have hi_eq : i * lay.bStride = (i - 1) * lay.bStride + lay.bStride := by
                have := Nat.sub_add_cancel hi1
                calc i * lay.bStride = (i - 1 + 1) * lay.bStride := by rw [this]
                  _ = (i - 1) * lay.bStride + lay.bStride := by ring
              omega
          have hna : ¬InRange (lay.bAddr r c + 8 * t) rowA (rowA + lay.bStride) := by
            intro h; simp only [InRange, RectLayout.bAddr] at h; dsimp only [rowA] at h
            by_cases hlt : r < i
            · have hle : (r + 1) * lay.bStride ≤ i * lay.bStride := Nat.mul_le_mul_right _ hlt
              rw [Nat.add_mul, one_mul] at hle
              have : c * (8 * FP_L_B) + 8 * t < lay.bStride := by
                have hc1 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
                rw [Nat.add_mul, one_mul] at hc1; omega
              omega
            · have hge : (i + 1) * lay.bStride ≤ r * lay.bStride := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at hge; omega
          rw [hfr6 _ hlt64 hnb hna, rdW_of_mem_eq hm5_s _]
        rw [h1, hB_mem r c hr hc]
        dsimp only [B', rowSwap]
        have hne1 : (⟨r, hr⟩ : Fin (k+1)) ≠ ⟨i - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have hne2 : (⟨r, hr⟩ : Fin (k+1)) ≠ ⟨i, hi⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  have h64_6 : rdW s6 (lay.sb + 64) = BitVec.ofNat 64 i := by
    rw [hmem6_s (lay.sb + 64) (by omega) (by simp only [InRange, RectLayout.bBase, RectLayout.tb]; omega), h64]
  have htone_6 : getS s6 (lay.slot 20) FP_L_W = 1 := by
    rw [hmem6_s.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega)
      (fun t ht => by simp only [InRange, RectLayout.slot, RectLayout.bBase]; omega), htone]
  -- 1268..1270: LD x5, 64(x21); LI x6, 1; BEQ x5, x6, fl_sw1 (1274)
  obtain ⟨s7, r7, hpc7, hm7, hx5_7, hr7⟩ := step_ld_ex (regions := regions) (s := s6)
    (idx := 2282) (addr := lay.sb + 64) (by omega) hpc6 dec_2282
    (by rw [hregs6.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx6_8, hr8⟩ := step_li_nat_ex (idx := 2283) (rd := .x6) (rd_nat := 1)
    (by omega) hpc7 dec_2283 (by decide) (by decide) (by decide)
  have hx5_8 : s8.getReg .x5 = BitVec.ofNat 64 i := (hr8 .x5 (by decide)).trans (hx5_7.trans h64_6)
  have hm8_6 : s8.mem = s6.mem := hm8.trans hm7
  have hregs8 : RectRegs lay s8 :=
    RectRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr8 r hne.2).trans (hr7 r hne.1)) hregs6
  have hr_pre := ((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo ((GuardedRunsLe.of_exact r7).thenDo (GuardedRunsLe.of_exact r8))
  by_cases hi_eq1 : i = 1
  · -- Branch i = 1: BEQ taken -> 1274..1287: recompute D[0] = gram(0, 0) * 2^P; J fl_lp (983)
    have hi'_eq : i' = 1 := by dsimp only [i']; simp [hi_eq1]
    obtain ⟨a1, ra1, hpca1, hma1, hra1⟩ := step_br_ex (regions := regions) (s := s8)
      (idx := 2284) (target := 2288) (by omega) hpc8 dec_2284
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]; rw [hx5_8, hx6_8, hi_eq1, hpc8]
        simp only [beq_self_eq_true, ite_true]
        exact congrArg (s8.setPC) (pc_branch_fwd (idx := 2284) (off := 16) (target := 2288) (by decide) (by omega)))
    obtain ⟨a2, ra2, hpca2, hma2, hx10_a2, hra2⟩ := step_li_nat_ex (idx := 2288) (rd := .x10) (rd_nat := 0)
      (by omega) hpca1 dec_2288 (by decide) (by decide) (by decide)
    obtain ⟨a3, ra3, hpca3, hma3, hx11_a3, hra3⟩ := step_li_nat_ex (idx := 2289) (rd := .x11) (rd_nat := 0)
      (by omega) hpca2 dec_2289 (by decide) (by decide) (by decide)
    obtain ⟨a4, ra4, hpca4, hma4, hx1_a4, hra4⟩ := step_jal_ex (regions := regions) (s := a3)
      (idx := 2290) (target := 792) (rd := .x1) (by omega) hpca3 dec_2290
      (pc_jal_bwd (idx := 2290) (off := 2091160) (target := 792) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hma4_s6 : a4.mem = s6.mem := hma4.trans (hma3.trans (hma2.trans (hma1.trans hm8_6)))
    have hregs_a4 : RectRegs lay a4 :=
      RectRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hra4 r hne.2.2).trans ((hra3 r hne.2.1).trans ((hra2 r hne.1).trans (hra1 r)))) hregs8
    obtain ⟨a5, ra5, hpca5, hregs_a5, hmem_a5, hgram_a5⟩ := run_rect_gram_dot lay (fun r c => B' r c.castSucc) (ra := 0) (rb := 0) (ret := 2291)
      (by omega) (by omega) (by omega) (by exact_mod_cast (show 0 ≤ p.S1_nat by omega))
      (fun r c => p.entry_abs_le hrows' r c.castSucc) (p.gram_sum_fit_k lay.hkN) hpca4 hx1_a4
      ((hra4 .x10 (by decide)).trans ((hra3 .x10 (by decide)).trans hx10_a2))
      ((hra4 .x11 (by decide)).trans hx11_a3) hregs_a4
      (fun r c hr hc => by rw [getS_of_mem_eq hma4_s6 _ _]; exact hB_s6 r c hr hc)
    rw [rectGram_eq_pad,hpad'] at hgram_a5
    -- 1277..1279: bi_zero(dAddr 0, FP_P_WORDS)
    obtain ⟨a6, ra6, hpca6, hma6, hx10_a6, hra6⟩ := step_addi_nat_ex (idx := 2291) (rd := .x10) (off := 0)
      (by omega) hpca5 dec_2291 hregs_a5.hx23 (by decide) (by decide) (by decide)
    obtain ⟨a7, ra7, hpca7, hma7, hx11_a7, hra7⟩ := step_li_nat_ex (idx := 2292) (rd := .x11) (rd_nat := FP_P_WORDS)
      (by omega) hpca6 dec_2292 (by decide) (by decide) (by decide)
    obtain ⟨a8, ra8, hpca8, hma8, hx1_a8, hra8⟩ := step_jal_ex (regions := regions) (s := a7)
      (idx := 2293) (target := 91) (rd := .x1) (by omega) hpca7 dec_2293
      (pc_jal_bwd (idx := 2293) (off := 2088344) (target := 91) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hd0_ok := lay.dAddr_ok (by omega : 0 < k+1)
    have hd0_lo_ok : BufOk regions (lay.dAddr 0) FP_P_WORDS true := by
      simpa using hd0_ok.sub (off := 0) (n := FP_P_WORDS) (by omega)
    have hregs_a8 : RectRegs lay a8 :=
      RectRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hra8 r hne.2.2).trans ((hra7 r hne.2.1).trans (hra6 r hne.1))) hregs_a5
    obtain ⟨a9, ra9, hpca9, hreg_a9, hmem_a9, hzero_a9⟩ := run_bi_zero (regions := regions) (s := a8)
      (dst := lay.dAddr 0) (L := FP_P_WORDS) (ret := 2294) hd0_lo_ok
      (by have := p.hW_lt; omega) (by omega) hpca8 hx1_a8
      (((hra8 .x10 (by decide)).trans ((hra7 .x10 (by decide)).trans hx10_a6)).trans (by simp [RectLayout.dAddr]))
      ((hra8 .x11 (by decide)).trans hx11_a7)
    have hregs_a9 : RectRegs lay a9 := RectRegs.of_leaf hreg_a9 hregs_a8
    have hma8_a5 : a8.mem = a5.mem := hma8.trans (hma7.trans hma6)
    -- 1280..1286: bi_copy(dAddr 0 + 8*FP_P_WORDS, slot 15, FP_L_W - FP_P_WORDS)
    obtain ⟨b1, rb1, hpcb1, hmb1, hx5_b1, hrb1⟩ := step_li_nat_ex (idx := 2294) (rd := .x5) (rd_nat := 8 * FP_P_WORDS)
      (by omega) hpca9 dec_2294 (by decide) (by decide) (by decide)
    obtain ⟨b2, rb2, hpcb2, hmb2, hx10_b2, hrb2⟩ := step_add_nat_ex (idx := 2295) (rd := .x10)
      (by omega) hpcb1 dec_2295 ((hrb1 .x23 (by decide)).trans hregs_a9.hx23) hx5_b1 (by decide)
    obtain ⟨b3, rb3, hpcb3, hmb3, hx11_b3, hrb3⟩ := step_li_nat_ex (idx := 2296) (rd := .x11) (rd_nat := 15)
      (by omega) hpcb2 dec_2296 (by decide) (by decide) (by decide)
    obtain ⟨b4, rb4, hpcb4, hmb4, hx11_b4, hrb4⟩ := step_mul_nat_ex (idx := 2297) (rd := .x11)
      (by omega) hpcb3 dec_2297 hx11_b3
      ((hrb3 .x18 (by decide)).trans ((hrb2 .x18 (by decide)).trans ((hrb1 .x18 (by decide)).trans hregs_a9.hx18))) (by decide)
    obtain ⟨b5, rb5, hpcb5, hmb5, hx11_b5, hrb5⟩ := step_add_nat_ex (idx := 2298) (rd := .x11)
      (by omega) hpcb4 dec_2298
      ((hrb4 .x22 (by decide)).trans ((hrb3 .x22 (by decide)).trans ((hrb2 .x22 (by decide)).trans ((hrb1 .x22 (by decide)).trans hregs_a9.hx22)))) hx11_b4 (by decide)
    obtain ⟨b6, rb6, hpcb6, hmb6, hx12_b6, hrb6⟩ := step_li_nat_ex (idx := 2299) (rd := .x12) (rd_nat := FP_L_W - FP_P_WORDS)
      (by omega) hpcb5 dec_2299 (by decide) (by decide) (by decide)
    obtain ⟨b7, rb7, hpcb7, hmb7, hx1_b7, hrb7⟩ := step_jal_ex (regions := regions) (s := b6)
      (idx := 2300) (target := 99) (rd := .x1) (by omega) hpcb6 dec_2300
      (pc_jal_bwd (idx := 2300) (off := 2088348) (target := 99) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hmb7_a9 : b7.mem = a9.mem := hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1)))))
    have hregs_b7 : RectRegs lay b7 :=
      RectRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrb7 r hne.2.2.2.2).trans ((hrb6 r hne.2.2.2.1).trans ((hrb5 r hne.2.2.1).trans
          ((hrb4 r hne.2.2.1).trans ((hrb3 r hne.2.2.1).trans ((hrb2 r hne.2.1).trans (hrb1 r hne.1))))))) hregs_a9
    have hd0_hi_ok : BufOk regions (lay.dAddr 0 + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) true :=
      hd0_ok.sub (off := FP_P_WORDS) (n := FP_L_W - FP_P_WORDS) (by omega)
    have hsf_ok : BufOk regions (lay.slot 15) FP_L_W true := by simpa using lay.slot_ok (idx := 15) (w := 1) (by decide)
    have hsf_sub_ok : BufOk regions (lay.slot 15) (FP_L_W - FP_P_WORDS) false := by
      simpa using (hsf_ok.sub (off := 0) (n := FP_L_W - FP_P_WORDS) (by omega)).toRead
    obtain ⟨b8, rb8, hpcb8, hreg_b8, hmem_b8, hcp_b8⟩ := run_bi_copy (regions := regions) (s := b7)
      (dst := lay.dAddr 0 + 8 * FP_P_WORDS) (src := lay.slot 15) (L := FP_L_W - FP_P_WORDS) (ret := 2301)
      hd0_hi_ok hsf_sub_ok (Or.inr (Or.inr (by simp only [RectLayout.slot, RectLayout.dAddr, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase]; omega)))
      (by have := p.hW_lt; omega) (by omega) hpcb7 hx1_b7
      (((hrb7 .x10 (by decide)).trans ((hrb6 .x10 (by decide)).trans ((hrb5 .x10 (by decide)).trans ((hrb4 .x10 (by decide)).trans ((hrb3 .x10 (by decide)).trans hx10_b2))))).trans (by simp [RectLayout.dAddr]))
      ((hrb7 .x11 (by decide)).trans ((hrb6 .x11 (by decide)).trans hx11_b5))
      ((hrb7 .x12 (by decide)).trans hx12_b6)
    have hregs_b8 : RectRegs lay b8 := RectRegs.of_leaf hreg_b8 hregs_b7
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_j_ex (regions := regions) (s := b8)
      (idx := 2301) (target := 1997) (by omega) hpcb8 dec_2301
      (pc_jal_bwd (idx := 2301) (off := 2095936) (target := 1997) (by decide) (by decide) (by omega) (by omega))
    have hd0_val : getS sf (lay.dAddr 0) FP_L_W = gramMat B' ⟨0, by omega⟩ ⟨0, by omega⟩ * (2 : Int) ^ FP_P := by
      have hlo : getU b8 (lay.dAddr 0) FP_P_WORDS = 0 := by
        rw [hmem_b8.getU_eq (by have := hd0_ok.lt_pow64; omega) (by omega),
            getU_eq_of_rdW_eq fun _ _ => rdW_of_mem_eq hmb7_a9 _, hzero_a9]
      have hsf_b7 : getS b7 (lay.slot 15) FP_L_W = gramMat B' ⟨0, by omega⟩ ⟨0, by omega⟩ := by
        rw [getS_of_mem_eq hmb7_a9 _ _,
            hmem_a9.getS_eq hsf_ok.lt_pow64 (Or.inl (by simp only [RectLayout.slot, RectLayout.dAddr, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase]; omega)),
            getS_of_mem_eq hma8_a5 _ _, hgram_a5]
      have hg_fit : -(2 ^ (64 * (FP_L_W - FP_P_WORDS) - 1) : Int) ≤ gramMat B' ⟨0, by omega⟩ ⟨0, by omega⟩ ∧
          gramMat B' ⟨0, by omega⟩ ⟨0, by omega⟩ < 2 ^ (64 * (FP_L_W - FP_P_WORDS) - 1) := by
        have h1 := p.gramMat_abs_le hrows' ⟨0, by omega⟩ ⟨0, by omega⟩
        have h2 : |(gramMat B' ⟨0, by omega⟩ ⟨0, by omega⟩ : ℚ)| < (2 : ℚ) ^ (64 * (FP_L_W - FP_P_WORDS) - 1) := by
          have h3 : ((k+1 : Nat) : ℚ) * p.S1 ^ 2 < (2 : ℚ) ^ (64 * (FP_L_W - FP_P_WORDS) - 1) := by
            unfold FPParams.S1; exact_mod_cast p.gram_shift_fit_k hkN
          exact lt_of_le_of_lt h1 h3
        have hI := int_abs_lt_pow2_of_rat' h2
        exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
      have hhi : getS b8 (lay.dAddr 0 + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) = gramMat B' ⟨0, by omega⟩ ⟨0, by omega⟩ := by
        rw [hcp_b8.2, ← hsf_b7]
        exact getS_trunc_eq (by omega) (by omega) (fun _ _ => rfl) (by rw [hsf_b7]; exact hg_fit.1) (by rw [hsf_b7]; exact hg_fit.2)
      rw [getS_of_mem_eq hmf _ _, getS_mul_pow2_eq hPW_lt_W hlo, hhi, ← p.hP_eq]
    have hmem_s6_sf : MemExcept s6 sf (fun a => RectGramMod lay a ∨ InRange a (lay.dAddr 0) (lay.dAddr 0 + 8 * FP_L_W)) := by
      let P1 : Nat → Prop := fun a => RectGramMod lay a ∨ InRange a (lay.dAddr 0) (lay.dAddr 0 + 8 * FP_L_W)
      have h1 : MemExcept a4 a5 P1 := hmem_a5.mono fun _ h => Or.inl h
      have h2 : MemExcept a8 a9 P1 := (MemExcept.of_memOnlyIn_range hmem_a9).mono fun a ha => by
        right; simp only [InRange] at ha ⊢; omega
      have h3 : MemExcept b7 b8 P1 := (MemExcept.of_memOnlyIn_range hmem_b8).mono fun a ha => by
        right; simp only [InRange] at ha ⊢; omega
      exact (((MemExcept.of_mem_eq hma4_s6 _).trans h1).trans ((MemExcept.of_mem_eq hma8_a5 _).trans h2)).trans
        (((MemExcept.of_mem_eq hmb7_a9 _).trans h3).trans (MemExcept.of_mem_eq hmf _))
    have hmem_all : MemExcept s sf (RectLLPLoopMod lay) :=
      (hmem6_s.mono fun a h => by
        right; right; right
        simp only [InRange, RectLayout.sbEnd, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase] at h ⊢; omega).trans
        (hmem_s6_sf.mono fun a h => by
          rcases h with h | h
          · exact rectGramMod_to_fpllpLoopMod lay h
          · right; right; right
            have h1 : 1 * (8 * FP_L_W) ≤ (k+1) * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
            simp only [InRange, RectLayout.dAddr, RectLayout.sbEnd, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase] at h ⊢; omega)
    let D' : Nat → Int := fun a => if a = 0 then gramMat B' ⟨0, by omega⟩ ⟨0, by omega⟩ * (2 : Int) ^ FP_P else D a
    have hinv' : DepCholeskyInv B' MU D' 1 FP_P p.alpha := {
      hi := by omega
      hpos := fun a ha => by
        have ha0 : a = 0 := by omega
        subst a
        have hh : gsSqQ B' 0 (by omega) = rowSqQ B i hi := by
          have hr := dep_rowSqQ_eq_gsSqQ_add_sum B' (by omega : 0 < k+1) (fun l hl => by omega)
          simp at hr
          rw [← hr]
          unfold rowSqQ
          rw [show B' = rowSwap B ⟨i-1,by omega⟩ ⟨i,hi⟩ from rfl, gramMat_rowSwap]
          simp [hi_eq1]
        rw [hh]; linarith [hrow_positive hi_eq1]
      hlo := fun {a} ha => by
        have ha0 : a=0 := by omega
        subst a
        rw [pow_zero,one_mul]
        have hh : gsSqQ B' 0 (by omega) = rowSqQ B i hi := by
          have hr := dep_rowSqQ_eq_gsSqQ_add_sum B' (by omega : 0 < k+1) (fun l hl => by omega)
          simp at hr
          rw [← hr]
          unfold rowSqQ
          rw [show B' = rowSwap B ⟨i-1,by omega⟩ ⟨i,hi⟩ from rfl, gramMat_rowSwap]
          simp [hi_eq1]
        rw [hh]; exact hrow_positive hi_eq1
      halpha_ge := inv.halpha_ge
      halpha_le := inv.halpha_le
      hP_big := inv.hP_big
      hmu := fun _ _ ha hb => by omega
      hlov := fun _ ha => by omega
      hD_err := fun a ha => by
        have ha0 : a = 0 := by omega
        subst ha0
        have hgs0 : gsSqQ B' 0 (by omega) = (gramMat B' ⟨0, by omega⟩ ⟨0, by omega⟩ : ℚ) := by
          have hr := dep_rowSqQ_eq_gsSqQ_add_sum B' (by omega : 0 < k+1) (fun l hl => by omega)
          simpa [rowSqQ] using hr.symm
        dsimp only [D']; simp only [ite_true]
        push_cast
        have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
        rw [mul_div_cancel_right₀ _ hP_pos.ne', hgs0, sub_self, abs_zero, ← hgs0]
        have h0 : 0 ≤ gsSqQ B' 0 (by omega) := gsDot_self_nonneg _
        exact mul_nonneg (by positivity) h0
      hMU_err := fun _ _ ha hb => by omega }
    have hr_a := ((((GuardedRunsLe.of_exact ra1).thenDo (GuardedRunsLe.of_exact ra2)).thenDo (GuardedRunsLe.of_exact ra3)).thenDo (GuardedRunsLe.of_exact ra4)).thenDo ra5
    have hr_a2 := (((GuardedRunsLe.of_exact ra6).thenDo (GuardedRunsLe.of_exact ra7)).thenDo (GuardedRunsLe.of_exact ra8)).thenDo ra9
    have hr_b := (((((((GuardedRunsLe.of_exact rb1).thenDo (GuardedRunsLe.of_exact rb2)).thenDo (GuardedRunsLe.of_exact rb3)).thenDo (GuardedRunsLe.of_exact rb4)).thenDo (GuardedRunsLe.of_exact rb5)).thenDo (GuardedRunsLe.of_exact rb6)).thenDo (GuardedRunsLe.of_exact rb7)).thenDo rb8 |>.thenDo (GuardedRunsLe.of_exact rf)
    refine ⟨sf, D', (((hr_pre.thenDo hr_a).thenDo hr_a2).thenDo hr_b).mono (by unfold cySwap; omega) (by unfold cySwap; omega),
      hpcf, RectRegs.of_sregs (fun r _ => hrf r) hregs_b8, hmem_all,
      by omega, by omega,
      by rw [hi'_eq, hmem_s6_sf (lay.sb + 64) (by omega) (fun h => by
            rcases h with h | h
            · exact not_rectLovMod_hdr lay (Or.inr (Or.inl rfl)) (Or.inr (Or.inl (Or.inr (Or.inl h))))
            · simp only [InRange, RectLayout.dAddr, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at h; omega), h64_6, hi_eq1],
      by rw [hmem_s6_sf.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun t ht h => by
            rcases h with h | h
            · exact not_rectLovMod_tone lay ht (Or.inr (Or.inl (Or.inr (Or.inl h))))
            · simp only [InRange, RectLayout.slot, RectLayout.dAddr, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase] at h; omega), htone_6],
      hlat', by simpa [hi'_eq] using hinv', hrows', hphi',
      fun r c hr hc => by
        rw [hmem_s6_sf.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht h => by
          rcases h with h | h
          · exact not_rectLovMod_bAddr lay hr hc ht (Or.inr (Or.inl (Or.inr (Or.inl h))))
          · have hrc : r * k + c + 1 ≤ (k+1) * k := by
              have : r * k + k ≤ (k+1) * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
              omega
            have h1 : (r * k + c) * FP_L_B + t < (k+1) * k * FP_L_B := by
              have := Nat.mul_le_mul_right FP_L_B hrc; rw [Nat.add_mul, one_mul] at this; omega
            have hhi : lay.bAddr r c + 8 * t < lay.dBase := by
              have heq1 : lay.bAddr r c + 8 * t = lay.bBase + 8 * ((r * k + c) * FP_L_B + t) := by
                simp only [RectLayout.bAddr, RectLayout.bStride]; ring
              have heq2 : lay.btmpBase = lay.bBase + 8 * ((k+1) * k * FP_L_B) := by
                simp only [RectLayout.btmpBase, RectLayout.bStride]; ring
              simp only [RectLayout.dBase]; omega
            simp only [InRange, RectLayout.dAddr] at h; omega), hB_s6 r c hr hc],
      fun a ha => by
        have ha0 : a = 0 := by omega
        subst ha0; dsimp only [D']; simp only [ite_true]; exact hd0_val,
      fun a b ha hb => by omega⟩
  · -- Branch i > 1: BEQ not taken -> 1271..1273: f_i := i - 1; J fl_lp (983)
    have hi'_eq : i' = i - 1 := by dsimp only [i']; simp [hi_eq1]
    have hne_bv : (BitVec.ofNat 64 i == BitVec.ofNat 64 1) = false := by
      cases h : (BitVec.ofNat 64 i == BitVec.ofNat 64 1)
      · rfl
      · exfalso
        have heq := eq_of_beq h
        have hv := congrArg BitVec.toNat heq
        rw [bv64_toNat_eq (by have := p.hN_lt; omega), bv64_toNat_eq (by decide)] at hv; omega
    obtain ⟨a1, ra1, hpca1, hma1, hra1⟩ := step_br_ex (regions := regions) (s := s8)
      (idx := 2284) (target := 2285) (by omega) hpc8 dec_2284
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_8, hx6_8, hne_bv, hpc8, pc_add4]; rfl)
    obtain ⟨a2, ra2, hpca2, hma2, hx5_a2, hra2⟩ := step_addi_neg1_ex (idx := 2285) (rd := .x5)
      (by omega) hpca1 dec_2285 ((hra1 .x5).trans hx5_8) (by omega) (by have := p.hN_lt; omega) (by decide)
    obtain ⟨a3, ra3, hpca3, hwr_a3, hfr_a3, hra3⟩ := step_sd_ex (regions := regions) (s := a2)
      (idx := 2286) (addr := lay.sb + 64) (by omega) hpca2 dec_2286
      (by rw [(hra2 .x21 (by decide)).trans ((hra1 .x21).trans hregs8.hx21),
        show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64w.1 hs64w.2.1 hs64w.2.2
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_j_ex (regions := regions) (s := a3)
      (idx := 2287) (target := 1997) (by omega) hpca3 dec_2287
      (pc_jal_bwd (idx := 2287) (off := 2095992) (target := 1997) (by decide) (by decide) (by omega) (by omega))
    have hmem_s6_sf : MemExcept s6 sf (fun a => a = lay.sb + 64) :=
      ((MemExcept.of_mem_eq (hma2.trans (hma1.trans hm8_6)) _).trans
        (fun a ha hnot => hfr_a3 a ha hnot)).trans (MemExcept.of_mem_eq hmf _)
    have hmem_all : MemExcept s sf (RectLLPLoopMod lay) :=
      (hmem6_s.mono fun a h => by
        right; right; right
        simp only [InRange, RectLayout.sbEnd, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase] at h ⊢; omega).trans
        (hmem_s6_sf.mono fun a h => by left; exact h)
    have hinv' : DepCholeskyInv B' MU D (i - 1) FP_P p.alpha :=
      depCholeskyInv_of_prefix_eq inv (by omega) (fun a ha => by
        funext c; dsimp only [B', rowSwap]
        have hne1 : (⟨a, by omega⟩ : Fin (k+1)) ≠ ⟨i - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have hne2 : (⟨a, by omega⟩ : Fin (k+1)) ≠ ⟨i, hi⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2])
    have hr_tail := (((GuardedRunsLe.of_exact ra1).thenDo (GuardedRunsLe.of_exact ra2)).thenDo (GuardedRunsLe.of_exact ra3)).thenDo (GuardedRunsLe.of_exact rf)
    refine ⟨sf, D, (hr_pre.thenDo hr_tail).mono (by unfold cySwap; omega) (by unfold cySwap; omega),
      hpcf, RectRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrf r).trans ((hra3 r).trans ((hra2 r hne5).trans (hra1 r)))) hregs8,
      hmem_all, by omega, by omega,
      by rw [hi'_eq, rdW_of_mem_eq hmf _, hwr_a3, hx5_a2],
      by rw [hmem_s6_sf.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun _ _ => by simp only [RectLayout.slot, RectLayout.tb]; omega), htone_6],
      hlat', by simpa [hi'_eq] using hinv', hrows', hphi',
      fun r c hr hc => by
        rw [hmem_s6_sf.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun _ _ => by simp only [RectLayout.bAddr, RectLayout.bBase, RectLayout.tb]; omega), hB_s6 r c hr hc],
      fun a ha => by
        rw [hmem_s6_sf.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun _ _ => by simp only [RectLayout.dAddr, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega),
            hmem6_s.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun _ _ => by simp only [InRange, RectLayout.dAddr, RectLayout.dBase]; omega),
            hD_mem a (by omega)],
      fun a b ha hb => by
        rw [hmem_s6_sf.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun _ _ => by simp only [RectLayout.muAddr, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega),
            hmem6_s.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun _ _ => by simp only [InRange, RectLayout.muAddr, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase]; omega),
            hMU_mem a b (by omega) hb]⟩


#print axioms run_fl_rect_swap
end HermiteSVP.Gen
