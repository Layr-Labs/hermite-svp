import Submission.GenFPRowOps

/-!
# Verified `fp_euclid_primal` (`1907..2015`) via Exact Conservation Law (`GenFPEuclidPrimalLoop`)

100% parameter-invariant across all Layer 2 Dual-BKZ tracks (`dim-64..dim-1024`):
- Proves exact conservation of `Φ(u, B) = ∑_{t < q} |u[t]| * max_c |B[a + t][c]|` across every
  swap and truncating division step, guaranteeing zero `FP_L_B` overflow whenever
  `q * X * M_0 < 2^(64 * FP_L_B - 1)`.
- Proves strict descent of `euclidMeasure` (`≤ 4 * B_u + 5` iterations per index `r = q-1..1`).
- Certifies `SameRowBlock a q B_init B_final` and `∃ g ≠ 0, ∀ c < k, g * B_final[a][c] = ∑_{t < q} bestX[t] * B_init[a+t][c]`.
-/

namespace HermiteSVP.Gen

open scoped BigOperators Classical
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPDBKZ

theorem bv64_slt_of_nat_lt63 {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true ↔ a < b := by
  rw [BitVec.slt_iff_toInt_lt, ← bv64_ofInt_natCast, ← bv64_ofInt_natCast,
      bv64_toInt_ofInt (by omega) (by omega), bv64_toInt_ofInt (by omega) (by omega)]
  exact Int.ofNat_lt

theorem int_bounds_of_natAbs_lt {x : Int} {Bu : Nat}
    (hx : x.natAbs < 2 ^ Bu) (hBu : 2 ^ Bu < 2 ^ 63) :
    -(2 ^ 63 : Int) < x ∧ x < 2 ^ 63 := by omega


/-- `SameRowBlock a q R R'` strengthened with `PrefixSpanEqB R R' m` at every boundary `m ≤ a ∨ a + q ≤ m`. -/
def SameRowBlockSpan {k : Nat} (a q : Nat) (R R' : Fin k → Fin k → ℤ) : Prop :=
  SameRowBlock a q R R' ∧ ∀ m (hm : m ≤ k), (m ≤ a ∨ a + q ≤ m) → PrefixSpanEqB R R' m hm

theorem sameRowBlockSpan_refl {k a q : Nat} (R : Fin k → Fin k → ℤ) :
    SameRowBlockSpan a q R R :=
  ⟨sameRowBlock_refl R, fun m hm _ => PrefixSpanEqB.refl R m hm⟩

theorem sameRowBlockSpan_trans {k a q : Nat} {R1 R2 R3 : Fin k → Fin k → ℤ}
    (h12 : SameRowBlockSpan a q R1 R2) (h23 : SameRowBlockSpan a q R2 R3) :
    SameRowBlockSpan a q R1 R3 :=
  ⟨sameRowBlock_trans h12.1 h23.1, fun m hm hout => (h12.2 m hm hout).trans (h23.2 m hm hout)⟩

theorem sameRowBlockSpan_swap {k a q r1 r2 : Nat} {B : Nat → Nat → Int}
    (ha1 : a ≤ r1) (hr1 : r1 < a + q) (hr1k : r1 < k)
    (ha2 : a ≤ r2) (hr2 : r2 < a + q) (hr2k : r2 < k) :
    SameRowBlockSpan a q (toFinRow k B) (toFinRow k (swapRow B r1 r2)) :=
  ⟨sameRowBlock_swap ha1 hr1 hr1k ha2 hr2 hr2k,
   fun m hm hout => prefixSpanEqB_of_swapRow_outside ha1 hr1 hr1k ha2 hr2 hr2k hm hout⟩

theorem sameRowBlockSpan_addmul {k a q dst src : Nat} {qv : Int} {B : Nat → Nat → Int}
    (hd1 : a ≤ dst) (hd2 : dst < a + q) (hdk : dst < k)
    (hs1 : a ≤ src) (hs2 : src < a + q) (hsk : src < k) (hne : dst ≠ src) :
    SameRowBlockSpan a q (toFinRow k B) (toFinRow k (addmulRow B dst src qv)) :=
  ⟨sameRowBlock_addmul hd1 hd2 hdk hs1 hs2 hsk hne,
   fun m hm hout => prefixSpanEqB_of_addmulRow_outside hd1 hd2 hdk hs1 hs2 hsk hne hm hout⟩

-- =====================================================================
-- 1. Measure & Conservation Helpers
-- =====================================================================

/-- Strict-descent measure for `ep_w_lp` on `(um, ur)`. -/
def euclidMeasure (um ur : Int) : Nat :=
  if ur = 0 then 0
  else if um = 0 then 1
  else 2 * (Nat.log 2 um.natAbs + Nat.log 2 ur.natAbs + 2) + (if ur.natAbs < um.natAbs then 1 else 0)

theorem euclidMeasure_le {um ur : Int} {Bu : Nat}
    (hum : um.natAbs < 2 ^ Bu) (hur : ur.natAbs < 2 ^ Bu) :
    euclidMeasure um ur ≤ 4 * Bu + 5 := by
  unfold euclidMeasure
  split_ifs with h1 h2 h3
  · omega
  · omega
  · have hlu : Nat.log 2 um.natAbs ≤ Bu := by
      rcases eq_or_ne um.natAbs 0 with h0 | hne
      · simp [h0]
      · exact Nat.le_of_lt ((Nat.log_lt_iff_lt_pow (by decide) hne).mpr hum)
    have hlr : Nat.log 2 ur.natAbs ≤ Bu := by
      rcases eq_or_ne ur.natAbs 0 with h0 | hne
      · simp [h0]
      · exact Nat.le_of_lt ((Nat.log_lt_iff_lt_pow (by decide) hne).mpr hur)
    omega
  · have hlu : Nat.log 2 um.natAbs ≤ Bu := by
      rcases eq_or_ne um.natAbs 0 with h0 | hne
      · simp [h0]
      · exact Nat.le_of_lt ((Nat.log_lt_iff_lt_pow (by decide) hne).mpr hum)
    have hlr : Nat.log 2 ur.natAbs ≤ Bu := by
      rcases eq_or_ne ur.natAbs 0 with h0 | hne
      · simp [h0]
      · exact Nat.le_of_lt ((Nat.log_lt_iff_lt_pow (by decide) hne).mpr hur)
    omega

theorem euclidMeasure_div_lt {um ur : Int} (hum : um ≠ 0) (hur : ur ≠ 0)
    (hle : um.natAbs ≤ ur.natAbs) :
    euclidMeasure um (ur - truncQ ur um * um) < euclidMeasure um ur := by
  have hspec := truncQ_spec hum hle
  set rem := ur - truncQ ur um * um
  have hlt2 : 2 * rem.natAbs < ur.natAbs := hspec.2.2.2
  have hnotlt : ¬ ur.natAbs < um.natAbs := by omega
  by_cases hrem0 : rem = 0
  · simp only [euclidMeasure, if_pos hrem0, if_neg hur, if_neg hum, if_neg hnotlt]; omega
  · simp only [euclidMeasure, if_neg hrem0, if_neg hur, if_neg hum, if_neg hnotlt]
    have hrem_pos : 0 < rem.natAbs := Int.natAbs_pos.mpr hrem0
    have hlog_lt : Nat.log 2 rem.natAbs + 1 ≤ Nat.log 2 ur.natAbs := by
      rw [Nat.le_log_iff_pow_le (by decide) (by omega)]
      have h1 : 2 ^ Nat.log 2 rem.natAbs ≤ rem.natAbs := Nat.pow_log_le_self 2 (by omega)
      rw [pow_succ]; omega
    split_ifs <;> omega

/-- Per-row `L_∞` entry bound `rowMax k B r = max_{c < k} |B r c|`. -/
def rowMax (k : Nat) (B : Nat → Nat → Int) (r : Nat) : Nat :=
  (Finset.range k).sup (fun c => (B r c).natAbs)

theorem natAbs_le_rowMax {k : Nat} {B : Nat → Nat → Int} {r c : Nat} (hc : c < k) :
    (B r c).natAbs ≤ rowMax k B r :=
  Finset.le_sup (f := fun c => (B r c).natAbs) (Finset.mem_range.mpr hc)

theorem rowMax_swap_eq {k r1 r2 : Nat} {B : Nat → Nat → Int} (r : Nat) :
    rowMax k (swapRow B r1 r2) r =
      if r = r1 then rowMax k B r2 else if r = r2 then rowMax k B r1 else rowMax k B r := by
  unfold rowMax swapRow
  split_ifs <;> rfl

theorem rowMax_addmul_dst_le {k dst src : Nat} {qv : Int} {B : Nat → Nat → Int} :
    rowMax k (addmulRow B dst src qv) dst ≤ rowMax k B dst + qv.natAbs * rowMax k B src := by
  refine Finset.sup_le fun c hc => ?_
  have hck := Finset.mem_range.mp hc
  simp only [addmulRow, if_true]
  have h1 : (B dst c + qv * B src c).natAbs ≤ (B dst c).natAbs + (qv * B src c).natAbs :=
    Int.natAbs_add_le _ _
  have h2 : (qv * B src c).natAbs = qv.natAbs * (B src c).natAbs := Int.natAbs_mul _ _
  have h3 := natAbs_le_rowMax (B := B) (r := dst) hck
  have h4 := natAbs_le_rowMax (B := B) (r := src) hck
  have h5 : qv.natAbs * (B src c).natAbs ≤ qv.natAbs * rowMax k B src := Nat.mul_le_mul_left _ h4
  omega

theorem rowMax_addmul_ne {k dst src r : Nat} {qv : Int} {B : Nat → Nat → Int} (hne : r ≠ dst) :
    rowMax k (addmulRow B dst src qv) r = rowMax k B r := by
  unfold rowMax addmulRow
  simp [hne]

/-- Exact primal Euclid conservation energy: `Φ = ∑_{t < q} |u[t]| * rowMax k B (a + t)`. -/
def primalPhi (k a q : Nat) (u : Nat → Int) (B : Nat → Nat → Int) : Nat :=
  ∑ t ∈ Finset.range q, (u t).natAbs * rowMax k B (a + t)

/-- Memory modified by `ep_w_lp` (strictly disjoint from all of `db + 0..192`!). -/
def PrimalWMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (a q : Nat) (addr : Nat) : Prop :=
  addr = dlay.sb + 8 ∨
  InRange addr (dlay.sb + 64) (dlay.sb + 96) ∨
  InRange addr (dlay.slot 14) (dlay.slot 14 + 8 * FP_L_B) ∨
  InRange addr (dlay.bBase + a * dlay.bStride) (dlay.bBase + (a + q) * dlay.bStride) ∨
  InRange addr dlay.uBase (dlay.uBase + 8 * DBKZ_K)

/-- Memory modified by `fp_euclid_primal`: `PrimalWMod` plus `db + 0` and `db + 24..64` (preserving `DB_TOURS` at `db + 8` and `DB_IDX` at `db + 16`). -/
def PrimalEuclidMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (a q : Nat) (addr : Nat) : Prop :=
  PrimalWMod dlay a q addr ∨ addr = dlay.db ∨ InRange addr (dlay.db + 24) (dlay.db + 64)

theorem primalEuclidMod_to_sdLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {a q addr : Nat} (haq : a + q ≤ k)
    (h : PrimalEuclidMod dlay a q addr) : SDLoopMod dlay addr := by
  have h1 := dlay.enumEnd_eq
  have hord : dlay.sb + 128 ≤ dlay.slot 14 ∧ dlay.slot 14 + 8 * FP_L_W ≤ dlay.slot 20 ∧
      dlay.bBase + k * dlay.bStride ≤ dlay.db ∧ dlay.db + 192 ≤ dlay.uBase ∧
      dlay.uBase + 8 * DBKZ_K = dlay.dualSb ∧ dlay.dualSb ≤ dlay.dualSlot 20 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega
    · simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega
    · simp only [FPSlideDualLayout.db, h1, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
        FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega
    · simp only [FPSlideDualLayout.uBase]; omega
    · simp only [FPSlideDualLayout.dualSb, FP_MAX_Q, DBKZ_K]
    · simp only [FPSlideDualLayout.dualSlot, FPSlideDualLayout.dualTb, FP_L_W]; omega
  have haq_str : (a + q) * dlay.bStride ≤ k * dlay.bStride := Nat.mul_le_mul_right _ haq
  have hLBW : FP_L_B ≤ FP_L_W := by decide
  unfold PrimalEuclidMod PrimalWMod InRange at h
  unfold SDLoopMod InRange
  rcases h with (h|h|h|h|h)|h|h
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))

theorem not_primalEuclidMod_ctrl {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {a q addr : Nat} (haq : a + q ≤ k)
    (hlo : dlay.db + 192 ≤ addr) (hhi : addr < dlay.db + 416) :
    ¬ PrimalEuclidMod dlay a q addr := by
  intro h
  have h1 := dlay.enumEnd_eq
  have haq_str : (a + q) * dlay.bStride ≤ k * dlay.bStride := Nat.mul_le_mul_right _ haq
  have hLBW : FP_L_B ≤ FP_L_W := by decide
  unfold PrimalEuclidMod PrimalWMod InRange at h
  simp only [FPLayout.slot, FPLayout.tb, FPLayout.bBase, FPLayout.btmpBase, FPLayout.dBase,
    FPLayout.rBase, FPLayout.muRowBase, FPLayout.muBase, FPLayout.sbEnd, EnumLayout.eb,
    FPSlideDualLayout.db, h1, FPSlideDualLayout.uBase,
    fpEnumWords, FP_L_W, FP_L_B, FP_L_MU, FP_MAX_Q, DBKZ_K] at h hlo hhi
  rcases h with (h|h|h|h|h)|h|h <;> omega

-- =====================================================================
-- 2. Cycle Budgets & Verified `ep_cp`, `ep_w_lp`, `ep_r_lp`, `fp_euclid_primal`
-- =====================================================================

def cyEuclidPrimalStep (k : Nat) : Nat :=
  50 + max (cyDbRowAddmul k) (cyDbRowSwap k)

def cyEuclidPrimal (k q Bu : Nat) : Nat :=
  70 + 9 * q + q * (64 + (4 * Bu + 5) * cyEuclidPrimalStep k)

private theorem ep_cp_loop {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {q : Nat} (bestX : Nat → Int)
    (hq : q ≤ DBKZ_K) :
    ∀ (rem j : Nat) (s : State),
      j + rem = q →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ep_cp) →
      FPRegs dlay.toFPLayout s →
      s.getReg .x5 = BitVec.ofNat 64 dlay.db →
      s.getReg .x6 = BitVec.ofNat 64 dlay.bestXBase →
      s.getReg .x7 = BitVec.ofNat 64 dlay.uBase →
      s.getReg .x11 = BitVec.ofNat 64 q →
      s.getReg .x28 = BitVec.ofNat 64 j →
      (∀ t < q, rdW s (dlay.bestXAddr t) = BitVec.ofInt 64 (bestX t)) →
      (∀ t < j, rdW s (dlay.uAddr t) = BitVec.ofInt 64 (bestX t)) →
      ∃ sf : State,
        GuardedRunsLe regions s sf (1 + 8 * rem) (1 + 8 * rem) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ep_r_init) ∧
        FPRegs dlay.toFPLayout sf ∧
        sf.getReg .x5 = BitVec.ofNat 64 dlay.db ∧
        sf.getReg .x11 = BitVec.ofNat 64 q ∧
        MemExcept s sf (fun a => InRange a dlay.uBase (dlay.uBase + 8 * DBKZ_K)) ∧
        (∀ t < q, rdW sf (dlay.uAddr t) = BitVec.ofInt 64 (bestX t)) := by
  have hK_lt : DBKZ_K < 2 ^ 20 := by
    have : DBKZ_K ≤ FP_N := by decide
    have : FP_N < 2 ^ 20 := by decide
    omega
  have hbx_lt_u : dlay.bestXBase + 8 * DBKZ_K ≤ dlay.uBase := by
    have h1 := dlay.enumEnd_eq
    simp only [FPSlideDualLayout.uBase, FPSlideDualLayout.db, EnumLayout.enumEnd, EnumLayout.sjBase,
      EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase,
      EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, fpEnumWords, FP_MAX_Q, DBKZ_K, FP_L_W] at h1 ⊢; omega
  have hu_lt64 : dlay.uBase + 8 * DBKZ_K < 2 ^ 64 := by
    have := dlay.hsd_lt; unfold sdExtraWords at this; simp only [FPSlideDualLayout.uBase, FPSlideDualLayout.db]; omega
  intro rem
  induction rem with
  | zero =>
    intro j s hj hpc hregs hx5 hx6 hx7 hx11 hx28 hbx hu
    have hge : ¬ BitVec.slt (s.getReg .x28) (s.getReg .x11) := by
      rw [hx28, hx11, bv64_slt_of_nat_lt63 (by omega) (by omega)]; omega
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_bge_ex (idx := 1966) (target := lbl_ep_r_init)
      (by omega) hpc dec_1966 (Or.inl ⟨hge, pc_branch_fwd (off := 32) (by decide) (by simp [lbl_ep_r_init])⟩)
    exact ⟨s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpc1,
      FPRegs.of_sregs (fun r _ => hr1 r) hregs, (hr1 .x5).trans hx5, (hr1 .x11).trans hx11,
      MemExcept.of_mem_eq hm1 _, fun t ht => by rw [rdW_of_mem_eq hm1]; exact hu t (by omega)⟩
  | succ rem' ih =>
    intro j s hj hpc hregs hx5 hx6 hx7 hx11 hx28 hbx hu
    have hjq : j < q := by omega
    have hjK : j < DBKZ_K := by omega
    have hlt_j : BitVec.slt (s.getReg .x28) (s.getReg .x11) = true := by
      rw [hx28, hx11, bv64_slt_of_nat_lt63 (by omega) (by omega)]; omega
    have hbx_w := dlay.bestXArr_ok.toRead.word (by rw [(rfl : FP_MAX_Q = DBKZ_K)]; exact hjK)
    have hu_w := dlay.uArr_ok.word hjK
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_bge_ex (idx := 1966) (target := 1967)
      (by omega) hpc dec_1966 (Or.inr ⟨hlt_j, rfl⟩)
    obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_slli3_nat_ex (idx := 1967) (by omega) hpc1 dec_1967
      ((hr1 .x28).trans hx28) (by omega) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx30_3, hr3⟩ := step_add_nat_ex (idx := 1968) (by omega) hpc2 dec_1968
      ((hr2 .x6 (by decide)).trans ((hr1 .x6).trans hx6)) hx29_2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx31_4, hr4⟩ := step_ld_ex (idx := 1969) (addr := dlay.bestXAddr j)
      (by omega) hpc3 dec_1969
      (by rw [hx30_3, sext12_zero, BitVec.add_zero]; rfl) hbx_w.1 hbx_w.2.1 hbx_w.2.2 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx30_5, hr5⟩ := step_add_nat_ex (idx := 1970) (by omega) hpc4 dec_1970
      ((hr4 .x7 (by decide)).trans ((hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7))))
      ((hr4 .x29 (by decide)).trans ((hr3 .x29 (by decide)).trans hx29_2)) (by decide)
    obtain ⟨s6, r6, hpc6, hsd6_eq, hsd6_ne, hr6⟩ := step_sd_ex (idx := 1971) (addr := dlay.uAddr j)
      (by omega) hpc5 dec_1971
      (by rw [hx30_5, sext12_zero, BitVec.add_zero]; rfl) hu_w.1 hu_w.2.1 hu_w.2.2
    obtain ⟨s7, r7, hpc7, hm7, hx28_7, hr7⟩ := step_addi_nat_ex (idx := 1972) (off := 1) (by omega) hpc6 dec_1972
      ((hr6 .x28).trans ((hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans
        ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28))))))
      (by decide) rfl (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_j_ex (idx := 1973) (target := lbl_ep_cp)
      (by omega) hpc7 dec_1973 (pc_jal_bwd (off := 2097124) (by decide) (by decide) (by omega) (by simp [lbl_ep_cp]))
    have r_iter : GuardedRunsLe regions s s8 8 8 :=
      ((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
        (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
        (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
        (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).mono (by omega) (by omega)
    have hregs8 : FPRegs dlay.toFPLayout s8 := FPRegs.of_sregs (fun r hr => by
      have hne_r : r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr8 r).trans ((hr7 r hne_r.1).trans ((hr6 r).trans ((hr5 r hne_r.2.2.1).trans
        ((hr4 r hne_r.2.2.2).trans ((hr3 r hne_r.2.2.1).trans ((hr2 r hne_r.2.1).trans (hr1 r)))))))) hregs
    have hm5s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    have hmem_s_8 : MemExcept s s8 (fun a => a = dlay.uAddr j) := fun a ha hne_a => by
      rw [rdW_of_mem_eq (hm8.trans hm7), hsd6_ne a ha hne_a, rdW_of_mem_eq hm5s]
    have hbx8 : ∀ t < q, rdW s8 (dlay.bestXAddr t) = BitVec.ofInt 64 (bestX t) := fun t ht => by
      have hlt64 : dlay.bestXAddr t < 2 ^ 64 := by
        simp only [EnumLayout.bestXAddr]; omega
      have hne : dlay.bestXAddr t ≠ dlay.uAddr j := by
        simp only [EnumLayout.bestXAddr, FPSlideDualLayout.uAddr]; omega
      exact (hmem_s_8 _ hlt64 hne).trans (hbx t ht)
    have hu8 : ∀ t < j + 1, rdW s8 (dlay.uAddr t) = BitVec.ofInt 64 (bestX t) := fun t ht => by
      by_cases htj : t = j
      · rw [htj, rdW_of_mem_eq (hm8.trans hm7), hsd6_eq, hr5 .x31 (by decide), hx31_4,
            rdW_of_mem_eq (hm3.trans (hm2.trans hm1)), hbx j hjq]
      · exact (hmem_s_8 _ (by simp only [FPSlideDualLayout.uAddr]; omega)
          (by simp only [FPSlideDualLayout.uAddr]; omega)).trans (hu t (by omega))
    obtain ⟨sf, rf, hpcf, hregsf, hx5f, hx11f, hmemf, huf⟩ := ih (j + 1) s8 (by omega) hpc8 hregs8
      (by rw [hr8 .x5, hr7 .x5 (by decide), hr6 .x5, hr5 .x5 (by decide), hr4 .x5 (by decide),
              hr3 .x5 (by decide), hr2 .x5 (by decide), hr1 .x5, hx5])
      (by rw [hr8 .x6, hr7 .x6 (by decide), hr6 .x6, hr5 .x6 (by decide), hr4 .x6 (by decide),
              hr3 .x6 (by decide), hr2 .x6 (by decide), hr1 .x6, hx6])
      (by rw [hr8 .x7, hr7 .x7 (by decide), hr6 .x7, hr5 .x7 (by decide), hr4 .x7 (by decide),
              hr3 .x7 (by decide), hr2 .x7 (by decide), hr1 .x7, hx7])
      (by rw [hr8 .x11, hr7 .x11 (by decide), hr6 .x11, hr5 .x11 (by decide), hr4 .x11 (by decide),
              hr3 .x11 (by decide), hr2 .x11 (by decide), hr1 .x11, hx11])
      (by rw [hr8 .x28, hx28_7]) hbx8 hu8
    exact ⟨sf, (r_iter.thenDo rf).mono (by omega) (by omega), hpcf, hregsf, hx5f, hx11f,
      (hmem_s_8.mono fun a ha => by subst ha; unfold InRange; simp only [FPSlideDualLayout.uAddr]; omega).trans hmemf,
      huf⟩

private theorem primal_addmul_phi_le {k a q r : Nat} {u : Nat → Int} {B : Nat → Nat → Int}
    (hr1 : 1 ≤ r) (hrq : r < q) (hum0 : u (r - 1) ≠ 0) (hle_abs : (u (r - 1)).natAbs ≤ (u r).natAbs) :
    let qv := truncQ (u r) (u (r - 1))
    let u1 := fun t => if t = r then u r - qv * u (r - 1) else u t
    let B1 := addmulRow B (a + r - 1) (a + r) qv
    primalPhi k a q u1 B1 ≤ primalPhi k a q u B := by
  dsimp only
  have htspec := truncQ_spec hum0 hle_abs
  set qv := truncQ (u r) (u (r - 1))
  set urem := u r - qv * u (r - 1)
  let u1 : Nat → Int := fun t => if t = r then urem else u t
  let B1 : Nat → Nat → Int := addmulRow B (a + r - 1) (a + r) qv
  unfold primalPhi
  have hmem_m : r - 1 ∈ Finset.range q := Finset.mem_range.mpr (by omega)
  have hmem_r : r ∈ Finset.range q := Finset.mem_range.mpr hrq
  let g := fun t => (u t).natAbs * rowMax k B (a + t)
  let g1 := fun t => (u1 t).natAbs * rowMax k B1 (a + t)
  have hpair : g1 (r - 1) + g1 r ≤ g (r - 1) + g r := by
    have hrm_d := rowMax_addmul_dst_le (k := k) (dst := a + r - 1) (src := a + r) (qv := qv) (B := B)
    have hrm_s := rowMax_addmul_ne (k := k) (dst := a + r - 1) (src := a + r) (r := a + r) (qv := qv) (B := B) (by omega)
    simp only [g, g1, u1, B1, if_neg (by omega : r - 1 ≠ r), ↓reduceIte, hrm_s]
    rw [show a + (r - 1) = a + r - 1 by omega]
    have h1 : (u (r - 1)).natAbs * rowMax k (addmulRow B (a + r - 1) (a + r) qv) (a + r - 1) ≤
        (u (r - 1)).natAbs * (rowMax k B (a + r - 1) + qv.natAbs * rowMax k B (a + r)) :=
      Nat.mul_le_mul_left _ hrm_d
    have h2 : (u (r - 1)).natAbs * (rowMax k B (a + r - 1) + qv.natAbs * rowMax k B (a + r)) +
        urem.natAbs * rowMax k B (a + r) =
        (u (r - 1)).natAbs * rowMax k B (a + r - 1) +
        (qv.natAbs * (u (r - 1)).natAbs + urem.natAbs) * rowMax k B (a + r) := by ring
    rw [← htspec.2.2.1] at h2; omega
  have hother : ∀ t ∈ ((Finset.range q).erase r).erase (r - 1), g1 t = g t := fun t ht => by
    have ht1 := (Finset.mem_erase.mp ht).1
    have ht2 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    simp only [g, g1, u1, B1, if_neg ht2, rowMax_addmul_ne (by omega : a + t ≠ a + r - 1)]
  have hs1 : ∑ t ∈ Finset.range q, g1 t =
      g1 (r - 1) + g1 r + ∑ t ∈ ((Finset.range q).erase r).erase (r - 1), g1 t := by
    rw [← Finset.add_sum_erase _ _ hmem_r,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hmem_m⟩)]; ring
  have hs0 : ∑ t ∈ Finset.range q, g t =
      g (r - 1) + g r + ∑ t ∈ ((Finset.range q).erase r).erase (r - 1), g t := by
    rw [← Finset.add_sum_erase _ _ hmem_r,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hmem_m⟩)]; ring
  change ∑ t ∈ Finset.range q, g1 t ≤ ∑ t ∈ Finset.range q, g t
  rw [hs1, hs0, Finset.sum_congr rfl hother]
  exact Nat.add_le_add_right hpair _

private theorem primal_addmul_sum_eq {a q r c : Nat} {u : Nat → Int} {B : Nat → Nat → Int} {qv : Int}
    (hr1 : 1 ≤ r) (hrq : r < q) :
    let u1 := fun t => if t = r then u r - qv * u (r - 1) else u t
    let B1 := addmulRow B (a + r - 1) (a + r) qv
    ∑ t ∈ Finset.range q, u1 t * B1 (a + t) c = ∑ t ∈ Finset.range q, u t * B (a + t) c := by
  dsimp only
  let u1 : Nat → Int := fun t => if t = r then u r - qv * u (r - 1) else u t
  let B1 : Nat → Nat → Int := addmulRow B (a + r - 1) (a + r) qv
  have hmem_m : r - 1 ∈ Finset.range q := Finset.mem_range.mpr (by omega)
  have hmem_r : r ∈ Finset.range q := Finset.mem_range.mpr hrq
  let f := fun t => u t * B (a + t) c
  let f1 := fun t => u1 t * B1 (a + t) c
  have hpair : f1 (r - 1) + f1 r = f (r - 1) + f r := by
    simp only [f, f1, u1, B1, addmulRow, if_neg (by omega : r - 1 ≠ r),
      show a + (r - 1) = a + r - 1 by omega, if_neg (by omega : a + r ≠ a + r - 1), ↓reduceIte]
    ring
  have hother : ∀ t ∈ ((Finset.range q).erase r).erase (r - 1), f1 t = f t := fun t ht => by
    have ht1 := (Finset.mem_erase.mp ht).1
    have ht2 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    simp only [f, f1, u1, B1, addmulRow, if_neg ht2, if_neg (by omega : a + t ≠ a + r - 1)]
  have hs1 : ∑ t ∈ Finset.range q, f1 t =
      f1 (r - 1) + f1 r + ∑ t ∈ ((Finset.range q).erase r).erase (r - 1), f1 t := by
    rw [← Finset.add_sum_erase _ _ hmem_r,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hmem_m⟩)]; ring
  have hs0 : ∑ t ∈ Finset.range q, f t =
      f (r - 1) + f r + ∑ t ∈ ((Finset.range q).erase r).erase (r - 1), f t := by
    rw [← Finset.add_sum_erase _ _ hmem_r,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hmem_m⟩)]; ring
  change ∑ t ∈ Finset.range q, f1 t = ∑ t ∈ Finset.range q, f t
  rw [hs1, hs0, hpair, Finset.sum_congr rfl hother]

set_option maxHeartbeats 1200000 in
private theorem ep_w_loop {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {a q r Phi0 Bu ret : Nat}
    (haq : a + q ≤ k) (hq : q ≤ DBKZ_K) (hr1 : 1 ≤ r) (hrq : r < q)
    (hLB_pos : 0 < FP_L_B) (hLB_le_W : FP_L_B ≤ FP_L_W) (hLB_lt : 8 * FP_L_B < 2048)
    (hLmu_lt : 8 * FP_L_MU < 2048) (hMult_lt : 2 * DBKZ_K + 3 < 2048) (hConst_lt : 8 * (16 + 4 * DBKZ_K) < 4096)
    (hBu_lt : 2 ^ Bu < 2 ^ 63)
    (hPhi_fit : (Phi0 : Int) < 2 ^ (64 * FP_L_B - 1))
    (hret : 4096 + 4 * ret < 2 ^ 64) :
    ∀ (fuel : Nat) (u : Nat → Int) (B : Nat → Nat → Int) (s : State),
      euclidMeasure (u (r - 1)) (u r) ≤ fuel →
      (∀ t < q, (u t).natAbs < 2 ^ Bu) →
      primalPhi k a q u B ≤ Phi0 →
      (∀ t < q, rowMax k B (a + t) ≤ Phi0) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ep_w_lp) →
      FPRegs dlay.toFPLayout s →
      SDPtrs dlay s →
      rdW s (dlay.db + 0) = BitVec.ofNat 64 (4096 + 4 * ret) →
      rdW s (dlay.db + 24) = BitVec.ofNat 64 a →
      rdW s (dlay.db + 40) = BitVec.ofNat 64 r →
      (∀ t < q, rdW s (dlay.uAddr t) = BitVec.ofInt 64 (u t)) →
      (∀ row < k, ∀ c < k, getS s (dlay.bAddr row c) FP_L_B = B row c) →
      ∃ (sf : State) (u' : Nat → Int) (B' : Nat → Nat → Int),
        GuardedRunsLe regions s sf
          (25 + fuel * cyEuclidPrimalStep k) (25 + fuel * cyEuclidPrimalStep k) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ep_r_next) ∧
        FPRegs dlay.toFPLayout sf ∧
        MemExcept s sf (PrimalWMod dlay a q) ∧
        SameRowBlockSpan a q (toFinRow k B) (toFinRow k B') ∧
        (∀ c < k, ∑ t ∈ Finset.range q, u' t * B' (a + t) c = ∑ t ∈ Finset.range q, u t * B (a + t) c) ∧
        u' r = 0 ∧
        (∀ t < q, t ≠ r - 1 → t ≠ r → u' t = u t) ∧
        (u' (r - 1) = 0 → u (r - 1) = 0 ∧ u r = 0) ∧
        (∀ t < q, (u' t).natAbs < 2 ^ Bu) ∧
        primalPhi k a q u' B' ≤ Phi0 ∧
        (∀ t < q, rowMax k B' (a + t) ≤ Phi0) ∧
        (∀ t < q, rdW sf (dlay.uAddr t) = BitVec.ofInt 64 (u' t)) ∧
        (∀ row < k, ∀ c < k, getS sf (dlay.bAddr row c) FP_L_B = B' row c) := by
  have hN_lt : FP_N < 2 ^ 20 := by decide
  have hkN := dlay.hkN
  have hdb_lt := dlay.db_lt_pow64
  have hu_lt64 : dlay.uBase + 8 * DBKZ_K < 2 ^ 64 := by
    have := dlay.hsd_lt; unfold sdExtraWords at this; simp only [FPSlideDualLayout.uBase, FPSlideDualLayout.db]; omega
  have hdb3 := dlay.dbHdr_ok.toRead.word (show 3 < 52 by decide)
  have hdb5 := dlay.dbHdr_ok.toRead.word (show 5 < 52 by decide)
  have hdb8 := dlay.dbHdr_ok.toRead.word (show 8 < 52 by decide)
  have hur_ok := dlay.uArr_ok.word (by omega : r < DBKZ_K)
  have hum_ok := dlay.uArr_ok.word (by omega : r - 1 < DBKZ_K)
  have hur_rd := dlay.uArr_ok.toRead.word (by omega : r < DBKZ_K)
  have hum_rd := dlay.uArr_ok.toRead.word (by omega : r - 1 < DBKZ_K)
  have haddr_prev : dlay.uAddr r - 8 = dlay.uAddr (r - 1) := by
    simp only [FPSlideDualLayout.uAddr]; omega
  have hdisj_db_u : ∀ off < 192, ∀ t < DBKZ_K, dlay.db + off ≠ dlay.uAddr t := fun off hoff t _ => by
    simp only [FPSlideDualLayout.uAddr, FPSlideDualLayout.uBase]; omega
  have hdisj_b_u : ∀ row < k, ∀ c < k, ∀ j < FP_L_B, ∀ t < DBKZ_K,
      dlay.bAddr row c + 8 * j ≠ dlay.uAddr t := fun row hrow c hc j hj t _ => by
    have h1 := dlay.enumEnd_eq; have h2 := dlay.sbEnd_eq
    have hcol : c * (8 * FP_L_B) + 8 * j < dlay.bStride := by
      have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
      have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
      have hs : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
      omega
    have hrow_end : row * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hrow
    simp only [FPLayout.bAddr, FPLayout.btmpBase, FPLayout.dBase, FPLayout.rBase,
      FPLayout.muRowBase, FPLayout.muBase, FPLayout.sbEnd, EnumLayout.eb,
      FPSlideDualLayout.db, FPSlideDualLayout.uAddr, FPSlideDualLayout.uBase] at h1 h2 ⊢
    omega
  intro fuel
  induction fuel with
  | zero =>
    intro u B s hmeas hu_b hphi hrmax hpc hregs hptrs hra_w ha_w hr_w hu_w hB
    have hur0 : u r = 0 := by
      by_contra hne
      unfold euclidMeasure at hmeas; rw [if_neg hne] at hmeas
      split_ifs at hmeas <;> omega
    obtain ⟨s1, r1, hpc1, hm1, _, hx5_1, hr1⟩ := call_load_db dlay (idx := 1979) (by omega) hpc dec_1979
      (pc_jal_bwd (idx := 1979) (off := 2096864) (target := 1907) (by decide) (by decide) (by omega) (by omega)) hregs
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 1980) (addr := dlay.db + 40)
      (by omega) hpc1 dec_1980
      (by rw [hx5_1, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5.1 hdb5.2.1 hdb5.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (idx := 1981) (addr := dlay.db + 64)
      (by omega) hpc2 dec_1981
      (by rw [hr2 .x5 (by decide), hx5_1, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hdb8.1 hdb8.2.1 hdb8.2.2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx29_4, hr4⟩ := step_slli3_nat_ex (idx := 1982) (by omega) hpc3 dec_1982
      (by rw [hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, hr_w]) (by omega) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx30_5, hr5⟩ := step_add_nat_ex (idx := 1983) (by omega) hpc4 dec_1983
      (by rw [hr4 .x7 (by decide), hx7_3, rdW_of_mem_eq (hm2.trans hm1), hptrs.hpu]) hx29_4 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx31_6, hr6⟩ := step_ld_ex (idx := 1984) (addr := dlay.uAddr r)
      (by omega) hpc5 dec_1984
      (by rw [hx30_5, sext12_zero, BitVec.add_zero]; rfl) hur_rd.1 hur_rd.2.1 hur_rd.2.2 (by decide)
    have hm6s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
    have hx31_zero : s6.getReg .x31 = s6.getReg .x0 := by
      rw [hx31_6, rdW_of_mem_eq (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))), hu_w r hrq, hur0, getReg_x0]; rfl
    obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_beq_ex (idx := 1985) (target := lbl_ep_r_next)
      (by omega) hpc6 dec_1985 (Or.inl ⟨hx31_zero, pc_branch_fwd (off := 116) (by decide) (by simp [lbl_ep_r_next])⟩)
    have hm7s : s7.mem = s.mem := hm7.trans hm6s
    have hregs7 : FPRegs dlay.toFPLayout s7 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 ∧ reg ≠ .x29 ∧ reg ≠ .x30 ∧ reg ≠ .x31 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr7 reg).trans ((hr6 reg hne_r.2.2.2.2.2.2).trans ((hr5 reg hne_r.2.2.2.2.2.1).trans
        ((hr4 reg hne_r.2.2.2.2.1).trans ((hr3 reg hne_r.2.2.1).trans ((hr2 reg hne_r.2.2.2.1).trans
          (hr1 reg (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) hne_r.1 hne_r.2.1))))))) hregs
    have r_all : GuardedRunsLe regions s s7 25 25 :=
      ((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
        (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).mono (by omega) (by omega)
    exact ⟨s7, u, B, r_all.mono (by omega) (by omega), hpc7, hregs7, MemExcept.of_mem_eq hm7s _,
      sameRowBlockSpan_refl _, fun _ _ => rfl, hur0, fun _ _ _ _ => rfl, fun h => ⟨h, hur0⟩, hu_b, hphi, hrmax,
      fun t ht => (rdW_of_mem_eq hm7s _).trans (hu_w t ht),
      fun row hrow c hc => (getS_of_mem_eq hm7s _ _).trans (hB row hrow c hc)⟩
  | succ fuel' ih =>
    intro u B s hmeas hu_b hphi hrmax hpc hregs hptrs hra_w ha_w hr_w hu_w hB
    -- Step 1946..1960: calc_db, load r, uBase, ur = u[r]
    obtain ⟨s1, r1, hpc1, hm1, _, hx5_1, hr1⟩ := call_load_db dlay (idx := 1979) (by omega) hpc dec_1979
      (pc_jal_bwd (idx := 1979) (off := 2096864) (target := 1907) (by decide) (by decide) (by omega) (by omega)) hregs
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 1980) (addr := dlay.db + 40)
      (by omega) hpc1 dec_1980
      (by rw [hx5_1, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5.1 hdb5.2.1 hdb5.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (idx := 1981) (addr := dlay.db + 64)
      (by omega) hpc2 dec_1981
      (by rw [hr2 .x5 (by decide), hx5_1, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hdb8.1 hdb8.2.1 hdb8.2.2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx29_4, hr4⟩ := step_slli3_nat_ex (idx := 1982) (by omega) hpc3 dec_1982
      (by rw [hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, hr_w]) (by omega) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx30_5, hr5⟩ := step_add_nat_ex (idx := 1983) (by omega) hpc4 dec_1983
      (by rw [hr4 .x7 (by decide), hx7_3, rdW_of_mem_eq (hm2.trans hm1), hptrs.hpu]) hx29_4 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx31_6, hr6⟩ := step_ld_ex (idx := 1984) (addr := dlay.uAddr r)
      (by omega) hpc5 dec_1984
      (by rw [hx30_5, sext12_zero, BitVec.add_zero]; rfl) hur_rd.1 hur_rd.2.1 hur_rd.2.2 (by decide)
    have hm6s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
    have hregs6 : FPRegs dlay.toFPLayout s6 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 ∧ reg ≠ .x29 ∧ reg ≠ .x30 ∧ reg ≠ .x31 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr6 reg hne_r.2.2.2.2.2.2).trans ((hr5 reg hne_r.2.2.2.2.2.1).trans
        ((hr4 reg hne_r.2.2.2.2.1).trans ((hr3 reg hne_r.2.2.1).trans ((hr2 reg hne_r.2.2.2.1).trans
          (hr1 reg (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) hne_r.1 hne_r.2.1)))))) hregs
    have hx5_6 : s6.getReg .x5 = BitVec.ofNat 64 dlay.db := by
      rw [hr6 .x5 (by decide), hr5 .x5 (by decide), hr4 .x5 (by decide), hr3 .x5 (by decide),
          hr2 .x5 (by decide), hx5_1]
    have hx28_6 : s6.getReg .x28 = BitVec.ofNat 64 r := by
      rw [hr6 .x28 (by decide), hr5 .x28 (by decide), hr4 .x28 (by decide), hr3 .x28 (by decide),
          hx28_2, rdW_of_mem_eq hm1, hr_w]
    have hx30_6 : s6.getReg .x30 = BitVec.ofNat 64 (dlay.uAddr r) := by
      rw [hr6 .x30 (by decide), hx30_5]; rfl
    have hx31_6_eq : s6.getReg .x31 = BitVec.ofInt 64 (u r) := by
      rw [hx31_6, rdW_of_mem_eq (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))), hu_w r hrq]
    have r_pre6 : GuardedRunsLe regions s s6 22 22 :=
      (((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
        (GuardedRunsLe.of_exact r6)).mono (by omega) (by omega)
    by_cases hur0 : u r = 0
    · -- Exit immediately via 1961 -> ep_r_next
      have hx31_z : s6.getReg .x31 = s6.getReg .x0 := by rw [hx31_6_eq, hur0, getReg_x0]; rfl
      obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_beq_ex (idx := 1985) (target := lbl_ep_r_next)
        (by omega) hpc6 dec_1985 (Or.inl ⟨hx31_z, pc_branch_fwd (off := 116) (by decide) (by simp [lbl_ep_r_next])⟩)
      exact ⟨s7, u, B, (r_pre6.thenDo (GuardedRunsLe.of_exact r7)).mono (by omega) (by omega),
        hpc7, FPRegs.of_sregs (fun reg _ => hr7 reg) hregs6, MemExcept.of_mem_eq (hm7.trans hm6s) _,
        sameRowBlockSpan_refl _, fun _ _ => rfl, hur0, fun _ _ _ _ => rfl, fun h => ⟨h, hur0⟩, hu_b, hphi, hrmax,
        fun t ht => (rdW_of_mem_eq (hm7.trans hm6s) _).trans (hu_w t ht),
        fun row hrow c hc => (getS_of_mem_eq (hm7.trans hm6s) _ _).trans (hB row hrow c hc)⟩
    · -- ur != 0: fall through 1961, load um = u[r-1] at 1962
      have hur_b := hu_b r hrq
      have hum_b := hu_b (r - 1) (by omega)
      have hx31_nz : s6.getReg .x31 ≠ s6.getReg .x0 := by
        rw [hx31_6_eq, getReg_x0]; intro hc
        have ht := congrArg BitVec.toInt hc
        rw [bv64_toInt_ofInt (by omega) (by omega), BitVec.toInt_zero] at ht
        exact hur0 ht
      obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_beq_ex (idx := 1985) (target := 1986)
        (by omega) hpc6 dec_1985 (Or.inr ⟨hx31_nz, rfl⟩)
      obtain ⟨s8, r8, hpc8, hm8, hx29_8, hr8⟩ := step_ld_ex (idx := 1986) (addr := dlay.uAddr (r - 1))
        (by omega) hpc7 dec_1986
        (by rw [hr7 .x30, hx30_6, show (4088 : BitVec 12) = BitVec.ofNat 12 (4096 - 8) from rfl,
                bv64_add_sext12_neg_nat (by decide) (by decide) (by simp [FPSlideDualLayout.uAddr]; omega)
                  (by simp [FPSlideDualLayout.uAddr]; omega), haddr_prev])
        hum_rd.1 hum_rd.2.1 hum_rd.2.2 (by decide)
      have hm8s : s8.mem = s.mem := hm8.trans (hm7.trans hm6s)
      have hregs8 : FPRegs dlay.toFPLayout s8 := FPRegs.of_sregs (fun reg hreg =>
        (hr8 reg (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hr7 reg)) hregs6
      have hx29_8_eq : s8.getReg .x29 = BitVec.ofInt 64 (u (r - 1)) := by
        rw [hx29_8, rdW_of_mem_eq (hm7.trans hm6s), hu_w (r - 1) (by omega)]
      have hx5_8 : s8.getReg .x5 = BitVec.ofNat 64 dlay.db := (hr8 .x5 (by decide)).trans ((hr7 .x5).trans hx5_6)
      have hx28_8 : s8.getReg .x28 = BitVec.ofNat 64 r := (hr8 .x28 (by decide)).trans ((hr7 .x28).trans hx28_6)
      have hx30_8 : s8.getReg .x30 = BitVec.ofNat 64 (dlay.uAddr r) := (hr8 .x30 (by decide)).trans ((hr7 .x30).trans hx30_6)
      have hx31_8 : s8.getReg .x31 = BitVec.ofInt 64 (u r) := (hr8 .x31 (by decide)).trans ((hr7 .x31).trans hx31_6_eq)
      -- Helper for the `ep_swap` (1983..1989) tail shared by `um = 0` and `|ur| < |um|`!
      have hdo_swap : ∀ (ssw : State),
          (u (r - 1) = 0 ∨ (u r).natAbs < (u (r - 1)).natAbs) →
          ssw.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ep_swap) →
          ssw.mem = s.mem →
          FPRegs dlay.toFPLayout ssw →
          ssw.getReg .x5 = BitVec.ofNat 64 dlay.db →
          ssw.getReg .x28 = BitVec.ofNat 64 r →
          ssw.getReg .x29 = BitVec.ofInt 64 (u (r - 1)) →
          ssw.getReg .x30 = BitVec.ofNat 64 (dlay.uAddr r) →
          ssw.getReg .x31 = BitVec.ofInt 64 (u r) →
          ∃ (snext : State) (u1 : Nat → Int) (B1 : Nat → Nat → Int),
            GuardedRunsLe regions ssw snext (8 + cyDbRowSwap k) (8 + cyDbRowSwap k) ∧
            snext.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ep_w_lp) ∧
            FPRegs dlay.toFPLayout snext ∧
            MemExcept ssw snext (PrimalWMod dlay a q) ∧
            SameRowBlockSpan a q (toFinRow k B) (toFinRow k B1) ∧
            (∀ c < k, ∑ t ∈ Finset.range q, u1 t * B1 (a + t) c = ∑ t ∈ Finset.range q, u t * B (a + t) c) ∧
            euclidMeasure (u1 (r - 1)) (u1 r) ≤ fuel' ∧
            (∀ t < q, t ≠ r - 1 → t ≠ r → u1 t = u t) ∧
            (u1 (r - 1) = 0 → u1 r = 0 → u (r - 1) = 0 ∧ u r = 0) ∧
            (∀ t < q, (u1 t).natAbs < 2 ^ Bu) ∧
            primalPhi k a q u1 B1 ≤ Phi0 ∧
            (∀ t < q, rowMax k B1 (a + t) ≤ Phi0) ∧
            (∀ t < q, rdW snext (dlay.uAddr t) = BitVec.ofInt 64 (u1 t)) ∧
            (∀ row < k, ∀ c < k, getS snext (dlay.bAddr row c) FP_L_B = B1 row c) := by
        intro ssw hsw_cond hpc_sw hmsw hregsw hx5sw hx28sw hx29sw hx30sw hx31sw
        obtain ⟨sw1, rw1, hpcw1, hsdw1_eq, hsdw1_ne, hrw1⟩ := step_sd_ex (idx := 2007) (addr := dlay.uAddr (r - 1))
          (by omega) hpc_sw dec_2007
          (by rw [hx30sw, show (4088 : BitVec 12) = BitVec.ofNat 12 (4096 - 8) from rfl,
                  bv64_add_sext12_neg_nat (by decide) (by decide) (by simp [FPSlideDualLayout.uAddr]; omega)
                    (by simp [FPSlideDualLayout.uAddr]; omega), haddr_prev])
          hum_ok.1 hum_ok.2.1 hum_ok.2.2
        obtain ⟨sw2, rw2, hpcw2, hsdw2_eq, hsdw2_ne, hrw2⟩ := step_sd_ex (idx := 2008) (addr := dlay.uAddr r)
          (by omega) hpcw1 dec_2008
          (by rw [hrw1 .x30, hx30sw, sext12_zero, BitVec.add_zero])
          hur_ok.1 hur_ok.2.1 hur_ok.2.2
        obtain ⟨sw3, rw3, hpcw3, hmw3, hx6w3, hrw3⟩ := step_ld_ex (idx := 2009) (addr := dlay.db + 24)
          (by omega) hpcw2 dec_2009
          (by rw [hrw2 .x5, hrw1 .x5, hx5sw, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl,
                  bv64_add_sext12_nat (by decide)])
          hdb3.1 hdb3.2.1 hdb3.2.2 (by decide)
        obtain ⟨sw4, rw4, hpcw4, hmw4, hx11w4, hrw4⟩ := step_add_nat_ex (idx := 2010) (by omega) hpcw3 dec_2010
          (by rw [hx6w3, hsdw2_ne _ (by omega) (hdisj_db_u 24 (by omega) r (by omega)),
                  hsdw1_ne _ (by omega) (hdisj_db_u 24 (by omega) (r - 1) (by omega)),
                  rdW_of_mem_eq hmsw, ha_w])
          (by rw [hrw3 .x28 (by decide), hrw2 .x28, hrw1 .x28, hx28sw]) (by decide)
        obtain ⟨sw5, rw5, hpcw5, hmw5, hx10w5, hrw5⟩ := step_addi_neg1_ex (idx := 2011) (by omega) hpcw4 dec_2011
          hx11w4 (by omega) (by omega) (by decide)
        obtain ⟨sw6, rw6, hpcw6, hmw6, hx1w6, hrw6⟩ := step_jal_ex (idx := 2012) (target := lbl_db_row_swap)
          (by omega) hpcw5 dec_2012 (pc_jal_bwd (off := 2096392) (by decide) (by decide) (by omega) (by simp [lbl_db_row_swap])) (by decide)
        have hregsw6 : FPRegs dlay.toFPLayout sw6 := FPRegs.of_sregs (fun reg hreg => by
          have hne_r : reg ≠ .x1 ∧ reg ≠ .x6 ∧ reg ≠ .x10 ∧ reg ≠ .x11 := by
            rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrw6 reg hne_r.1).trans ((hrw5 reg hne_r.2.2.1).trans ((hrw4 reg hne_r.2.2.2).trans
            ((hrw3 reg hne_r.2.1).trans ((hrw2 reg).trans (hrw1 reg)))))) hregsw
        have hmem_sw6 : MemExcept ssw sw6 (fun addr => addr = dlay.uAddr (r - 1) ∨ addr = dlay.uAddr r) :=
          fun addr hlt hne => by
            rw [rdW_of_mem_eq (hmw6.trans (hmw5.trans (hmw4.trans hmw3))),
                hsdw2_ne addr hlt (fun h => hne (Or.inr h)), hsdw1_ne addr hlt (fun h => hne (Or.inl h))]
        have hBsw6 : ∀ row < k, ∀ c < k, getS sw6 (dlay.bAddr row c) FP_L_B = B row c := fun row hrow c hc => by
          refine (getS_congr fun j hj => hmem_sw6 _ (by
            have := ((dlay.bAddr_ok hrow hc).word hj).1; unfold MEMORY_BYTES at this; omega) (by
              rintro (h | h)
              · exact hdisj_b_u row hrow c hc j hj (r - 1) (by omega) h
              · exact hdisj_b_u row hrow c hc j hj r (by omega) h)).trans ?_
          rw [getS_of_mem_eq hmsw]; exact hB row hrow c hc
        obtain ⟨sw7, rw7, hpcw7, hregsw7, hmemw7, hBsw7⟩ := run_db_row_swap dlay.toFPLayout B
          (r1 := a + r - 1) (r2 := a + r) (ret := 2013) (by omega) (by omega) (by omega) dlay.bBase_end_lt63 (by omega)
          hpcw6 hregsw6 hx1w6 (by rw [hrw6 .x10 (by decide), hx10w5])
          (by rw [hrw6 .x11 (by decide), hrw5 .x11 (by decide), hx11w4]) hBsw6
        obtain ⟨sw8, rw8, hpcw8, hmw8, hrw8⟩ := step_j_ex (idx := 2013) (target := lbl_ep_w_lp)
          (by omega) hpcw7 dec_2013 (pc_jal_bwd (off := 2097016) (by decide) (by decide) (by omega) (by simp [lbl_ep_w_lp]))
        have r_sw_all : GuardedRunsLe regions ssw sw8 (8 + cyDbRowSwap k) (8 + cyDbRowSwap k) :=
          (((((((GuardedRunsLe.of_exact rw1).thenDo (GuardedRunsLe.of_exact rw2)).thenDo
            (GuardedRunsLe.of_exact rw3)).thenDo (GuardedRunsLe.of_exact rw4)).thenDo
            (GuardedRunsLe.of_exact rw5)).thenDo (GuardedRunsLe.of_exact rw6)).thenDo
            (rw7.thenDo (GuardedRunsLe.of_exact rw8))).mono (by omega) (by omega)
        let u1 : Nat → Int := fun t => if t = r - 1 then u r else if t = r then u (r - 1) else u t
        let B1 : Nat → Nat → Int := swapRow B (a + r - 1) (a + r)
        have hmem_all : MemExcept ssw sw8 (PrimalWMod dlay a q) := by
          refine (hmem_sw6.mono fun addr ha => ?_).trans
            ((hmemw7.trans (MemExcept.of_mem_eq hmw8 _)).mono fun addr ha => ?_)
          · unfold PrimalWMod InRange; rcases ha with rfl | rfl <;>
              exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp only [FPSlideDualLayout.uAddr]; omega,
                by simp only [FPSlideDualLayout.uAddr]; omega⟩)))
          · unfold PrimalWMod InRange at ha ⊢
            have hge1 : a * dlay.bStride ≤ (a + r - 1) * dlay.bStride := Nat.mul_le_mul_right _ (by omega)
            have hle1 : (a + r - 1) * dlay.bStride + dlay.bStride ≤ (a + q) * dlay.bStride := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
            have hge2 : a * dlay.bStride ≤ (a + r) * dlay.bStride := Nat.mul_le_mul_right _ (by omega)
            have hle2 : (a + r) * dlay.bStride + dlay.bStride ≤ (a + q) * dlay.bStride := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
            rcases ha with h | h
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        have hsum_eq : ∀ c < k, ∑ t ∈ Finset.range q, u1 t * B1 (a + t) c =
            ∑ t ∈ Finset.range q, u t * B (a + t) c := fun c _ => by
          have hmem_m : r - 1 ∈ Finset.range q := Finset.mem_range.mpr (by omega)
          have hmem_r : r ∈ Finset.range q := Finset.mem_range.mpr hrq
          have hne_mr : r - 1 ≠ r := by omega
          let f := fun t => u t * B (a + t) c
          let f1 := fun t => u1 t * B1 (a + t) c
          have hpair : f1 (r - 1) + f1 r = f (r - 1) + f r := by
            simp only [f, f1, u1, B1, swapRow, show a + (r - 1) = a + r - 1 by omega,
              show r ≠ r - 1 by omega, show a + r ≠ a + r - 1 by omega, ↓reduceIte]
            ring
          have hother : ∀ t ∈ (Finset.range q).erase r |>.erase (r - 1), f1 t = f t := fun t ht => by
            have ht1 := (Finset.mem_erase.mp ht).1
            have ht2 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
            simp only [f, f1, u1, B1, swapRow]
            rw [if_neg ht1, if_neg ht2, if_neg (by omega), if_neg (by omega)]
          have hs1 : ∑ t ∈ Finset.range q, f1 t =
              f1 (r - 1) + f1 r + ∑ t ∈ ((Finset.range q).erase r).erase (r - 1), f1 t := by
            rw [← Finset.add_sum_erase _ _ hmem_r,
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_mr, hmem_m⟩)]; ring
          have hs0 : ∑ t ∈ Finset.range q, f t =
              f (r - 1) + f r + ∑ t ∈ ((Finset.range q).erase r).erase (r - 1), f t := by
            rw [← Finset.add_sum_erase _ _ hmem_r,
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_mr, hmem_m⟩)]; ring
          rw [hs1, hs0, hpair, Finset.sum_congr rfl hother]
        have hphi1 : primalPhi k a q u1 B1 ≤ Phi0 := by
          have heq_phi : primalPhi k a q u1 B1 = primalPhi k a q u B := by
            unfold primalPhi
            have hmem_m : r - 1 ∈ Finset.range q := Finset.mem_range.mpr (by omega)
            have hmem_r : r ∈ Finset.range q := Finset.mem_range.mpr hrq
            have hne_mr : r - 1 ≠ r := by omega
            let g := fun t => (u t).natAbs * rowMax k B (a + t)
            let g1 := fun t => (u1 t).natAbs * rowMax k B1 (a + t)
            have hpair : g1 (r - 1) + g1 r = g (r - 1) + g r := by
              simp only [g, g1, u1, B1, rowMax_swap_eq, show a + (r - 1) = a + r - 1 by omega,
                show r ≠ r - 1 by omega, show a + r ≠ a + r - 1 by omega, ↓reduceIte]
              ring
            have hother : ∀ t ∈ ((Finset.range q).erase r).erase (r - 1), g1 t = g t := fun t ht => by
              have ht1 := (Finset.mem_erase.mp ht).1
              have ht2 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
              simp only [g, g1, u1, B1, rowMax_swap_eq]
              rw [if_neg ht1, if_neg ht2, if_neg (by omega), if_neg (by omega)]
            have hs1 : ∑ t ∈ Finset.range q, g1 t =
                g1 (r - 1) + g1 r + ∑ t ∈ ((Finset.range q).erase r).erase (r - 1), g1 t := by
              rw [← Finset.add_sum_erase _ _ hmem_r,
                  ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_mr, hmem_m⟩)]; ring
            have hs0 : ∑ t ∈ Finset.range q, g t =
                g (r - 1) + g r + ∑ t ∈ ((Finset.range q).erase r).erase (r - 1), g t := by
              rw [← Finset.add_sum_erase _ _ hmem_r,
                  ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_mr, hmem_m⟩)]; ring
            rw [hs1, hs0, hpair, Finset.sum_congr rfl hother]
          omega
        have hrmax1 : ∀ t < q, rowMax k B1 (a + t) ≤ Phi0 := fun t ht => by
          simp only [B1, rowMax_swap_eq]
          split_ifs with h1 h2
          · exact hrmax r hrq
          · rw [show a + r - 1 = a + (r - 1) by omega]; exact hrmax (r - 1) (by omega)
          · exact hrmax t ht
        have hmeas1 : euclidMeasure (u1 (r - 1)) (u1 r) ≤ fuel' := by
          have hu1m : u1 (r - 1) = u r := by simp only [u1, ↓reduceIte]
          have hu1r : u1 r = u (r - 1) := by simp only [u1, if_neg (show r ≠ r - 1 by omega), ↓reduceIte]
          rw [hu1m, hu1r]
          rcases hsw_cond with hum0 | hlt_abs
          · rw [hum0]; simp only [euclidMeasure, if_pos rfl]; exact Nat.zero_le _
          · have hum_nz : u (r - 1) ≠ 0 := by intro hc; rw [hc] at hlt_abs; simp at hlt_abs
            have hnotlt : ¬ (u (r - 1)).natAbs < (u r).natAbs := by omega
            have hm0 := hmeas
            unfold euclidMeasure at hm0 ⊢
            rw [if_neg hur0, if_neg hum_nz, if_pos hlt_abs] at hm0
            rw [if_neg hum_nz, if_neg hur0, if_neg hnotlt]
            omega
        have hu8_eq : ∀ t < q, rdW sw8 (dlay.uAddr t) = BitVec.ofInt 64 (u1 t) := fun t ht => by
          have hdisj_u_row : ¬ (InRange (dlay.uAddr t) (dlay.bBase + (a + r - 1) * dlay.bStride)
              (dlay.bBase + (a + r - 1) * dlay.bStride + dlay.bStride) ∨
              InRange (dlay.uAddr t) (dlay.bBase + (a + r) * dlay.bStride)
              (dlay.bBase + (a + r) * dlay.bStride + dlay.bStride)) := by
            have h1 := dlay.enumEnd_eq; have h2 := dlay.sbEnd_eq
            have hle1 : (a + r - 1) * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
            have hle2 : (a + r) * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
            unfold InRange
            simp only [FPSlideDualLayout.uAddr, FPSlideDualLayout.uBase, FPSlideDualLayout.db, EnumLayout.eb,
              FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
              FPLayout.dBase, FPLayout.btmpBase] at h1 h2 ⊢
            rintro (h | h) <;> omega
          rw [rdW_of_mem_eq hmw8, hmemw7 _ (by simp only [FPSlideDualLayout.uAddr]; omega) hdisj_u_row,
              rdW_of_mem_eq (hmw6.trans (hmw5.trans (hmw4.trans hmw3)))]
          simp only [u1]
          by_cases htm : t = r - 1
          · rw [htm, if_pos rfl, hsdw2_ne _ (by simp only [FPSlideDualLayout.uAddr]; omega)
              (by simp only [FPSlideDualLayout.uAddr]; omega), hsdw1_eq, hx31sw]
          · rw [if_neg htm]
            by_cases htr : t = r
            · rw [htr, if_pos rfl, hsdw2_eq, hrw1 .x29, hx29sw]
            · rw [if_neg htr, hsdw2_ne _ (by simp only [FPSlideDualLayout.uAddr]; omega) (by simp only [FPSlideDualLayout.uAddr]; omega),
                  hsdw1_ne _ (by simp only [FPSlideDualLayout.uAddr]; omega) (by simp only [FPSlideDualLayout.uAddr]; omega),
                  rdW_of_mem_eq hmsw, hu_w t ht]
        exact ⟨sw8, u1, B1, r_sw_all, hpcw8, FPRegs.of_sregs (fun reg _ => hrw8 reg) hregsw7,
          hmem_all, sameRowBlockSpan_swap (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          hsum_eq, hmeas1,
          fun t _ h1 h2 => by simp [u1, h1, h2],
          fun h1 h2 => by simp [u1, show r ≠ r - 1 by omega] at h1 h2; exact ⟨h2, h1⟩,
          fun t ht => by simp only [u1]; split_ifs <;> [exact hu_b r hrq; exact hu_b (r - 1) (by omega); exact hu_b t ht],
          hphi1, hrmax1, hu8_eq, fun row hrow c hc => (getS_of_mem_eq hmw8 _ _).trans (hBsw7 row hrow c hc)⟩
      -- Helper to finish via IH once we have a single step back to `lbl_ep_w_lp`!
      have hfinish : ∀ (snext : State) (u1 : Nat → Int) (B1 : Nat → Nat → Int),
          GuardedRunsLe regions s snext (cyEuclidPrimalStep k) (cyEuclidPrimalStep k) →
          snext.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ep_w_lp) →
          FPRegs dlay.toFPLayout snext →
          MemExcept s snext (PrimalWMod dlay a q) →
          SameRowBlockSpan a q (toFinRow k B) (toFinRow k B1) →
          (∀ c < k, ∑ t ∈ Finset.range q, u1 t * B1 (a + t) c = ∑ t ∈ Finset.range q, u t * B (a + t) c) →
          euclidMeasure (u1 (r - 1)) (u1 r) ≤ fuel' →
          (∀ t < q, t ≠ r - 1 → t ≠ r → u1 t = u t) →
          (u1 (r - 1) = 0 → u1 r = 0 → u (r - 1) = 0 ∧ u r = 0) →
          (∀ t < q, (u1 t).natAbs < 2 ^ Bu) →
          primalPhi k a q u1 B1 ≤ Phi0 →
          (∀ t < q, rowMax k B1 (a + t) ≤ Phi0) →
          (∀ t < q, rdW snext (dlay.uAddr t) = BitVec.ofInt 64 (u1 t)) →
          (∀ row < k, ∀ c < k, getS snext (dlay.bAddr row c) FP_L_B = B1 row c) →
          ∃ (sf : State) (u' : Nat → Int) (B' : Nat → Nat → Int),
            GuardedRunsLe regions s sf
              (25 + (fuel' + 1) * cyEuclidPrimalStep k) (25 + (fuel' + 1) * cyEuclidPrimalStep k) ∧
            sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ep_r_next) ∧
            FPRegs dlay.toFPLayout sf ∧
            MemExcept s sf (PrimalWMod dlay a q) ∧
            SameRowBlockSpan a q (toFinRow k B) (toFinRow k B') ∧
            (∀ c < k, ∑ t ∈ Finset.range q, u' t * B' (a + t) c = ∑ t ∈ Finset.range q, u t * B (a + t) c) ∧
            u' r = 0 ∧
            (∀ t < q, t ≠ r - 1 → t ≠ r → u' t = u t) ∧
            (u' (r - 1) = 0 → u (r - 1) = 0 ∧ u r = 0) ∧
            (∀ t < q, (u' t).natAbs < 2 ^ Bu) ∧
            primalPhi k a q u' B' ≤ Phi0 ∧
            (∀ t < q, rowMax k B' (a + t) ≤ Phi0) ∧
            (∀ t < q, rdW sf (dlay.uAddr t) = BitVec.ofInt 64 (u' t)) ∧
            (∀ row < k, ∀ c < k, getS sf (dlay.bAddr row c) FP_L_B = B' row c) := by
        intro snext u1 B1 r_step hpc_n hregs_n hmem_n hblk1 hsum1 hmeas1 hoth1 hnz1 hub1 hphi1 hrm1 hu1_w hB1
        have hdisj_db_all : ∀ off < 192, ¬ PrimalWMod dlay a q (dlay.db + off) := by
          intro off hoff hm
          have he := dlay.enumEnd_eq; have hs := dlay.sbEnd_eq
          have hstr_k : (a + q) * dlay.bStride ≤ k * dlay.bStride := Nat.mul_le_mul_right _ haq
          unfold PrimalWMod InRange at hm
          simp only [FPSlideDualLayout.uBase, FPSlideDualLayout.db, EnumLayout.eb, FPLayout.sbEnd,
            FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase,
            FPLayout.slot, FPLayout.tb] at he hs hm
          rcases hm with h|h|h|h|h <;> omega
        have hptrs_n : SDPtrs dlay snext := {
          hpu   := (hmem_n _ (by omega) (hdisj_db_all 64 (by omega))).trans hptrs.hpu
          hpdsb := (hmem_n _ (by omega) (hdisj_db_all 72 (by omega))).trans hptrs.hpdsb
          hpdd  := (hmem_n _ (by omega) (hdisj_db_all 80 (by omega))).trans hptrs.hpdd
          hpdmu := (hmem_n _ (by omega) (hdisj_db_all 88 (by omega))).trans hptrs.hpdmu
          hpdeb := (hmem_n _ (by omega) (hdisj_db_all 96 (by omega))).trans hptrs.hpdeb
          hpeb0 := (hmem_n _ (by omega) (hdisj_db_all 104 (by omega))).trans hptrs.hpeb0
          hs0   := (hmem_n _ (by omega) (hdisj_db_all 112 (by omega))).trans hptrs.hs0
          hs3   := (hmem_n _ (by omega) (hdisj_db_all 120 (by omega))).trans hptrs.hs3
          hs4   := (hmem_n _ (by omega) (hdisj_db_all 128 (by omega))).trans hptrs.hs4
          hs5   := (hmem_n _ (by omega) (hdisj_db_all 136 (by omega))).trans hptrs.hs5
          hs6   := (hmem_n _ (by omega) (hdisj_db_all 144 (by omega))).trans hptrs.hs6
          hs7   := (hmem_n _ (by omega) (hdisj_db_all 152 (by omega))).trans hptrs.hs7
          hs8   := (hmem_n _ (by omega) (hdisj_db_all 160 (by omega))).trans hptrs.hs8
          hs9   := (hmem_n _ (by omega) (hdisj_db_all 168 (by omega))).trans hptrs.hs9
          hs10  := (hmem_n _ (by omega) (hdisj_db_all 176 (by omega))).trans hptrs.hs10
          hs11  := (hmem_n _ (by omega) (hdisj_db_all 184 (by omega))).trans hptrs.hs11
        }
        obtain ⟨sf, u', B', rf, hpcf, hregsf, hmemf, hblk2, hsum2, hur'0, hoth2, hnz2, hub2, hphi2, hrm2, hu'w, hBf⟩ :=
          ih u1 B1 snext hmeas1 hub1 hphi1 hrm1 hpc_n hregs_n hptrs_n
            ((hmem_n _ (by omega) (hdisj_db_all 0 (by omega))).trans hra_w)
            ((hmem_n _ (by omega) (hdisj_db_all 24 (by omega))).trans ha_w)
            ((hmem_n _ (by omega) (hdisj_db_all 40 (by omega))).trans hr_w) hu1_w hB1
        have hcy_step : (fuel' + 1) * cyEuclidPrimalStep k =
            fuel' * cyEuclidPrimalStep k + cyEuclidPrimalStep k := by ring
        exact ⟨sf, u', B', (r_step.thenDo rf).mono (by omega) (by omega), hpcf, hregsf,
          hmem_n.trans hmemf, sameRowBlockSpan_trans hblk1 hblk2,
          fun c hc => (hsum2 c hc).trans (hsum1 c hc), hur'0,
          fun t ht h1 h2 => (hoth2 t ht h1 h2).trans (hoth1 t ht h1 h2),
          fun h0 => let ⟨h1, h2⟩ := hnz2 h0; hnz1 h1 h2, hub2, hphi2, hrm2, hu'w, hBf⟩
      -- Dispatch on um = 0 vs um != 0 at PC 1963
      have r_pre8 : GuardedRunsLe regions s s8 24 24 :=
        ((r_pre6.thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).mono (by omega) (by omega)
      by_cases hum0 : u (r - 1) = 0
      · have hx29_z : s8.getReg .x29 = s8.getReg .x0 := by rw [hx29_8_eq, hum0, getReg_x0]; rfl
        obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_beq_ex (idx := 1987) (target := lbl_ep_swap)
          (by omega) hpc8 dec_1987 (Or.inl ⟨hx29_z, pc_branch_fwd (off := 80) (by decide) (by simp [lbl_ep_swap])⟩)
        obtain ⟨snext, u1, B1, rsw, hpcn, hregsn, hmemn, hblk1, hsum1, hmeas1, hoth1, hnz1, hub1, hphi1, hrm1, hu1w, hB1⟩ :=
          hdo_swap s9 (Or.inl hum0) hpc9 (hm9.trans hm8s) (FPRegs.of_sregs (fun reg _ => hr9 reg) hregs8)
            ((hr9 .x5).trans hx5_8) ((hr9 .x28).trans hx28_8) ((hr9 .x29).trans hx29_8_eq)
            ((hr9 .x30).trans hx30_8) ((hr9 .x31).trans hx31_8)
        exact hfinish snext u1 B1
          ((r_pre8.thenDo (GuardedRunsLe.of_exact r9)).thenDo rsw |>.mono
            (by unfold cyEuclidPrimalStep; omega) (by unfold cyEuclidPrimalStep; omega))
          hpcn hregsn ((MemExcept.of_mem_eq (hm9.trans hm8s) _).trans hmemn)
          hblk1 hsum1 hmeas1 hoth1 hnz1 hub1 hphi1 hrm1 hu1w hB1
      · -- um != 0: fall through 1963, compute |um| in x13 and |ur| in x14 (1964..1969)
        have hx29_nz : s8.getReg .x29 ≠ s8.getReg .x0 := by
          rw [hx29_8_eq, getReg_x0]; intro hc
          have ht := congrArg BitVec.toInt hc
          rw [bv64_toInt_ofInt (by omega) (by omega), BitVec.toInt_zero] at ht
          exact hum0 ht
        obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_beq_ex (idx := 1987) (target := 1988)
          (by omega) hpc8 dec_1987 (Or.inr ⟨hx29_nz, rfl⟩)
        obtain ⟨s10, r10, hpc10, hm10, hx13_10, hr10⟩ := step_mv_bv_ex (idx := 1988) (by omega) hpc9 dec_1988
          ((hr9 .x29).trans hx29_8_eq) (by decide)
        -- 1965..1966 -> 1967: x13 := BitVec.ofNat 64 (u (r - 1)).natAbs
        have habs_m : ∃ s11 : State, GuardedRunsLe regions s10 s11 2 2 ∧
            s11.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ep_abs1) ∧ s11.mem = s10.mem ∧
            s11.getReg .x13 = BitVec.ofNat 64 (u (r - 1)).natAbs ∧
            (∀ reg, reg ≠ .x13 → s11.getReg reg = s10.getReg reg) := by
          have hslt_m : BitVec.slt (s10.getReg .x13) (s10.getReg .x0) = true ↔ u (r - 1) < 0 := by
            rw [hx13_10, getReg_x0, BitVec.slt_iff_toInt_lt, BitVec.toInt_zero, bv64_toInt_ofInt (by omega) (by omega)]
          by_cases hm_neg : u (r - 1) < 0
          · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 1989) (target := 1990)
              (by omega) hpc10 dec_1989 (Or.inr ⟨hslt_m.mpr hm_neg, rfl⟩)
            obtain ⟨sb, rb, hpcb, hmb, hx13b, hrb⟩ := step_neg_int_ex (idx := 1990) (x := u (r - 1))
              (by omega) hpca dec_1990 ((hra .x13).trans hx13_10) (by decide)
            have hnat : BitVec.ofInt 64 (-u (r - 1)) = BitVec.ofNat 64 (u (r - 1)).natAbs := by
              rw [show (-u (r - 1)) = ((u (r - 1)).natAbs : Int) by omega, bv64_ofInt_natCast]
            exact ⟨sb, ((GuardedRunsLe.of_exact ra).thenDo (GuardedRunsLe.of_exact rb)).mono (by omega) (by omega),
              hpcb, hmb.trans hma, hx13b.trans hnat, fun reg hne => (hrb reg hne).trans (hra reg)⟩
          · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 1989) (target := lbl_ep_abs1)
              (by omega) hpc10 dec_1989 (Or.inl ⟨fun h => hm_neg (hslt_m.mp h), pc_branch_fwd (off := 8) (by decide) (by simp [lbl_ep_abs1])⟩)
            have hnat : BitVec.ofInt 64 (u (r - 1)) = BitVec.ofNat 64 (u (r - 1)).natAbs := by
              conv_lhs => rw [show u (r - 1) = ((u (r - 1)).natAbs : Int) by omega]
              rw [bv64_ofInt_natCast]
            exact ⟨sa, (GuardedRunsLe.of_exact ra).mono (by omega) (by omega), hpca, hma,
              (hra .x13).trans (hx13_10.trans hnat), fun reg _ => hra reg⟩
        obtain ⟨s11, r11, hpc11, hm11, hx13_11, hr11⟩ := habs_m
        obtain ⟨s12, r12, hpc12, hm12, hx14_12, hr12⟩ := step_mv_bv_ex (idx := 1991) (by omega) hpc11 dec_1991
          ((hr11 .x31 (by decide)).trans ((hr10 .x31 (by decide)).trans ((hr9 .x31).trans hx31_8))) (by decide)
        -- 1968..1969 -> 1970: x14 := BitVec.ofNat 64 (u r).natAbs
        have habs_r : ∃ s13 : State, GuardedRunsLe regions s12 s13 2 2 ∧
            s13.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ep_abs2) ∧ s13.mem = s12.mem ∧
            s13.getReg .x14 = BitVec.ofNat 64 (u r).natAbs ∧
            (∀ reg, reg ≠ .x14 → s13.getReg reg = s12.getReg reg) := by
          have hslt_r : BitVec.slt (s12.getReg .x14) (s12.getReg .x0) = true ↔ u r < 0 := by
            rw [hx14_12, getReg_x0, BitVec.slt_iff_toInt_lt, BitVec.toInt_zero, bv64_toInt_ofInt (by omega) (by omega)]
          by_cases hr_neg : u r < 0
          · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 1992) (target := 1993)
              (by omega) hpc12 dec_1992 (Or.inr ⟨hslt_r.mpr hr_neg, rfl⟩)
            obtain ⟨sb, rb, hpcb, hmb, hx14b, hrb⟩ := step_neg_int_ex (idx := 1993) (x := u r)
              (by omega) hpca dec_1993 ((hra .x14).trans hx14_12) (by decide)
            have hnat : BitVec.ofInt 64 (-u r) = BitVec.ofNat 64 (u r).natAbs := by
              rw [show (-u r) = ((u r).natAbs : Int) by omega, bv64_ofInt_natCast]
            exact ⟨sb, ((GuardedRunsLe.of_exact ra).thenDo (GuardedRunsLe.of_exact rb)).mono (by omega) (by omega),
              hpcb, hmb.trans hma, hx14b.trans hnat, fun reg hne => (hrb reg hne).trans (hra reg)⟩
          · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 1992) (target := lbl_ep_abs2)
              (by omega) hpc12 dec_1992 (Or.inl ⟨fun h => hr_neg (hslt_r.mp h), pc_branch_fwd (off := 8) (by decide) (by simp [lbl_ep_abs2])⟩)
            have hnat : BitVec.ofInt 64 (u r) = BitVec.ofNat 64 (u r).natAbs := by
              conv_lhs => rw [show u r = ((u r).natAbs : Int) by omega]
              rw [bv64_ofInt_natCast]
            exact ⟨sa, (GuardedRunsLe.of_exact ra).mono (by omega) (by omega), hpca, hma,
              (hra .x14).trans (hx14_12.trans hnat), fun reg _ => hra reg⟩
        obtain ⟨s13, r13, hpc13, hm13, hx14_13, hr13⟩ := habs_r
        have hm13s : s13.mem = s.mem := hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans hm8s))))
        have hregs13 : FPRegs dlay.toFPLayout s13 := FPRegs.of_sregs (fun reg hreg => by
          have hne_r : reg ≠ .x13 ∧ reg ≠ .x14 := by
            rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr13 reg hne_r.2).trans ((hr12 reg hne_r.2).trans ((hr11 reg hne_r.1).trans
            ((hr10 reg hne_r.1).trans (hr9 reg))))) hregs8
        have hkeep13 : ∀ reg, reg ≠ .x13 → reg ≠ .x14 → s13.getReg reg = s8.getReg reg := fun reg h13 h14 =>
          (hr13 reg h14).trans ((hr12 reg h14).trans ((hr11 reg h13).trans ((hr10 reg h13).trans (hr9 reg))))
        have hx13_13 : s13.getReg .x13 = BitVec.ofNat 64 (u (r - 1)).natAbs :=
          (hr13 .x13 (by decide)).trans ((hr12 .x13 (by decide)).trans hx13_11)
        have r_pre13 : GuardedRunsLe regions s s13 31 31 :=
          ((((((r_pre8.thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo r11).thenDo
            (GuardedRunsLe.of_exact r12)).thenDo r13)).mono (by omega) (by omega)
        have hslt_abs : BitVec.slt (s13.getReg .x14) (s13.getReg .x13) = true ↔ (u r).natAbs < (u (r - 1)).natAbs := by
          rw [hx14_13, hx13_13, bv64_slt_of_nat_lt63 (by omega) (by omega)]
        by_cases hlt_abs : (u r).natAbs < (u (r - 1)).natAbs
        · -- Swap branch via 1970 -> ep_swap
          obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_blt_ex (idx := 1994) (target := lbl_ep_swap)
            (by omega) hpc13 dec_1994 (Or.inl ⟨hslt_abs.mpr hlt_abs, pc_branch_fwd (off := 52) (by decide) (by simp [lbl_ep_swap])⟩)
          obtain ⟨snext, u1, B1, rsw, hpcn, hregsn, hmemn, hblk1, hsum1, hmeas1, hoth1, hnz1, hub1, hphi1, hrm1, hu1w, hB1⟩ :=
            hdo_swap s14 (Or.inr hlt_abs) hpc14 (hm14.trans hm13s)
              (FPRegs.of_sregs (fun reg _ => hr14 reg) hregs13)
              ((hr14 .x5).trans ((hkeep13 .x5 (by decide) (by decide)).trans hx5_8))
              ((hr14 .x28).trans ((hkeep13 .x28 (by decide) (by decide)).trans hx28_8))
              ((hr14 .x29).trans ((hkeep13 .x29 (by decide) (by decide)).trans hx29_8_eq))
              ((hr14 .x30).trans ((hkeep13 .x30 (by decide) (by decide)).trans hx30_8))
              ((hr14 .x31).trans ((hkeep13 .x31 (by decide) (by decide)).trans hx31_8))
          exact hfinish snext u1 B1
            ((r_pre13.thenDo (GuardedRunsLe.of_exact r14)).thenDo rsw |>.mono
              (by unfold cyEuclidPrimalStep; omega) (by unfold cyEuclidPrimalStep; omega))
            hpcn hregsn ((MemExcept.of_mem_eq (hm14.trans hm13s) _).trans hmemn)
            hblk1 hsum1 hmeas1 hoth1 hnz1 hub1 hphi1 hrm1 hu1w hB1
        · -- Truncating division step: 1970..1982 -> ep_w_lp
          have hle_abs : (u (r - 1)).natAbs ≤ (u r).natAbs := by omega
          have htspec := truncQ_spec hum0 hle_abs
          set qv : Int := truncQ (u r) (u (r - 1))
          set urem : Int := u r - qv * u (r - 1)
          have hqa_le : qv.natAbs ≤ (u r).natAbs := by rw [htspec.1]; exact Nat.div_le_self _ _
          obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_blt_ex (idx := 1994) (target := 1995)
            (by omega) hpc13 dec_1994 (Or.inr ⟨fun h => hlt_abs (hslt_abs.mp h), rfl⟩)
          obtain ⟨s15, r15, hpc15, hm15, hx12_15, hr15⟩ := step_divu_nat_ex (idx := 1995) (by omega) hpc14 dec_1995
            ((hr14 .x14).trans hx14_13) ((hr14 .x13).trans hx13_13)
            (by omega) (Int.natAbs_pos.mpr hum0) (by omega) (by decide)
          obtain ⟨s16, r16, hpc16, hm16, hx15_16, hr16⟩ := step_xor_ex (idx := 1996) (by omega) hpc15 dec_1996
            ((hr15 .x31 (by decide)).trans ((hr14 .x31).trans ((hkeep13 .x31 (by decide) (by decide)).trans hx31_8)))
            ((hr15 .x29 (by decide)).trans ((hr14 .x29).trans ((hkeep13 .x29 (by decide) (by decide)).trans hx29_8_eq)))
            (by decide)
          -- 1973..1974 -> 1975: x12 := BitVec.ofInt 64 qv
          have hq_sign : ∃ s17 : State, GuardedRunsLe regions s16 s17 2 2 ∧
              s17.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ep_q_pos) ∧ s17.mem = s16.mem ∧
              s17.getReg .x12 = BitVec.ofInt 64 qv ∧
              (∀ reg, reg ≠ .x12 → s17.getReg reg = s16.getReg reg) := by
            have hur_i63 := int_bounds_of_natAbs_lt hur_b hBu_lt
            have hum_i63 := int_bounds_of_natAbs_lt hum_b hBu_lt
            have hxor_iff := bv64_xor_slt_zero_iff (x := u r) (y := u (r - 1))
              hur_i63.1.le hur_i63.2 hum_i63.1.le hum_i63.2
            have hslt_xor : BitVec.slt (s16.getReg .x15) (s16.getReg .x0) = true ↔
                (u r < 0 ∧ 0 ≤ u (r - 1)) ∨ (0 ≤ u r ∧ u (r - 1) < 0) := by
              rw [hx15_16, getReg_x0]; exact hxor_iff
            have hx12_16 : s16.getReg .x12 = BitVec.ofInt 64 ((u r).natAbs / (u (r - 1)).natAbs : Nat) := by
              rw [hr16 .x12 (by decide), hx12_15, bv64_ofInt_natCast]
            by_cases hneg_s : (u r < 0 ∧ 0 ≤ u (r - 1)) ∨ (0 ≤ u r ∧ u (r - 1) < 0)
            · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 1997) (target := 1998)
                (by omega) hpc16 dec_1997 (Or.inr ⟨hslt_xor.mpr hneg_s, rfl⟩)
              obtain ⟨sb, rb, hpcb, hmb, hx12b, hrb⟩ := step_neg_int_ex (idx := 1998)
                (x := ((u r).natAbs / (u (r - 1)).natAbs : Nat))
                (by omega) hpca dec_1998 ((hra .x12).trans hx12_16) (by decide)
              have hqv_eq : qv = -(((u r).natAbs / (u (r - 1)).natAbs : Nat) : Int) := by
                simp only [qv, truncQ, if_pos hneg_s]
              exact ⟨sb, ((GuardedRunsLe.of_exact ra).thenDo (GuardedRunsLe.of_exact rb)).mono (by omega) (by omega),
                hpcb, hmb.trans hma, hx12b.trans (by rw [hqv_eq]), fun reg hne => (hrb reg hne).trans (hra reg)⟩
            · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 1997) (target := lbl_ep_q_pos)
                (by omega) hpc16 dec_1997 (Or.inl ⟨fun h => hneg_s (hslt_xor.mp h), pc_branch_fwd (off := 8) (by decide) (by simp [lbl_ep_q_pos])⟩)
              have hqv_eq : qv = (((u r).natAbs / (u (r - 1)).natAbs : Nat) : Int) := by
                simp only [qv, truncQ, if_neg hneg_s]
              exact ⟨sa, (GuardedRunsLe.of_exact ra).mono (by omega) (by omega), hpca, hma,
                (hra .x12).trans (hx12_16.trans (by rw [hqv_eq])), fun reg _ => hra reg⟩
          obtain ⟨s17, r17, hpc17, hm17, hx12_17, hr17⟩ := hq_sign
          have hkeep17 : ∀ reg, reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
              s17.getReg reg = s8.getReg reg := fun reg h12 h13 h14 h15 =>
            (hr17 reg h12).trans ((hr16 reg h15).trans ((hr15 reg h12).trans ((hr14 reg).trans
              (hkeep13 reg h13 h14))))
          -- 1975..1982: update u[r] := urem, call db_row_addmul(a+r-1, a+r, qv), J ep_w_lp
          obtain ⟨s18, r18, hpc18, hm18, hx15_18, hr18⟩ := step_mul_int_ex (idx := 1999) (by omega) hpc17 dec_1999
            hx12_17 ((hkeep17 .x29 (by decide) (by decide) (by decide) (by decide)).trans hx29_8_eq) (by decide)
          obtain ⟨s19, r19, hpc19, hm19, hx31_19, hr19⟩ := step_sub_int_ex (idx := 2000) (by omega) hpc18 dec_2000
            ((hr18 .x31 (by decide)).trans ((hkeep17 .x31 (by decide) (by decide) (by decide) (by decide)).trans hx31_8))
            hx15_18 (by decide)
          obtain ⟨s20, r20, hpc20, hsd20_eq, hsd20_ne, hr20⟩ := step_sd_ex (idx := 2001) (addr := dlay.uAddr r)
            (by omega) hpc19 dec_2001
            (by rw [hr19 .x30 (by decide), hr18 .x30 (by decide),
                    hkeep17 .x30 (by decide) (by decide) (by decide) (by decide), hx30_8, sext12_zero, BitVec.add_zero])
            hur_ok.1 hur_ok.2.1 hur_ok.2.2
          obtain ⟨s21, r21, hpc21, hm21, hx6_21, hr21⟩ := step_ld_ex (idx := 2002) (addr := dlay.db + 24)
            (by omega) hpc20 dec_2002
            (by rw [hr20 .x5, hr19 .x5 (by decide), hr18 .x5 (by decide),
                    hkeep17 .x5 (by decide) (by decide) (by decide) (by decide), hx5_8,
                    show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
            hdb3.1 hdb3.2.1 hdb3.2.2 (by decide)
          have hm19s : s19.mem = s.mem :=
            hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans hm13s)))))
          obtain ⟨s22, r22, hpc22, hm22, hx11_22, hr22⟩ := step_add_nat_ex (idx := 2003) (by omega) hpc21 dec_2003
            (by rw [hx6_21, hsd20_ne _ (by omega) (hdisj_db_u 24 (by omega) r (by omega)),
                    rdW_of_mem_eq hm19s, ha_w])
            (by rw [hr21 .x28 (by decide), hr20 .x28, hr19 .x28 (by decide), hr18 .x28 (by decide),
                    hkeep17 .x28 (by decide) (by decide) (by decide) (by decide), hx28_8]) (by decide)
          obtain ⟨s23, r23, hpc23, hm23, hx10_23, hr23⟩ := step_addi_neg1_ex (idx := 2004) (by omega) hpc22 dec_2004
            hx11_22 (by omega) (by omega) (by decide)
          obtain ⟨s24, r24, hpc24, hm24, hx1_24, hr24⟩ := step_jal_ex (idx := 2005) (target := lbl_db_row_addmul)
            (by omega) hpc23 dec_2005 (pc_jal_bwd (off := 2096476) (by decide) (by decide) (by omega) (by simp [lbl_db_row_addmul])) (by decide)
          have hregs24 : FPRegs dlay.toFPLayout s24 := FPRegs.of_sregs (fun reg hreg => by
            have hne_r : reg ≠ .x1 ∧ reg ≠ .x6 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧
                reg ≠ .x13 ∧ reg ≠ .x14 ∧ reg ≠ .x15 ∧ reg ≠ .x31 := by
              rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hr24 reg hne_r.1).trans ((hr23 reg hne_r.2.2.1).trans ((hr22 reg hne_r.2.2.2.1).trans
              ((hr21 reg hne_r.2.1).trans ((hr20 reg).trans ((hr19 reg hne_r.2.2.2.2.2.2.2.2).trans
                ((hr18 reg hne_r.2.2.2.2.2.2.2.1).trans
                  ((hkeep17 reg hne_r.2.2.2.2.1 hne_r.2.2.2.2.2.1 hne_r.2.2.2.2.2.2.1 hne_r.2.2.2.2.2.2.2.1).trans rfl)))))))) hregs8
          -- Conservation law proves exact entry fit BEFORE calling `run_db_row_addmul`!
          let u1 : Nat → Int := fun t => if t = r then urem else u t
          let B1 : Nat → Nat → Int := addmulRow B (a + r - 1) (a + r) qv
          have hphi_pair : (u (r - 1)).natAbs * rowMax k B (a + (r - 1)) +
              (u r).natAbs * rowMax k B (a + r) ≤ Phi0 := by
            have hmem_m : r - 1 ∈ Finset.range q := Finset.mem_range.mpr (by omega)
            have hmem_r : r ∈ Finset.range q := Finset.mem_range.mpr hrq
            have hsplit : primalPhi k a q u B =
                (u (r - 1)).natAbs * rowMax k B (a + (r - 1)) + (u r).natAbs * rowMax k B (a + r) +
                ∑ t ∈ ((Finset.range q).erase r).erase (r - 1), (u t).natAbs * rowMax k B (a + t) := by
              unfold primalPhi
              rw [← Finset.add_sum_erase _ _ hmem_r,
                  ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hmem_m⟩)]; ring
            omega
          have hdst_rm_le : rowMax k B1 (a + (r - 1)) ≤ Phi0 := by
            have h1 := rowMax_addmul_dst_le (k := k) (dst := a + r - 1) (src := a + r) (qv := qv) (B := B)
            rw [show a + (r - 1) = a + r - 1 by omega]
            have hum_pos : 1 ≤ (u (r - 1)).natAbs := Int.natAbs_pos.mpr hum0
            have h2 : rowMax k B (a + r - 1) + qv.natAbs * rowMax k B (a + r) ≤
                (u (r - 1)).natAbs * (rowMax k B (a + r - 1) + qv.natAbs * rowMax k B (a + r)) :=
              Nat.le_mul_of_pos_left _ hum_pos
            have h3 : (u (r - 1)).natAbs * qv.natAbs ≤ (u r).natAbs := by
              have hdm := htspec.2.2.1; rw [Nat.mul_comm] at hdm; omega
            have h4 : (u (r - 1)).natAbs * (qv.natAbs * rowMax k B (a + r)) ≤ (u r).natAbs * rowMax k B (a + r) := by
              rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h3
            have h5 : (u (r - 1)).natAbs * (rowMax k B (a + r - 1) + qv.natAbs * rowMax k B (a + r)) ≤
                (u (r - 1)).natAbs * rowMax k B (a + (r - 1)) + (u r).natAbs * rowMax k B (a + r) := by
              rw [mul_add, show a + r - 1 = a + (r - 1) by omega]; omega
            dsimp only [B1]; omega
          have hfit_mul : ∀ c < k, |B (a + r) c| * |qv| < 2 ^ (64 * FP_L_B - 1) := fun c hc => by
            have h1 : (B (a + r) c).natAbs ≤ rowMax k B (a + r) := natAbs_le_rowMax hc
            have hum_pos : 1 ≤ (u (r - 1)).natAbs := Int.natAbs_pos.mpr hum0
            have h2 : qv.natAbs ≤ (u r).natAbs := hqa_le
            have h3 : (B (a + r) c).natAbs * qv.natAbs ≤ (u r).natAbs * rowMax k B (a + r) := by
              calc (B (a + r) c).natAbs * qv.natAbs ≤ rowMax k B (a + r) * (u r).natAbs := Nat.mul_le_mul h1 h2
                _ = (u r).natAbs * rowMax k B (a + r) := mul_comm _ _
            have h4 : ((B (a + r) c).natAbs * qv.natAbs : Nat) ≤ Phi0 := by omega
            have h5 : |B (a + r) c| * |qv| = (((B (a + r) c).natAbs * qv.natAbs : Nat) : Int) := by
              rw [Nat.cast_mul, Int.natCast_natAbs, Int.natCast_natAbs]
            rw [h5]; exact lt_of_le_of_lt (by exact_mod_cast h4) hPhi_fit
          have hfit_add : ∀ c < k, |B (a + r - 1) c + qv * B (a + r) c| < 2 ^ (64 * FP_L_B - 1) := fun c hc => by
            have h1 : (B1 (a + (r - 1)) c).natAbs ≤ rowMax k B1 (a + (r - 1)) := natAbs_le_rowMax hc
            have h2 : B1 (a + (r - 1)) c = B (a + r - 1) c + qv * B (a + r) c := by
              simp only [B1, addmulRow, show a + (r - 1) = a + r - 1 by omega, if_true]
            rw [h2] at h1
            have h3 : (B (a + r - 1) c + qv * B (a + r) c).natAbs ≤ Phi0 := h1.trans hdst_rm_le
            rw [← Int.natCast_natAbs]; exact lt_of_le_of_lt (by exact_mod_cast h3) hPhi_fit
          have hmem_s_24 : MemExcept s s24 (fun addr => addr = dlay.uAddr r) := fun addr hlt hne => by
            rw [rdW_of_mem_eq (hm24.trans (hm23.trans (hm22.trans hm21))), hsd20_ne addr hlt hne, rdW_of_mem_eq hm19s]
          have hB24 : ∀ row < k, ∀ c < k, getS s24 (dlay.bAddr row c) FP_L_B = B row c := fun row hrow c hc => by
            refine (getS_congr fun j hj => hmem_s_24 _ (by
              have := ((dlay.bAddr_ok hrow hc).word hj).1; unfold MEMORY_BYTES at this; omega)
              (hdisj_b_u row hrow c hc j hj r (by omega))).trans (hB row hrow c hc)
          have hqv_i63 := int_bounds_of_natAbs_lt (lt_of_le_of_lt hqa_le hur_b) hBu_lt
          obtain ⟨s25, r25, hpc25, hregs25, hmem25, hB25⟩ := run_db_row_addmul dlay.toFPLayout B
            (dst := a + r - 1) (src := a + r) (ret := 2006) (qv := qv)
            (by omega) (by omega) (by omega) hLB_pos hLB_le_W hLB_lt
            hqv_i63.1 hqv_i63.2 hfit_mul hfit_add (by omega) hpc24 hregs24 hx1_24
            (by rw [hr24 .x10 (by decide), hx10_23])
            (by rw [hr24 .x11 (by decide), hr23 .x11 (by decide), hx11_22])
            (by rw [hr24 .x12 (by decide), hr23 .x12 (by decide), hr22 .x12 (by decide), hr21 .x12 (by decide),
                    hr20 .x12, hr19 .x12 (by decide), hr18 .x12 (by decide), hx12_17]) hB24
          obtain ⟨s26, r26, hpc26, hm26, hr26⟩ := step_j_ex (idx := 2006) (target := lbl_ep_w_lp)
            (by omega) hpc25 dec_2006 (pc_jal_bwd (off := 2097044) (by decide) (by decide) (by omega) (by simp [lbl_ep_w_lp]))
          have r_div_step : GuardedRunsLe regions s s26 (cyEuclidPrimalStep k) (cyEuclidPrimalStep k) := by
            have r_mid : GuardedRunsLe regions s13 s24 18 18 :=
              (((((((((((GuardedRunsLe.of_exact r14).thenDo (GuardedRunsLe.of_exact r15)).thenDo
                (GuardedRunsLe.of_exact r16)).thenDo r17).thenDo (GuardedRunsLe.of_exact r18)).thenDo
                (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo
                (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo
                (GuardedRunsLe.of_exact r23)).thenDo (GuardedRunsLe.of_exact r24)).mono (by omega) (by omega)
            exact ((r_pre13.thenDo r_mid).thenDo (r25.thenDo (GuardedRunsLe.of_exact r26))).mono
              (by unfold cyEuclidPrimalStep; omega) (by unfold cyEuclidPrimalStep; omega)
          have hmem_all : MemExcept s s26 (PrimalWMod dlay a q) := by
            refine (hmem_s_24.mono fun addr ha => by
              subst ha; unfold PrimalWMod InRange
              exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp only [FPSlideDualLayout.uAddr]; omega,
                by simp only [FPSlideDualLayout.uAddr]; omega⟩)))).trans
              ((hmem25.trans (MemExcept.of_mem_eq hm26 _)).mono fun addr ha => ?_)
            unfold AddmulMod InRange at ha
            unfold PrimalWMod InRange
            have hge1 : a * dlay.bStride ≤ (a + r - 1) * dlay.bStride := Nat.mul_le_mul_right _ (by omega)
            have hle1 : (a + r - 1) * dlay.bStride + dlay.bStride ≤ (a + q) * dlay.bStride := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
            rcases ha with h|h|h|h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
          have hphi1 : primalPhi k a q u1 B1 ≤ Phi0 :=
            (primal_addmul_phi_le (by omega) hrq hum0 hle_abs).trans hphi
          have hsum1 : ∀ c < k, ∑ t ∈ Finset.range q, u1 t * B1 (a + t) c =
              ∑ t ∈ Finset.range q, u t * B (a + t) c := fun c _ =>
            primal_addmul_sum_eq (B := B) (qv := qv) (by omega) hrq
          have hmeas1 : euclidMeasure (u1 (r - 1)) (u1 r) ≤ fuel' := by
            have hu1m : u1 (r - 1) = u (r - 1) := by simp only [u1, if_neg (show r - 1 ≠ r by omega)]
            have hu1r : u1 r = urem := by simp only [u1, ↓reduceIte]
            rw [hu1m, hu1r]
            exact Nat.le_of_lt_succ ((euclidMeasure_div_lt hum0 hur0 hle_abs).trans_le hmeas)
          have hu26_eq : ∀ t < q, rdW s26 (dlay.uAddr t) = BitVec.ofInt 64 (u1 t) := fun t ht => by
            have hdisj_add : ¬ AddmulMod dlay.toFPLayout (a + r - 1) (dlay.uAddr t) := by
              have he := dlay.enumEnd_eq; have hs := dlay.sbEnd_eq
              have hle1 : (a + r - 1) * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by
                rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
              unfold AddmulMod InRange
              simp only [FPSlideDualLayout.uAddr, FPSlideDualLayout.uBase, FPSlideDualLayout.db, EnumLayout.eb,
                FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
                FPLayout.dBase, FPLayout.btmpBase, FPLayout.slot, FPLayout.tb] at he hs ⊢
              rintro (h|h|h|h) <;> omega
            rw [rdW_of_mem_eq hm26, hmem25 _ (by simp only [FPSlideDualLayout.uAddr]; omega) hdisj_add,
                rdW_of_mem_eq (hm24.trans (hm23.trans (hm22.trans hm21)))]
            simp only [u1]
            by_cases htr : t = r
            · rw [htr, if_pos rfl, hsd20_eq, hx31_19]
            · rw [if_neg htr, hsd20_ne _ (by simp only [FPSlideDualLayout.uAddr]; omega) (by simp only [FPSlideDualLayout.uAddr]; omega),
                  rdW_of_mem_eq hm19s, hu_w t ht]
          exact hfinish s26 u1 B1 r_div_step hpc26
            (FPRegs.of_sregs (fun reg _ => hr26 reg) hregs25) hmem_all
            (sameRowBlockSpan_addmul (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            hsum1 hmeas1
            (fun t _ _ h2 => by simp only [u1, if_neg h2])
            (fun h1 _ => by simp only [u1, if_neg (show r - 1 ≠ r by omega)] at h1; exact absurd h1 hum0)
            (fun t ht => by
              simp only [u1]; split_ifs with htr
              · exact lt_of_le_of_lt (Nat.le_of_lt (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) htspec.2.2.2)) hur_b
              · exact hu_b t ht)
            hphi1
            (fun t ht => by
              by_cases htm : t = r - 1
              · rw [htm]; exact hdst_rm_le
              · simp only [B1, rowMax_addmul_ne (by omega : a + t ≠ a + r - 1)]; exact hrmax t ht)
            hu26_eq (fun row hrow c hc => (getS_of_mem_eq hm26 _ _).trans (hB25 row hrow c hc))

private theorem ep_r_loop {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {a q Phi0 Bu ret : Nat}
    (haq : a + q ≤ k) (hq : q ≤ DBKZ_K)
    (hLB_pos : 0 < FP_L_B) (hLB_le_W : FP_L_B ≤ FP_L_W) (hLB_lt : 8 * FP_L_B < 2048)
    (hLmu_lt : 8 * FP_L_MU < 2048) (hMult_lt : 2 * DBKZ_K + 3 < 2048) (hConst_lt : 8 * (16 + 4 * DBKZ_K) < 4096)
    (hBu_lt : 2 ^ Bu < 2 ^ 63)
    (hPhi_fit : (Phi0 : Int) < 2 ^ (64 * FP_L_B - 1))
    (hret : 4096 + 4 * ret < 2 ^ 64) :
    ∀ (r : Nat) (u : Nat → Int) (B : Nat → Nat → Int) (s : State),
      r < q →
      (∀ t, r < t → t < q → u t = 0) →
      (∃ t ≤ r, u t ≠ 0) →
      (∀ t < q, (u t).natAbs < 2 ^ Bu) →
      primalPhi k a q u B ≤ Phi0 →
      (∀ t < q, rowMax k B (a + t) ≤ Phi0) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ep_r_lp) →
      FPRegs dlay.toFPLayout s →
      SDPtrs dlay s →
      rdW s (dlay.db + 0) = BitVec.ofNat 64 (4096 + 4 * ret) →
      rdW s (dlay.db + 24) = BitVec.ofNat 64 a →
      rdW s (dlay.db + 40) = BitVec.ofNat 64 r →
      (∀ t < q, rdW s (dlay.uAddr t) = BitVec.ofInt 64 (u t)) →
      (∀ row < k, ∀ c < k, getS s (dlay.bAddr row c) FP_L_B = B row c) →
      ∃ (sf : State) (g : Int) (B' : Nat → Nat → Int),
        GuardedRunsLe regions s sf
          (36 + r * (64 + (4 * Bu + 5) * cyEuclidPrimalStep k))
          (36 + r * (64 + (4 * Bu + 5) * cyEuclidPrimalStep k)) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        FPRegs dlay.toFPLayout sf ∧
        MemExcept s sf (PrimalEuclidMod dlay a q) ∧
        SameRowBlockSpan a q (toFinRow k B) (toFinRow k B') ∧
        g ≠ 0 ∧
        (∀ c < k, g * B' a c = ∑ t ∈ Finset.range q, u t * B (a + t) c) ∧
        (∀ t < q, rowMax k B' (a + t) ≤ Phi0) ∧
        (∀ row < k, ∀ c < k, getS sf (dlay.bAddr row c) FP_L_B = B' row c) := by
  have hN_lt : FP_N < 2 ^ 20 := by decide
  have hkN := dlay.hkN
  have hdb_lt := dlay.db_lt_pow64
  have hdb0 := dlay.dbHdr_ok.toRead.word (show 0 < 52 by decide)
  have hdb5 := dlay.dbHdr_ok.word (show 5 < 52 by decide)
  have hdb5_rd := dlay.dbHdr_ok.toRead.word (show 5 < 52 by decide)
  intro r
  induction r with
  | zero =>
    intro u B s h0 hzero hnz hu_b hphi hrmax hpc hregs hptrs hra_w ha_w hr_w hu_w hB
    obtain ⟨s1, r1, hpc1, hm1, _, hx5_1, hr1⟩ := call_load_db dlay (idx := 1976) (by omega) hpc dec_1976
      (pc_jal_bwd (idx := 1976) (off := 2096876) (target := 1907) (by decide) (by decide) (by omega) (by omega)) hregs
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 1977) (addr := dlay.db + 40)
      (by omega) hpc1 dec_1977
      (by rw [hx5_1, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5_rd.1 hdb5_rd.2.1 hdb5_rd.2.2 (by decide)
    have hge0 : ¬ BitVec.slt (s2.getReg .x0) (s2.getReg .x28) := by
      rw [getReg_x0, hx28_2, rdW_of_mem_eq hm1, hr_w]; decide
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bge_ex (idx := 1978) (target := lbl_ep_done)
      (by omega) hpc2 dec_1978 (Or.inl ⟨hge0, pc_branch_fwd (off := 164) (by decide) (by simp [lbl_ep_done])⟩)
    have hregs3 : FPRegs dlay.toFPLayout s3 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x28 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr3 reg).trans ((hr2 reg hne_r.2.2).trans (hr1 reg (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) hne_r.1 hne_r.2.1))) hregs
    obtain ⟨s4, r4, hpc4, hm4, _, hx5_4, hr4⟩ := call_load_db dlay (idx := 2019) (by omega) hpc3 dec_2019
      (pc_jal_bwd (idx := 2019) (off := 2096704) (target := 1907) (by decide) (by decide) (by omega) (by omega)) hregs3
    obtain ⟨s5, r5, hpc5, hm5, hx1_5, hr5⟩ := step_ld_ex (idx := 2020) (addr := dlay.db + 0)
      (by omega) hpc4 dec_2020
      (by rw [hx5_4, sext12_zero, BitVec.add_zero]; simp) hdb0.1 hdb0.2.1 hdb0.2.2 (by decide)
    have hm5s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_ret_ex (idx := 2021) (target := ret)
      (by omega) hpc5 dec_2021 (by rw [hx1_5, rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1))), hra_w]) hret
    have hu0_nz : u 0 ≠ 0 := by
      obtain ⟨t, ht, htnz⟩ := hnz
      have ht0 : t = 0 := by omega
      subst ht0; exact htnz
    have hsum0 : ∀ c < k, u 0 * B a c = ∑ t ∈ Finset.range q, u t * B (a + t) c := fun c _ => by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro t ht hne; rw [hzero t (by omega) (Finset.mem_range.mp ht), zero_mul]
      · intro hc; exact absurd (Finset.mem_range.mpr h0) hc
    have r_all : GuardedRunsLe regions s s6 36 36 :=
      (((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo r4).thenDo
        (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).mono (by omega) (by omega)
    exact ⟨s6, u 0, B, r_all.mono (by omega) (by omega), hpc6,
      FPRegs.of_sregs (fun reg hreg => by
        have hne_r : reg ≠ .x1 ∧ reg ≠ .x3 ∧ reg ≠ .x5 ∧ reg ≠ .x6 := by
          rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr6 reg).trans ((hr5 reg hne_r.1).trans (hr4 reg hne_r.2.1 hne_r.2.2.1 hne_r.2.2.2))) hregs3,
      MemExcept.of_mem_eq (hm6.trans hm5s) _, sameRowBlockSpan_refl _, hu0_nz, hsum0, hrmax,
      fun row hrow c hc => (getS_of_mem_eq (hm6.trans hm5s) _ _).trans (hB row hrow c hc)⟩
  | succ r' ih =>
    intro u B s hrq hzero hnz hu_b hphi hrmax hpc hregs hptrs hra_w ha_w hr_w hu_w hB
    obtain ⟨s1, r1, hpc1, hm1, _, hx5_1, hr1⟩ := call_load_db dlay (idx := 1976) (by omega) hpc dec_1976
      (pc_jal_bwd (idx := 1976) (off := 2096876) (target := 1907) (by decide) (by decide) (by omega) (by omega)) hregs
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 1977) (addr := dlay.db + 40)
      (by omega) hpc1 dec_1977
      (by rw [hx5_1, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5_rd.1 hdb5_rd.2.1 hdb5_rd.2.2 (by decide)
    have hlt0 : BitVec.slt (s2.getReg .x0) (s2.getReg .x28) = true := by
      rw [getReg_x0, hx28_2, rdW_of_mem_eq hm1, hr_w,
          show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, bv64_slt_of_nat_lt63 (by omega) (by omega)]
      omega
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bge_ex (idx := 1978) (target := lbl_ep_w_lp)
      (by omega) hpc2 dec_1978 (Or.inr ⟨hlt0, rfl⟩)
    have hm3s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hregs3 : FPRegs dlay.toFPLayout s3 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x28 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr3 reg).trans ((hr2 reg hne_r.2.2).trans (hr1 reg (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) hne_r.1 hne_r.2.1))) hregs
    have hptrs3 : SDPtrs dlay s3 := {
      hpu := (rdW_of_mem_eq hm3s _).trans hptrs.hpu, hpdsb := (rdW_of_mem_eq hm3s _).trans hptrs.hpdsb,
      hpdd := (rdW_of_mem_eq hm3s _).trans hptrs.hpdd, hpdmu := (rdW_of_mem_eq hm3s _).trans hptrs.hpdmu,
      hpdeb := (rdW_of_mem_eq hm3s _).trans hptrs.hpdeb, hpeb0 := (rdW_of_mem_eq hm3s _).trans hptrs.hpeb0,
      hs0 := (rdW_of_mem_eq hm3s _).trans hptrs.hs0, hs3 := (rdW_of_mem_eq hm3s _).trans hptrs.hs3,
      hs4 := (rdW_of_mem_eq hm3s _).trans hptrs.hs4, hs5 := (rdW_of_mem_eq hm3s _).trans hptrs.hs5,
      hs6 := (rdW_of_mem_eq hm3s _).trans hptrs.hs6, hs7 := (rdW_of_mem_eq hm3s _).trans hptrs.hs7,
      hs8 := (rdW_of_mem_eq hm3s _).trans hptrs.hs8, hs9 := (rdW_of_mem_eq hm3s _).trans hptrs.hs9,
      hs10 := (rdW_of_mem_eq hm3s _).trans hptrs.hs10, hs11 := (rdW_of_mem_eq hm3s _).trans hptrs.hs11
    }
    obtain ⟨s4, u1, B1, r4, hpc4, hregs4, hmem4, hblk4, hsum4, hu1_r0, hoth4, hnz4, hub4, hphi4, hrm4, hu1w, hB4⟩ :=
      ep_w_loop dlay (r := r' + 1) (Phi0 := Phi0) (Bu := Bu) (ret := ret)
        haq hq (by omega) hrq hLB_pos hLB_le_W hLB_lt hLmu_lt hMult_lt hConst_lt hBu_lt hPhi_fit hret
        (4 * Bu + 5) u B s3
        (euclidMeasure_le (hu_b r' (by omega)) (hu_b (r' + 1) hrq))
        hu_b hphi hrmax hpc3 hregs3 hptrs3
        ((rdW_of_mem_eq hm3s _).trans hra_w) ((rdW_of_mem_eq hm3s _).trans ha_w)
        ((rdW_of_mem_eq hm3s _).trans hr_w)
        (fun t ht => (rdW_of_mem_eq hm3s _).trans (hu_w t ht))
        (fun row hrow c hc => (getS_of_mem_eq hm3s _ _).trans (hB row hrow c hc))
    have hdisj_db_w : ∀ off < 192, ¬ PrimalWMod dlay a q (dlay.db + off) := fun off hoff hm => by
      have he := dlay.enumEnd_eq; have hs := dlay.sbEnd_eq
      have hstr_k : (a + q) * dlay.bStride ≤ k * dlay.bStride := Nat.mul_le_mul_right _ haq
      unfold PrimalWMod InRange at hm
      simp only [FPSlideDualLayout.uBase, FPSlideDualLayout.db, EnumLayout.eb, FPLayout.sbEnd,
        FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase,
        FPLayout.slot, FPLayout.tb] at he hs hm
      rcases hm with h|h|h|h|h <;> omega
    -- 1990..2003: r := r - 1; J ep_r_lp
    obtain ⟨s5, r5, hpc5, hm5, _, hx5_5, hr5⟩ := call_load_db dlay (idx := 2014) (by omega) hpc4 dec_2014
      (pc_jal_bwd (idx := 2014) (off := 2096724) (target := 1907) (by decide) (by decide) (by omega) (by omega)) hregs4
    obtain ⟨s6, r6, hpc6, hm6, hx28_6, hr6⟩ := step_ld_ex (idx := 2015) (addr := dlay.db + 40)
      (by omega) hpc5 dec_2015
      (by rw [hx5_5, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5_rd.1 hdb5_rd.2.1 hdb5_rd.2.2 (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx28_7, hr7⟩ := step_addi_neg1_ex (idx := 2016) (by omega) hpc6 dec_2016
      (by rw [hx28_6, rdW_of_mem_eq hm5, hmem4 _ (by omega) (hdisj_db_w 40 (by omega)),
              rdW_of_mem_eq hm3s, hr_w]) (by omega) (by omega) (by decide)
    obtain ⟨s8, r8, hpc8, hsd8_eq, hsd8_ne, hr8⟩ := step_sd_ex (idx := 2017) (addr := dlay.db + 40)
      (by omega) hpc7 dec_2017
      (by rw [hr7 .x5 (by decide), hr6 .x5 (by decide), hx5_5,
              show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5.1 hdb5.2.1 hdb5.2.2
    obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_j_ex (idx := 2018) (target := lbl_ep_r_lp)
      (by omega) hpc8 dec_2018 (pc_jal_bwd (off := 2096984) (by decide) (by decide) (by omega) (by simp [lbl_ep_r_lp]))
    have hregs9 : FPRegs dlay.toFPLayout s9 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x28 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr9 reg).trans ((hr8 reg).trans ((hr7 reg hne_r.2.2).trans ((hr6 reg hne_r.2.2).trans
        (hr5 reg (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) hne_r.1 hne_r.2.1))))) hregs4
    have hmem_4_9 : MemExcept s4 s9 (fun addr => addr = dlay.db + 40) := fun addr ha hne => by
      rw [rdW_of_mem_eq hm9, hsd8_ne addr ha hne, rdW_of_mem_eq (hm7.trans (hm6.trans hm5))]
    have hmem_s_9 : MemExcept s s9 (PrimalEuclidMod dlay a q) :=
      ((MemExcept.of_mem_eq hm3s _).trans hmem4 |>.mono fun _ h => Or.inl h).trans
        (hmem_4_9.mono fun addr ha => by subst ha; exact Or.inr (Or.inr ⟨by omega, by omega⟩))
    have hptrs9 : SDPtrs dlay s9 := {
      hpu := (hmem_4_9 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (hdisj_db_w 64 (by omega))).trans hptrs3.hpu),
      hpdsb := (hmem_4_9 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (hdisj_db_w 72 (by omega))).trans hptrs3.hpdsb),
      hpdd := (hmem_4_9 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (hdisj_db_w 80 (by omega))).trans hptrs3.hpdd),
      hpdmu := (hmem_4_9 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (hdisj_db_w 88 (by omega))).trans hptrs3.hpdmu),
      hpdeb := (hmem_4_9 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (hdisj_db_w 96 (by omega))).trans hptrs3.hpdeb),
      hpeb0 := (hmem_4_9 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (hdisj_db_w 104 (by omega))).trans hptrs3.hpeb0),
      hs0 := (hmem_4_9 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (hdisj_db_w 112 (by omega))).trans hptrs3.hs0),
      hs3 := (hmem_4_9 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (hdisj_db_w 120 (by omega))).trans hptrs3.hs3),
      hs4 := (hmem_4_9 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (hdisj_db_w 128 (by omega))).trans hptrs3.hs4),
      hs5 := (hmem_4_9 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (hdisj_db_w 136 (by omega))).trans hptrs3.hs5),
      hs6 := (hmem_4_9 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (hdisj_db_w 144 (by omega))).trans hptrs3.hs6),
      hs7 := (hmem_4_9 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (hdisj_db_w 152 (by omega))).trans hptrs3.hs7),
      hs8 := (hmem_4_9 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (hdisj_db_w 160 (by omega))).trans hptrs3.hs8),
      hs9 := (hmem_4_9 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (hdisj_db_w 168 (by omega))).trans hptrs3.hs9),
      hs10 := (hmem_4_9 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (hdisj_db_w 176 (by omega))).trans hptrs3.hs10),
      hs11 := (hmem_4_9 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (hdisj_db_w 184 (by omega))).trans hptrs3.hs11)
    }
    have hnz_next : ∃ t ≤ r', u1 t ≠ 0 := by
      obtain ⟨t, ht, htnz⟩ := hnz
      by_cases hlt : t < r'
      · exact ⟨t, by omega, by rw [hoth4 t (by omega) (by omega) (by omega)]; exact htnz⟩
      · refine ⟨r', le_rfl, fun h0 => ?_⟩
        have ⟨hm0, hr0⟩ := hnz4 (by simpa using h0)
        by_cases htr' : t = r'
        · subst htr'; exact htnz (by simpa using hm0)
        · have : t = r' + 1 := by omega
          subst this; exact htnz hr0
    have hzero_next : ∀ t, r' < t → t < q → u1 t = 0 := fun t h1 h2 => by
      by_cases htr : t = r' + 1
      · subst htr; exact hu1_r0
      · rw [hoth4 t h2 (by omega) htr]; exact hzero t (by omega) h2
    have hhu9 : ∀ t < q, rdW s9 (dlay.uAddr t) = BitVec.ofInt 64 (u1 t) := fun t ht => by
      have hu_lt64 : dlay.uAddr t < 2 ^ 64 := by
        have := dlay.hsd_lt; unfold sdExtraWords at this; simp only [FPSlideDualLayout.uAddr, FPSlideDualLayout.uBase, FPSlideDualLayout.db]; omega
      have hne : dlay.uAddr t ≠ dlay.db + 40 := by simp only [FPSlideDualLayout.uAddr, FPSlideDualLayout.uBase]; omega
      exact (hmem_4_9 _ hu_lt64 hne).trans (hu1w t ht)
    have hB9 : ∀ row < k, ∀ c < k, getS s9 (dlay.bAddr row c) FP_L_B = B1 row c := fun row hrow c hc => by
      refine (getS_congr fun j hj => hmem_4_9 _ (by
        have := ((dlay.bAddr_ok hrow hc).word hj).1; unfold MEMORY_BYTES at this; omega) (by
          have he := dlay.enumEnd_eq; have hs := dlay.sbEnd_eq
          have hcol : c * (8 * FP_L_B) + 8 * j < dlay.bStride := by
            have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
            have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
            have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
            omega
          have hrow_end : row * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hrow
          simp only [FPLayout.bAddr, FPLayout.btmpBase, FPLayout.dBase, FPLayout.rBase,
            FPLayout.muRowBase, FPLayout.muBase, FPLayout.sbEnd, EnumLayout.eb, FPSlideDualLayout.db] at he hs ⊢
          omega)).trans (hB4 row hrow c hc)
    obtain ⟨sf, g, B', rf, hpcf, hregsf, hmemf, hblkf, hgnz, hsumf, hrmf, hBf⟩ :=
      ih u1 B1 s9 (by omega) hzero_next hnz_next hub4 hphi4 hrm4 hpc9 hregs9 hptrs9
        ((hmem_4_9 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (hdisj_db_w 0 (by omega))).trans ((rdW_of_mem_eq hm3s _).trans hra_w)))
        ((hmem_4_9 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (hdisj_db_w 24 (by omega))).trans ((rdW_of_mem_eq hm3s _).trans ha_w)))
        (by rw [rdW_of_mem_eq hm9, hsd8_eq, hx28_7]; simp) hhu9 hB9
    have r_pre : GuardedRunsLe regions s s3 18 18 :=
      ((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).mono (by omega) (by omega)
    have r_post : GuardedRunsLe regions s4 s9 20 20 :=
      ((((r5.thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo
        (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).mono (by omega) (by omega)
    have hcy_r : (r' + 1) * (64 + (4 * Bu + 5) * cyEuclidPrimalStep k) =
        r' * (64 + (4 * Bu + 5) * cyEuclidPrimalStep k) + (64 + (4 * Bu + 5) * cyEuclidPrimalStep k) := by ring
    exact ⟨sf, g, B', (((r_pre.thenDo r4).thenDo r_post).thenDo rf).mono (by omega) (by omega),
      hpcf, hregsf, hmem_s_9.trans hmemf, sameRowBlockSpan_trans hblk4 hblkf, hgnz,
      fun c hc => (hsumf c hc).trans (hsum4 c hc), hrmf, hBf⟩

/-- **Complete Verified `fp_euclid_primal` Theorem (`1907..2015`):**
Performs unimodular block insertion on `[a, a + q)` using `bestX[0..q-1]`, placing a nonzero
integer divisor `g * B'[a] = ∑ bestX[t] * B[a+t]` at row `a` while preserving `SameRowBlock a q`
and bounding all block entries by `Phi0`. -/
theorem run_fp_euclid_primal {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (B : Nat → Nat → Int) (bestX : Nat → Int)
    {a q Phi0 Bu ret : Nat} {s : State}
    (hq1 : 1 ≤ q) (haq : a + q ≤ k) (hqK : q ≤ DBKZ_K)
    (hLB_pos : 0 < FP_L_B) (hLB_le_W : FP_L_B ≤ FP_L_W) (hLB_lt : 8 * FP_L_B < 2048)
    (hLmu_lt : 8 * FP_L_MU < 2048) (hMult_lt : 2 * DBKZ_K + 3 < 2048) (hConst_lt : 8 * (16 + 4 * DBKZ_K) < 4096)
    (hBu_lt : 2 ^ Bu < 2 ^ 63)
    (hPhi_fit : (Phi0 : Int) < 2 ^ (64 * FP_L_B - 1))
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hnz : ∃ t < q, bestX t ≠ 0)
    (hbx_b : ∀ t < q, (bestX t).natAbs < 2 ^ Bu)
    (hphi : primalPhi k a q bestX B ≤ Phi0)
    (hrmax : ∀ t < q, rowMax k B (a + t) ≤ Phi0)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_euclid_primal_q))
    (hregs : FPRegs dlay.toFPLayout s)
    (hptrs : SDPtrs dlay s)
    (hbx_ptr : rdW s (dlay.eb + 72) = BitVec.ofNat 64 dlay.bestXBase)
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 q)
    (hbx_w : ∀ t < q, rdW s (dlay.bestXAddr t) = BitVec.ofInt 64 (bestX t))
    (hB : ∀ row < k, ∀ c < k, getS s (dlay.bAddr row c) FP_L_B = B row c) :
    ∃ (sf : State) (g : Int) (B' : Nat → Nat → Int),
      GuardedRunsLe regions s sf (cyEuclidPrimal k q Bu) (cyEuclidPrimal k q Bu) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧
      MemExcept s sf (PrimalEuclidMod dlay a q) ∧
      SameRowBlockSpan a q (toFinRow k B) (toFinRow k B') ∧
      g ≠ 0 ∧
      (∀ c < k, g * B' a c = ∑ t ∈ Finset.range q, bestX t * B (a + t) c) ∧
      (∀ t < q, rowMax k B' (a + t) ≤ Phi0) ∧
      (∀ row < k, ∀ c < k, getS sf (dlay.bAddr row c) FP_L_B = B' row c) := by
  have hN_lt : FP_N < 2 ^ 20 := by decide
  have hkN := dlay.hkN
  have hdb_lt := dlay.db_lt_pow64
  have hdb0 := dlay.dbHdr_ok.word (show 0 < 52 by decide)
  have hdb3 := dlay.dbHdr_ok.word (show 3 < 52 by decide)
  have hdb4 := dlay.dbHdr_ok.word (show 4 < 52 by decide)
  have hdb5 := dlay.dbHdr_ok.word (show 5 < 52 by decide)
  have hdb8 := dlay.dbHdr_ok.toRead.word (show 8 < 52 by decide)
  have hdb13 := dlay.dbHdr_ok.toRead.word (show 13 < 52 by decide)
  have heb9 := dlay.ehdr_ok.toRead.word (show 9 < 16 by decide)
  -- 1907..1923: calc_db, save ra/a/q, load bestXBase & uBase, j=0
  obtain ⟨s1, r1, hpc1, hm1, _, hx5_1, hr1⟩ := call_load_db dlay (idx := 1958) (by omega) hpc dec_1958
    (pc_jal_bwd (idx := 1958) (off := 2096948) (target := 1907) (by decide) (by decide) (by omega) (by omega)) hregs
  obtain ⟨s2, r2, hpc2, hsd2_eq, hsd2_ne, hr2⟩ := step_sd_ex (idx := 1959) (addr := dlay.db + 0)
    (by omega) hpc1 dec_1959 (by rw [hx5_1, sext12_zero, BitVec.add_zero]; simp) hdb0.1 hdb0.2.1 hdb0.2.2
  obtain ⟨s3, r3, hpc3, hsd3_eq, hsd3_ne, hr3⟩ := step_sd_ex (idx := 1960) (addr := dlay.db + 24)
    (by omega) hpc2 dec_1960
    (by rw [hr2 .x5, hx5_1, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    hdb3.1 hdb3.2.1 hdb3.2.2
  obtain ⟨s4, r4, hpc4, hsd4_eq, hsd4_ne, hr4⟩ := step_sd_ex (idx := 1961) (addr := dlay.db + 32)
    (by omega) hpc3 dec_1961
    (by rw [hr3 .x5, hr2 .x5, hx5_1, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
    hdb4.1 hdb4.2.1 hdb4.2.2
  obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_ld_ex (idx := 1962) (addr := dlay.db + 104)
    (by omega) hpc4 dec_1962
    (by rw [hr4 .x5, hr3 .x5, hr2 .x5, hx5_1, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)])
    hdb13.1 hdb13.2.1 hdb13.2.2 (by decide)
  have hmem_s_4 : MemExcept s s4 (fun addr => addr = dlay.db ∨ InRange addr (dlay.db + 24) (dlay.db + 64)) :=
    fun addr ha hdisj => by
      have h1 : addr ≠ dlay.db := fun h => hdisj (Or.inl h)
      have h2 : ¬ InRange addr (dlay.db + 24) (dlay.db + 64) := fun h => hdisj (Or.inr h)
      unfold InRange at h2
      rw [hsd4_ne addr ha (by omega), hsd3_ne addr ha (by omega), hsd2_ne addr ha (by omega), rdW_of_mem_eq hm1]
  have hx6_5_eq : s5.getReg .x6 = BitVec.ofNat 64 dlay.eb := by
    rw [hx6_5, hmem_s_4 _ (by omega) (by unfold InRange; omega), hptrs.hpeb0]
  have heb_lt64 : dlay.eb + 72 < 2 ^ 64 := by
    have := dlay.henum_lt; simp only [EnumLayout.eb, fpEnumWords, FP_MAX_Q, FP_L_W] at this ⊢; omega
  have hdisj_eb : ¬ (dlay.eb + 72 = dlay.db ∨ InRange (dlay.eb + 72) (dlay.db + 24) (dlay.db + 64)) := by
    have h1 := dlay.enumEnd_eq; unfold InRange; simp only [FPSlideDualLayout.db, h1, fpEnumWords, FP_MAX_Q, FP_L_W]; omega
  obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ := step_ld_ex (idx := 1963) (addr := dlay.eb + 72)
    (by omega) hpc5 dec_1963
    (by rw [hx6_5_eq, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
    heb9.1 heb9.2.1 heb9.2.2 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ := step_ld_ex (idx := 1964) (addr := dlay.db + 64)
    (by omega) hpc6 dec_1964
    (by rw [hr6 .x5 (by decide), hr5 .x5 (by decide), hr4 .x5, hr3 .x5, hr2 .x5, hx5_1,
            show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hdb8.1 hdb8.2.1 hdb8.2.2 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx28_8, hr8⟩ := step_li_nat_ex (idx := 1965) (rd_nat := 0)
    (by omega) hpc7 dec_1965 (by decide) rfl (by decide)
  have hm84 : s8.mem = s4.mem := hm8.trans (hm7.trans (hm6.trans hm5))
  have hregs8 : FPRegs dlay.toFPLayout s8 := FPRegs.of_sregs (fun reg hreg => by
    have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 := by
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr8 reg hne_r.2.2.2).trans ((hr7 reg hne_r.2.2.1).trans ((hr6 reg hne_r.2.1).trans
      ((hr5 reg hne_r.2.1).trans ((hr4 reg).trans ((hr3 reg).trans ((hr2 reg).trans
        (hr1 reg (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) hne_r.1 hne_r.2.1)))))))) hregs
  have hbx_disj_db : ∀ t < q, ¬ (dlay.bestXAddr t = dlay.db ∨ InRange (dlay.bestXAddr t) (dlay.db + 24) (dlay.db + 64)) := fun t ht h => by
    have h1 := dlay.enumEnd_eq
    unfold InRange at h; simp only [FPSlideDualLayout.db, EnumLayout.bestXAddr, EnumLayout.enumEnd,
      EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase,
      EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase,
      FP_MAX_Q, DBKZ_K, FP_L_W] at h h1
    rcases h with h | h <;> omega
  obtain ⟨s9, r9, hpc9, hregs9, hx5_9, hx11_9, hmem9, hu9⟩ := ep_cp_loop dlay bestX hqK q 0 s8 (by omega)
    hpc8 hregs8
    (by rw [hr8 .x5 (by decide), hr7 .x5 (by decide), hr6 .x5 (by decide), hr5 .x5 (by decide),
            hr4 .x5, hr3 .x5, hr2 .x5, hx5_1])
    (by rw [hr8 .x6 (by decide), hr7 .x6 (by decide), hx6_6, rdW_of_mem_eq hm5, hmem_s_4 _ heb_lt64 hdisj_eb, hbx_ptr])
    (by rw [hr8 .x7 (by decide), hx7_7, rdW_of_mem_eq (hm6.trans hm5), hmem_s_4 _ (by omega) (by unfold InRange; omega), hptrs.hpu])
    (by rw [hr8 .x11 (by decide), hr7 .x11 (by decide), hr6 .x11 (by decide), hr5 .x11 (by decide),
            hr4 .x11, hr3 .x11, hr2 .x11, hr1 .x11 (by decide) (by decide) (by decide), hx11])
    hx28_8
    (fun t ht => by
      have hlt64 : dlay.bestXAddr t < 2 ^ 64 := by
        have h1 := dlay.henum_lt
        simp only [EnumLayout.bestXAddr, EnumLayout.bestXBase, EnumLayout.xBase, EnumLayout.eb,
          fpEnumWords, FP_MAX_Q, DBKZ_K, FP_L_W] at h1 ⊢; omega
      rw [rdW_of_mem_eq hm84, hmem_s_4 _ hlt64 (hbx_disj_db t ht), hbx_w t ht])
    (fun t ht => by omega)
  -- 1932..1933: r := q - 1; SD r, 40(db)
  obtain ⟨s10, r10, hpc10, hm10, hx28_10, hr10⟩ := step_addi_neg1_ex (idx := 1974) (by omega) hpc9 dec_1974
    hx11_9 (by omega) (by omega) (by decide)
  obtain ⟨s11, r11, hpc11, hsd11_eq, hsd11_ne, hr11⟩ := step_sd_ex (idx := 1975) (addr := dlay.db + 40)
    (by omega) hpc10 dec_1975
    (by rw [hr10 .x5 (by decide), hx5_9, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
    hdb5.1 hdb5.2.1 hdb5.2.2
  have hregs11 : FPRegs dlay.toFPLayout s11 := FPRegs.of_sregs (fun reg hreg =>
    (hr11 reg).trans (hr10 reg (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregs9
  have hmem_s_11 : MemExcept s s11 (fun addr => (addr = dlay.db ∨ InRange addr (dlay.db + 24) (dlay.db + 64)) ∨
      InRange addr dlay.uBase (dlay.uBase + 8 * DBKZ_K)) :=
    ((hmem_s_4.trans (MemExcept.of_mem_eq hm84 _)).mono fun _ h => Or.inl h).trans
      ((hmem9.mono fun _ h => Or.inr h).trans
        (((MemExcept.of_mem_eq hm10 _).trans fun addr ha hne => hsd11_ne addr ha hne).mono fun addr ha => by
          subst ha; exact Or.inl (Or.inr ⟨by omega, by omega⟩)))
  have hdisj_db_u9 : ∀ off < 192, ¬ InRange (dlay.db + off) dlay.uBase (dlay.uBase + 8 * DBKZ_K) :=
    fun off hoff h => by unfold InRange at h; simp only [FPSlideDualLayout.uBase] at h; omega
  have hptrs11 : SDPtrs dlay s11 := {
    hpu := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hpu,
    hpdsb := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hpdsb,
    hpdd := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hpdd,
    hpdmu := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hpdmu,
    hpdeb := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hpdeb,
    hpeb0 := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hpeb0,
    hs0 := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hs0,
    hs3 := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hs3,
    hs4 := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hs4,
    hs5 := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hs5,
    hs6 := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hs6,
    hs7 := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hs7,
    hs8 := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hs8,
    hs9 := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hs9,
    hs10 := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hs10,
    hs11 := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hs11
  }
  have hra11 : rdW s11 (dlay.db + 0) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hsd11_ne _ (by omega) (by omega), rdW_of_mem_eq hm10, hmem9 _ (by omega) (hdisj_db_u9 0 (by omega)),
        rdW_of_mem_eq hm84, hsd4_ne _ (by omega) (by omega), hsd3_ne _ (by omega) (by omega), hsd2_eq,
        hr1 .x1 (by decide) (by decide) (by decide), hra]
  have ha11 : rdW s11 (dlay.db + 24) = BitVec.ofNat 64 a := by
    rw [hsd11_ne _ (by omega) (by omega), rdW_of_mem_eq hm10, hmem9 _ (by omega) (hdisj_db_u9 24 (by omega)),
        rdW_of_mem_eq hm84, hsd4_ne _ (by omega) (by omega), hsd3_eq, hr2 .x10,
        hr1 .x10 (by decide) (by decide) (by decide), hx10]
  have hu11 : ∀ t < q, rdW s11 (dlay.uAddr t) = BitVec.ofInt 64 (bestX t) := fun t ht => by
    have hlt64 : dlay.uAddr t < 2 ^ 64 := by
      have := dlay.hsd_lt; unfold sdExtraWords at this; simp only [FPSlideDualLayout.uAddr, FPSlideDualLayout.uBase, FPSlideDualLayout.db]; omega
    rw [hsd11_ne _ hlt64 (by simp only [FPSlideDualLayout.uAddr, FPSlideDualLayout.uBase]; omega), rdW_of_mem_eq hm10, hu9 t ht]
  have hB11 : ∀ row < k, ∀ c < k, getS s11 (dlay.bAddr row c) FP_L_B = B row c := fun row hrow c hc => by
    refine (getS_congr fun j hj => hmem_s_11 _ (by
      have := ((dlay.bAddr_ok hrow hc).word hj).1; unfold MEMORY_BYTES at this; omega) (by
        have he := dlay.enumEnd_eq; have hs := dlay.sbEnd_eq
        have hcol : c * (8 * FP_L_B) + 8 * j < dlay.bStride := by
          have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
          have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
          have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
          omega
        have hrow_end : row * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hrow
        unfold InRange
        simp only [FPLayout.bAddr, FPLayout.btmpBase, FPLayout.dBase, FPLayout.rBase,
          FPLayout.muRowBase, FPLayout.muBase, FPLayout.sbEnd, EnumLayout.eb,
          FPSlideDualLayout.db, FPSlideDualLayout.uBase] at he hs ⊢
        rintro ((h | h) | h) <;> omega)).trans (hB row hrow c hc)
  obtain ⟨sf, g, B', rf, hpcf, hregsf, hmemf, hblkf, hgnz, hsumf, hrmf, hBf⟩ :=
    ep_r_loop dlay haq hqK hLB_pos hLB_le_W hLB_lt hLmu_lt hMult_lt hConst_lt hBu_lt hPhi_fit hret
      (q - 1) bestX B s11 (by omega) (fun t h1 h2 => by omega)
      (by obtain ⟨t, ht, htnz⟩ := hnz; exact ⟨t, by omega, htnz⟩)
      hbx_b hphi hrmax hpc11 hregs11 hptrs11 hra11 ha11 (by rw [hsd11_eq, hx28_10]) hu11 hB11
  have r_pre : GuardedRunsLe regions s s11 (26 + 8 * q) (26 + 8 * q) :=
    ((((((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
      (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo
      (GuardedRunsLe.of_exact r8)).thenDo r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo
      (GuardedRunsLe.of_exact r11)).mono (by omega) (by omega)
  have hmem_all : MemExcept s sf (PrimalEuclidMod dlay a q) :=
    (hmem_s_11.mono fun addr h => by
      rcases h with h | h
      · exact Or.inr h
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))).trans hmemf
  have hcy_le : (26 + 8 * q) + (36 + (q - 1) * (64 + (4 * Bu + 5) * cyEuclidPrimalStep k)) ≤
      cyEuclidPrimal k q Bu := by
    unfold cyEuclidPrimal
    have : (q - 1) * (64 + (4 * Bu + 5) * cyEuclidPrimalStep k) ≤
        q * (64 + (4 * Bu + 5) * cyEuclidPrimalStep k) := Nat.mul_le_mul_right _ (by omega)
    omega
  exact ⟨sf, g, B', (r_pre.thenDo rf).mono hcy_le hcy_le, hpcf, hregsf, hmem_all, hblkf, hgnz, hsumf, hrmf, hBf⟩

end HermiteSVP.Gen
