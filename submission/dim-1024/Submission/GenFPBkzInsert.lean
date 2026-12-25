import Submission.FPBkzLayout

/-!
# Certified RV64IM Unimodular Telescoping Insertion (`fpbkz_insert`, `1767..1924`)

Certifies `fpbkz_insert(a0 = pos, a1 = m)` (`1767..1924`):
1. `ins_abs_lp` (`1772..1807`): flips negative `best_c[u]` to `|best_c[u]|` and negates row `pos + u`.
2. `ins_gcd_while` (`1816..1916`): nonnegative 2-row Euclidean GCD via `DIV`, `bi_mul_small`,
   `bi_add`, and 3-way `bi_copy` row swaps, maintaining the exact nonnegative coefficient invariant
   (`euclid2_nonneg_bounds`) so every intermediate entry fits in `FP_L_B = 5` limbs.
3. `ins_gcd_outer` (`1812..1921`) & `run_fpbkz_insert` (`1767..1924`): telescopes `j = m - 1`
   down to `1`, preserving `SameRowLat`, `(Matrix.of Bf).det ≠ 0`, and `bD` outside `(pos, pos + m)`,
   achieving `(bD (gramMat Bf) (pos + 1) : ℚ) ≤ (bD (gramMat B) pos : ℚ) * projSqNormQ B pos m hstop best_c`,
   and bounding every post-insertion row squared norm `rowSqQ Bf r ≤ (2 : ℚ) ^ 1132`.
-/

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP HermiteSVP.FPBkz

-- =====================================================================
-- 1. Pure Helpers: Signed Negation, Row Norm Bounds, Euclid Measure
-- =====================================================================

/-- Exact signed negation from `run_bi_neg`'s unsigned modulo postcondition. -/
theorem getS_neg_of_bi_neg {s s' : State} {dst src L : Nat} (hL : 0 < L)
    (hneg : getU s' dst L = (2 ^ (64 * L) - getU s src L) % 2 ^ (64 * L))
    (hlo : -(2 ^ (64 * L - 1) : Int) < getS s src L) :
    getS s' dst L = -getS s src L := by
  have h1 := getS_sub_getU_mod s' dst L
  have h2 := getS_sub_getU_mod s src L
  have hU_le : getU s src L ≤ 2 ^ (64 * L) := (getU_lt s src L).le
  have h3 : ((getU s' dst L : Int) + (getU s src L : Int)) % (2 ^ (64 * L) : Int) = 0 := by
    rw [hneg]
    have hcast : (((2 ^ (64 * L) - getU s src L) % 2 ^ (64 * L) : Nat) : Int) =
        ((2 ^ (64 * L) : Int) - (getU s src L : Int)) % (2 ^ (64 * L) : Int) := by
      rw [Int.natCast_emod, Nat.cast_sub hU_le]; push_cast; rfl
    rw [hcast]
    have hdiv := Int.mul_ediv_add_emod ((2 ^ (64 * L) : Int) - (getU s src L : Int)) (2 ^ (64 * L) : Int)
    have heq : ((2 ^ (64 * L) : Int) - (getU s src L : Int)) % (2 ^ (64 * L) : Int) + (getU s src L : Int) =
        (2 ^ (64 * L) : Int) * (1 - ((2 ^ (64 * L) : Int) - (getU s src L : Int)) / (2 ^ (64 * L) : Int)) := by
      linarith
    rw [heq]; exact Int.mul_emod_right _ _
  have hd : (getS s' dst L - (-getS s src L)) % (2 ^ (64 * L) : Int) = 0 := by
    obtain ⟨q1, hq1⟩ := Int.dvd_of_emod_eq_zero h1
    obtain ⟨q2, hq2⟩ := Int.dvd_of_emod_eq_zero h2
    obtain ⟨q3, hq3⟩ := Int.dvd_of_emod_eq_zero h3
    have heq : getS s' dst L - (-getS s src L) =
        (getS s' dst L - (getU s' dst L : Int)) + (getS s src L - (getU s src L : Int)) +
        ((getU s' dst L : Int) + (getU s src L : Int)) := by ring
    rw [heq, hq1, hq2, hq3]
    have : (2 ^ (64 * L) : Int) * q1 + (2 ^ (64 * L) : Int) * q2 + (2 ^ (64 * L) : Int) * q3 =
        (2 ^ (64 * L) : Int) * (q1 + q2 + q3) := by ring
    rw [this]; exact Int.mul_emod_right _ _
  have hb := getS_bounds s' dst L hL
  have hbs := getS_bounds s src L hL
  exact eq_of_mod_pow64 hL hd hb.1 hb.2 (by linarith) (by linarith)

theorem abs_le_of_sq_le_sq {x M : ℚ} (hM : 0 ≤ M) (h : |x| ^ 2 ≤ M ^ 2) : |x| ≤ M := by
  nlinarith [abs_nonneg x]

/-- Entry magnitude from `rowSqQ`: if `rowSqQ B r ≤ M^2` (`M ≥ 0`), then `|B r c| ≤ M`. -/
theorem entry_abs_le_of_rowSqQ {k : Nat} {B : Fin k → Fin k → Int} {r c : Nat}
    (hr : r < k) (hc : c < k) {M : ℚ} (hM : 0 ≤ M) (hsq : rowSqQ B r hr ≤ M ^ 2) :
    |(B ⟨r, hr⟩ ⟨c, hc⟩ : ℚ)| ≤ M := by
  rw [rowSqQ_eq_sum] at hsq
  have hterm : (B ⟨r, hr⟩ ⟨c, hc⟩ : ℚ) ^ 2 ≤ ∑ j : Fin k, (B ⟨r, hr⟩ j : ℚ) ^ 2 :=
    Finset.single_le_sum (f := fun j : Fin k => (B ⟨r, hr⟩ j : ℚ) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ (⟨c, hc⟩ : Fin k))
  have hle : |(B ⟨r, hr⟩ ⟨c, hc⟩ : ℚ)| ^ 2 ≤ M ^ 2 := by rw [sq_abs]; linarith
  nlinarith [abs_nonneg (B ⟨r, hr⟩ ⟨c, hc⟩ : ℚ)]

/-- Triangle inequality for Euclidean squared norm of a 2-row integer linear combination. -/
theorem sum_sq_lincomb2 {k : Nat} (u w : Fin k → Int) {p q : Int} {Au Aw : ℚ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hAu : 0 ≤ Au) (hAw : 0 ≤ Aw)
    (hu : ∑ c : Fin k, (u c : ℚ) ^ 2 ≤ Au ^ 2)
    (hw : ∑ c : Fin k, (w c : ℚ) ^ 2 ≤ Aw ^ 2) :
    ∑ c : Fin k, ((p * u c + q * w c : Int) : ℚ) ^ 2 ≤ ((p : ℚ) * Au + (q : ℚ) * Aw) ^ 2 := by
  have hpQ : (0 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hqQ : (0 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin k)))
    (f := fun c => (u c : ℚ)) (g := fun c => (w c : ℚ))
  have hdot_sq : (∑ c : Fin k, (u c : ℚ) * (w c : ℚ)) ^ 2 ≤ (Au * Aw) ^ 2 := by
    calc (∑ c : Fin k, (u c : ℚ) * (w c : ℚ)) ^ 2
        ≤ (∑ c : Fin k, (u c : ℚ) ^ 2) * (∑ c : Fin k, (w c : ℚ) ^ 2) := hcs
      _ ≤ Au ^ 2 * Aw ^ 2 := mul_le_mul hu hw (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
      _ = (Au * Aw) ^ 2 := by ring
  have hdot : ∑ c : Fin k, (u c : ℚ) * (w c : ℚ) ≤ Au * Aw := by
    nlinarith [mul_nonneg hAu hAw]
  have hexp : ∑ c : Fin k, ((p * u c + q * w c : Int) : ℚ) ^ 2 =
      (p : ℚ) ^ 2 * (∑ c : Fin k, (u c : ℚ) ^ 2) +
      2 * (p : ℚ) * (q : ℚ) * (∑ c : Fin k, (u c : ℚ) * (w c : ℚ)) +
      (q : ℚ) ^ 2 * (∑ c : Fin k, (w c : ℚ) ^ 2) := by
    have h1 : ∀ c : Fin k, ((p * u c + q * w c : Int) : ℚ) ^ 2 =
        (p : ℚ) ^ 2 * (u c : ℚ) ^ 2 + 2 * (p : ℚ) * (q : ℚ) * ((u c : ℚ) * (w c : ℚ)) +
        (q : ℚ) ^ 2 * (w c : ℚ) ^ 2 := fun c => by push_cast; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp]
  have h1 : (p : ℚ) ^ 2 * (∑ c : Fin k, (u c : ℚ) ^ 2) ≤ (p : ℚ) ^ 2 * Au ^ 2 :=
    mul_le_mul_of_nonneg_left hu (sq_nonneg _)
  have h2 : 2 * (p : ℚ) * (q : ℚ) * (∑ c : Fin k, (u c : ℚ) * (w c : ℚ)) ≤
      2 * (p : ℚ) * (q : ℚ) * (Au * Aw) :=
    mul_le_mul_of_nonneg_left hdot (by positivity)
  have h3 : (q : ℚ) ^ 2 * (∑ c : Fin k, (w c : ℚ) ^ 2) ≤ (q : ℚ) ^ 2 * Aw ^ 2 :=
    mul_le_mul_of_nonneg_left hw (sq_nonneg _)
  linarith [show ((p : ℚ) * Au + (q : ℚ) * Aw) ^ 2 =
      (p : ℚ) ^ 2 * Au ^ 2 + 2 * (p : ℚ) * (q : ℚ) * (Au * Aw) + (q : ℚ) ^ 2 * Aw ^ 2 by ring]

/-- Triangle inequality for a nonnegative linear combination of `m` rows. -/
theorem sum_sq_lincomb_finset {k m : Nat} (B : Fin m → Fin k → Int) (a : Fin m → Nat)
    {M : ℚ} (hM : 0 ≤ M) (hB : ∀ i : Fin m, ∑ c : Fin k, (B i c : ℚ) ^ 2 ≤ M ^ 2) :
    ∑ c : Fin k, (∑ i : Fin m, (a i : ℚ) * (B i c : ℚ)) ^ 2 ≤
      ((∑ i : Fin m, (a i : ℚ)) * M) ^ 2 := by
  have hdot : ∀ i j : Fin m, ∑ c : Fin k, (B i c : ℚ) * (B j c : ℚ) ≤ M ^ 2 := by
    intro i j
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin k)))
      (f := fun c => (B i c : ℚ)) (g := fun c => (B j c : ℚ))
    have hsq : (∑ c : Fin k, (B i c : ℚ) * (B j c : ℚ)) ^ 2 ≤ (M ^ 2) ^ 2 := by
      calc (∑ c : Fin k, (B i c : ℚ) * (B j c : ℚ)) ^ 2
          ≤ (∑ c : Fin k, (B i c : ℚ) ^ 2) * (∑ c : Fin k, (B j c : ℚ) ^ 2) := hcs
        _ ≤ M ^ 2 * M ^ 2 := mul_le_mul (hB i) (hB j) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
        _ = (M ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg M]
  have hexp : ∑ c : Fin k, (∑ i : Fin m, (a i : ℚ) * (B i c : ℚ)) ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m, (a i : ℚ) * (a j : ℚ) * (∑ c : Fin k, (B i c : ℚ) * (B j c : ℚ)) := by
    calc ∑ c : Fin k, (∑ i : Fin m, (a i : ℚ) * (B i c : ℚ)) ^ 2
        = ∑ c : Fin k, ∑ i : Fin m, ∑ j : Fin m,
            ((a i : ℚ) * (a j : ℚ)) * ((B i c : ℚ) * (B j c : ℚ)) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin m, ∑ j : Fin m, ∑ c : Fin k,
            ((a i : ℚ) * (a j : ℚ)) * ((B i c : ℚ) * (B j c : ℚ)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin m, ∑ j : Fin m, (a i : ℚ) * (a j : ℚ) * (∑ c : Fin k, (B i c : ℚ) * (B j c : ℚ)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  rw [hexp]
  calc ∑ i : Fin m, ∑ j : Fin m, (a i : ℚ) * (a j : ℚ) * (∑ c : Fin k, (B i c : ℚ) * (B j c : ℚ))
      ≤ ∑ i : Fin m, ∑ j : Fin m, (a i : ℚ) * (a j : ℚ) * M ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hdot i j) (by positivity)
    _ = ((∑ i : Fin m, (a i : ℚ)) * M) ^ 2 := by
        rw [mul_pow, sq (∑ i : Fin m, (a i : ℚ)), Finset.sum_mul]
        simp_rw [Finset.mul_sum, Finset.sum_mul]

/-- Termination measure for nonnegative 2-row Euclidean GCD. -/
def euclidMes (a b : Nat) : Nat :=
  if b = 0 then 0
  else if a = 0 then 1
  else 2 * (Nat.log2 a + Nat.log2 b + 2) + (if b < a then 1 else 0)

theorem euclidMes_le_81 {a b : Nat} (ha : a < 2 ^ 28) (hb : b < 2 ^ 28) :
    euclidMes a b ≤ 113 := by
  unfold euclidMes
  have hla : Nat.log2 a ≤ 27 := by
    by_cases h0 : a = 0
    · subst h0; simp
    · have := (Nat.log2_lt h0).mpr ha; omega
  have hlb : Nat.log2 b ≤ 27 := by
    by_cases h0 : b = 0
    · subst h0; simp
    · have := (Nat.log2_lt h0).mpr hb; omega
  split_ifs <;> omega

theorem euclidMes_mod_lt {a b : Nat} (ha : 0 < a) (hba : a ≤ b) :
    euclidMes a (b % a) < euclidMes a b := by
  have hb0 : b ≠ 0 := by omega
  have ha0 : a ≠ 0 := by omega
  have hnotlt : ¬(b < a) := by omega
  have hcur : euclidMes a b = 2 * (Nat.log2 a + Nat.log2 b + 2) := by
    unfold euclidMes; simp [hb0, ha0, hnotlt]
  rw [hcur]
  by_cases hmod0 : b % a = 0
  · unfold euclidMes; simp [hmod0]
  · have h2mod : 2 * (b % a) < b := by
      have h1 : b % a < a := Nat.mod_lt b ha
      have hdiv := Nat.div_add_mod b a
      have hq1 : 1 ≤ b / a := (Nat.le_div_iff_mul_le ha).mpr (by omega)
      by_cases hq2 : 2 ≤ b / a
      · have : 2 * a ≤ (b / a) * a := Nat.mul_le_mul_right a hq2
        rw [mul_comm] at hdiv; omega
      · have hqe : b / a = 1 := by omega
        rw [hqe, mul_one] at hdiv; omega
    have hlog : Nat.log2 (b % a) + 1 ≤ Nat.log2 b := by
      have hpow : 2 ^ Nat.log2 (b % a) ≤ b % a := Nat.log2_self_le hmod0
      have hpow1 : 2 ^ (Nat.log2 (b % a) + 1) ≤ b := by
        rw [pow_succ]; omega
      exact (Nat.le_log2 hb0).mpr hpow1
    unfold euclidMes
    simp only [hmod0, ha0, ↓reduceIte]
    split_ifs <;> omega

-- =====================================================================
-- 2. Cycle Budget & Memory Framing (`InsMod`)
-- =====================================================================

def cyInsNegCol (k : Nat) : Nat := 146 * k + 12
def cyInsAbsLp (k m : Nat) : Nat := m * (cyInsNegCol k + 35) + 13
def cyInsAddCol (k : Nat) : Nat := 348 * k + 12
def cyInsSwapCol (k : Nat) : Nat := 318 * k + 12
def cyInsWhileIter (k : Nat) : Nat := 348 * k + 41
def cyInsWhile (k : Nat) : Nat := 113 * cyInsWhileIter k + 16
def cyInsOuter (k m : Nat) : Nat := (m - 1) * (cyInsWhile k + 27) + 13
def cyInsert (k m : Nat) : Nat := 14 + cyInsAbsLp k m + 13 + cyInsOuter k m + 12

/-- Addresses modified by inner loops of `fpbkz_insert` (excludes `OFF_RA_SUB`, `OFF_RA_RUN`, `OFF_TOUR`). -/
def InsLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) (a : Nat) : Prop :=
  InRange a (bl.lay.slot 0) (bl.lay.slot 0 + 8 * FP_L_B) ∨
  InRange a bl.lay.bBase bl.lay.btmpBase ∨
  InRange a (bl.bkzBase + OFF_POS) (bl.bkzBase + OFF_QDIV + 8) ∨
  InRange a (bl.bkzBase + OFF_BEST_C) (bl.bkzBase + OFF_BEST_C + 8 * BKZ_BETA)

/-- Exact set of addresses modified by `fpbkz_insert`: strictly disjoint from `OFF_RA_RUN`,
`OFF_TOUR`, `slot 20 (T_ONE)`, `sb + 104`, `sb + 120`, `dBase..sbEnd`. -/
def InsMod {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) (a : Nat) : Prop :=
  a = bl.bkzBase + OFF_RA_SUB ∨ InsLoopMod bl a

theorem insLoopMod_disjoint_ra_sub {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) : ¬ InsLoopMod bl (bl.bkzBase + OFF_RA_SUB) := by
  have h1 : bl.lay.btmpBase ≤ bl.bkzBase := by
    unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase; omega
  have h2 : bl.lay.slot 0 + 8 * FP_L_B ≤ bl.lay.bBase := by
    unfold FPLayout.slot FPLayout.bBase FP_L_B FP_L_W; omega
  have h3 : bl.lay.bBase ≤ bl.lay.btmpBase := by unfold FPLayout.btmpBase; omega
  intro h
  rcases h with h | h | h | h <;>
    simp only [InRange, OFF_RA_SUB, OFF_POS, OFF_QDIV, OFF_BEST_C] at h <;> omega

theorem insMod_subset_bkzMod {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {a : Nat} (ha : InsMod bl a) : bl.BkzMod a := by
  have hsb := bl.sb_le_bkzBase
  rcases ha with h | (h | h | h | h)
  · subst h
    refine ⟨by omega, ?_⟩
    unfold BkzLayout.bkzEnd OFF_RA_SUB BKZ_EXTRA_WORDS; omega
  · simp only [InRange, FPLayout.slot, FPLayout.tb, FP_L_B] at h
    refine ⟨by omega, ?_⟩
    unfold BkzLayout.bkzEnd BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase
      FPLayout.rBase FPLayout.dBase FPLayout.btmpBase FPLayout.bBase FPLayout.tb FP_L_W
    omega
  · simp only [InRange] at h
    refine ⟨?_, ?_⟩
    · unfold FPLayout.bBase FPLayout.tb at h; omega
    · unfold BkzLayout.bkzEnd BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase
        FPLayout.rBase FPLayout.dBase
      omega
  · simp only [InRange, OFF_POS, OFF_QDIV] at h
    refine ⟨by omega, ?_⟩
    unfold BkzLayout.bkzEnd BKZ_EXTRA_WORDS; omega
  · simp only [InRange, OFF_BEST_C, BKZ_BETA] at h
    refine ⟨by omega, ?_⟩
    unfold BkzLayout.bkzEnd BKZ_EXTRA_WORDS; omega

theorem insMod_disjoint_hdr_run {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) :
    ¬ InsMod bl (bl.bkzBase + OFF_RA_RUN) ∧ ¬ InsMod bl (bl.bkzBase + OFF_TOUR) := by
  have h1 : bl.lay.btmpBase ≤ bl.bkzBase := by
    unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase
    omega
  have h2 : bl.lay.slot 0 + 8 * FP_L_B ≤ bl.lay.bBase := by
    unfold FPLayout.slot FPLayout.bBase FP_L_B FP_L_W; omega
  have h3 : bl.lay.bBase ≤ bl.lay.btmpBase := by
    unfold FPLayout.btmpBase; omega
  constructor <;> (intro h; rcases h with h|(h|h|h|h) <;>
    simp only [InRange, OFF_RA_RUN, OFF_RA_SUB, OFF_TOUR, OFF_POS, OFF_QDIV, OFF_BEST_C] at h <;> omega)

theorem insMod_disjoint_slot20 {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {w : Nat} (hw : w < FP_L_W) :
    ¬ InsMod bl (bl.lay.slot 20 + 8 * w) := by
  have h1 : bl.lay.bBase ≤ bl.bkzBase := by
    unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase
      FPLayout.dBase FPLayout.btmpBase
    omega
  have h2 : bl.lay.bBase ≤ bl.lay.btmpBase := by unfold FPLayout.btmpBase; omega
  intro h
  rcases h with h | (h | h | h | h) <;>
    simp only [InRange, FPLayout.slot, FPLayout.bBase, FP_L_B, FP_L_W, OFF_RA_SUB, OFF_POS, OFF_QDIV, OFF_BEST_C] at h h1 hw ⊢ <;>
    omega

theorem insMod_disjoint_sb104_120 {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) :
    ¬ InsMod bl (bl.lay.sb + 104) ∧ ¬ InsMod bl (bl.lay.sb + 120) := by
  have hsb := bl.sb_le_bkzBase
  have h1 : bl.lay.sb + 256 ≤ bl.lay.bBase := by unfold FPLayout.bBase FPLayout.tb; omega
  have h2 : bl.lay.bBase ≤ bl.bkzBase := by
    unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase
      FPLayout.dBase FPLayout.btmpBase
    omega
  constructor <;> (intro h; rcases h with h|(h|h|h|h) <;>
    simp only [InRange, FPLayout.slot, FPLayout.tb, OFF_RA_SUB, OFF_POS, OFF_QDIV, OFF_BEST_C] at h <;> omega)

/-- Helper: `FPRegs` preserved by single-register write to non-S-register. -/
private theorem fpRegs_of_ne {regions : MemoryRegions} {k inL outL : Nat}
    {lay : FPLayout regions k inL outL} {s s' : State} {rd : Reg}
    (h : ∀ r, r ≠ rd → s'.getReg r = s.getReg r) (hns : ¬ IsSReg rd) (hr : FPRegs lay s) :
    FPRegs lay s' :=
  FPRegs.of_sregs (fun r hrs => h r (fun heq => hns (heq ▸ hrs))) hr

private theorem not_isSReg_x1 : ¬ IsSReg .x1 := by simp [IsSReg]
private theorem not_isSReg_x5 : ¬ IsSReg .x5 := by simp [IsSReg]
private theorem not_isSReg_x6 : ¬ IsSReg .x6 := by simp [IsSReg]
private theorem not_isSReg_x7 : ¬ IsSReg .x7 := by simp [IsSReg]
private theorem not_isSReg_x10 : ¬ IsSReg .x10 := by simp [IsSReg]
private theorem not_isSReg_x11 : ¬ IsSReg .x11 := by simp [IsSReg]
private theorem not_isSReg_x12 : ¬ IsSReg .x12 := by simp [IsSReg]
private theorem not_isSReg_x13 : ¬ IsSReg .x13 := by simp [IsSReg]
private theorem not_isSReg_x28 : ¬ IsSReg .x28 := by simp [IsSReg]
private theorem not_isSReg_x29 : ¬ IsSReg .x29 := by simp [IsSReg]
private theorem not_isSReg_x30 : ¬ IsSReg .x30 := by simp [IsSReg]
private theorem not_isSReg_x31 : ¬ IsSReg .x31 := by simp [IsSReg]

private theorem fpRegs_of_get_bkz_base {regions : MemoryRegions} {k inL outL : Nat}
    {lay : FPLayout regions k inL outL} {s s' : State}
    (h : ∀ r, r ≠ .x28 → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r) (hr : FPRegs lay s) :
    FPRegs lay s' :=
  FPRegs.of_sregs (fun r hrs => h r
    (fun heq => not_isSReg_x28 (heq ▸ hrs))
    (fun heq => not_isSReg_x30 (heq ▸ hrs))
    (fun heq => not_isSReg_x31 (heq ▸ hrs))) hr

private theorem bAddr_in_bRange {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {r c : Nat} (hr : r < k) (hc : c < k) :
    lay.bBase ≤ lay.bAddr r c ∧ lay.bAddr r c + 8 * FP_L_B ≤ lay.btmpBase := by
  have hrc : r * k + c + 1 ≤ k * k := by
    have : r * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
    omega
  have h1 : (r * k + c + 1) * (8 * FP_L_B) ≤ (k * k) * (8 * FP_L_B) :=
    Nat.mul_le_mul_right _ hrc
  simp only [FPLayout.bAddr, FPLayout.btmpBase, FPLayout.bStride]
  constructor
  · omega
  · have heq1 : r * (8 * FP_L_B * k) + c * (8 * FP_L_B) + 8 * FP_L_B = (r * k + c + 1) * (8 * FP_L_B) := by ring
    have heq2 : k * (8 * FP_L_B * k) = (k * k) * (8 * FP_L_B) := by ring
    omega

private theorem bAddr_disjoint {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {r1 c1 r2 c2 : Nat}
    (hc1 : c1 < k) (hc2 : c2 < k) (hne : r1 ≠ r2 ∨ c1 ≠ c2) :
    lay.bAddr r1 c1 + 8 * FP_L_B ≤ lay.bAddr r2 c2 ∨ lay.bAddr r2 c2 + 8 * FP_L_B ≤ lay.bAddr r1 c1 := by
  simp only [FPLayout.bAddr, FPLayout.bStride]
  have h1 : lay.bBase + r1 * (8 * FP_L_B * k) + c1 * (8 * FP_L_B) = lay.bBase + (r1 * k + c1) * (8 * FP_L_B) := by ring
  have h2 : lay.bBase + r2 * (8 * FP_L_B * k) + c2 * (8 * FP_L_B) = lay.bBase + (r2 * k + c2) * (8 * FP_L_B) := by ring
  rw [h1, h2]
  have hne_idx : r1 * k + c1 ≠ r2 * k + c2 := by
    intro heq
    have hq : (r1 * k + c1) / k = (r2 * k + c2) / k := congrArg (· / k) heq
    have hrm : (r1 * k + c1) % k = (r2 * k + c2) % k := congrArg (· % k) heq
    have hk0 : 0 < k := by omega
    rw [mul_comm r1 k, mul_comm r2 k] at hq hrm
    rw [Nat.mul_add_div hk0, Nat.mul_add_div hk0, Nat.div_eq_of_lt hc1, Nat.div_eq_of_lt hc2, add_zero, add_zero] at hq
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hrm
    rcases hne with h | h <;> exact h (by assumption)
  rcases lt_or_gt_of_ne hne_idx with hlt | hgt
  · left
    have := Nat.mul_le_mul_right (8 * FP_L_B) (show r1 * k + c1 + 1 ≤ r2 * k + c2 by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  · right
    have := Nat.mul_le_mul_right (8 * FP_L_B) (show r2 * k + c2 + 1 ≤ r1 * k + c1 by omega)
    rw [Nat.add_mul, one_mul] at this; omega

-- =====================================================================
-- 3. `ins_neg_col` (`1784..1802` → `1803`): Negate Row `pos + u`
-- =====================================================================

private theorem ins_neg_col_loop {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {pos u : Nat}
    (hrow : pos + u < k) (B : Fin k → Fin k → Int)
    (hfit : ∀ c : Fin k, -(2 ^ (64 * FP_L_B - 1) : Int) < B ⟨pos + u, hrow⟩ c) :
    ∀ (rem col : Nat) (s : State),
      col + rem = k →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ins_neg_col) →
      FPRegs bl.lay s →
      rdW s (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos →
      rdW s (bl.bkzBase + OFF_U) = BitVec.ofNat 64 u →
      rdW s (bl.bkzBase + OFF_COL) = BitVec.ofNat 64 col →
      (∀ r c (hr : r < k) (hc : c < k), getS s (bl.lay.bAddr r c) FP_L_B =
        if r = pos + u ∧ c < col then -B ⟨r, hr⟩ ⟨c, hc⟩ else B ⟨r, hr⟩ ⟨c, hc⟩) →
      ∃ sf : State, GuardedRunsLe regions s sf (146 * rem + 12) (146 * rem + 12) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ins_abs_next) ∧
        FPRegs bl.lay sf ∧
        MemExcept s sf (fun a => InRange a bl.lay.bBase bl.lay.btmpBase ∨ a = bl.bkzBase + OFF_COL) ∧
        (∀ r c (hr : r < k) (hc : c < k),
          getS sf (bl.lay.bAddr r c) FP_L_B = rowNeg B ⟨pos + u, hrow⟩ ⟨r, hr⟩ ⟨c, hc⟩) := by
  have hk1 := bl.lay.hk1
  have hkN := bl.lay.hkN
  have hbkz_lt : bl.bkzBase + 8 * BKZ_EXTRA_WORDS < 2 ^ 64 := bl.hbkz_lt
  have hpos_w := bl.hdr_word_ok (w := 3) (by decide)
  have hu_w := bl.hdr_word_ok (w := 6) (by decide)
  have hcol_w := bl.hdr_word_ok (w := 8) (by decide)
  intro rem
  induction rem with
  | zero =>
    intro col s hrem hpc hregs hpos hu hcol hB
    have hcol_eq : col = k := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1784)
      (by omega) hpc dec_1784
      (pc_jal_bwd (idx := 1784) (off := 2095796) (target := 1445) (by decide) (by decide) (by omega) (by omega))
      hregs
    have hregs1 := fpRegs_of_get_bkz_base hr1 hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1785) (addr := bl.bkzBase + OFF_COL) (by omega) hpc1 dec_1785
      (by rw [hx28_1, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hcol_w.toRead.1 hcol_w.toRead.2.1 hcol_w.toRead.2.2 (by decide)
    have hregs2 := fpRegs_of_ne hr2 not_isSReg_x5 hregs1
    have hx5_val : s2.getReg .x5 = BitVec.ofNat 64 k := by
      rw [hx5_2, rdW_of_mem_eq hm1, hcol, hcol_eq]
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2)
      (idx := 1786) (target := lbl_ins_abs_next) (by omega) hpc2 dec_1786
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx5_val, hregs2.hx8, bv64_bge_true_of_ge le_rfl (by unfold FP_N at hkN; omega), hpc2]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg s2.setPC (pc_branch_fwd (idx := 1786) (off := 68) (target := 1803) (by decide) (by omega)))
    have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    refine ⟨s3, ((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).mono (by omega) (by omega),
      hpc3, FPRegs.of_sregs (fun r _ => hr3 r) hregs2, MemExcept.of_mem_eq hm3_s _, fun r c hr hc => ?_⟩
    rw [getS_of_mem_eq hm3_s, hB r c hr hc]
    unfold rowNeg
    by_cases heq : r = pos + u
    · have hfeq : (⟨r, hr⟩ : Fin k) = ⟨pos + u, hrow⟩ := Fin.ext heq
      simp [heq, hfeq, hcol_eq, hc]
    · have hfeq : (⟨r, hr⟩ : Fin k) ≠ ⟨pos + u, hrow⟩ := fun h => heq (congrArg Fin.val h)
      simp [heq, hfeq]
  | succ rem ih =>
    intro col s hrem hpc hregs hpos hu hcol hB
    have hcol_lt : col < k := by omega
    -- 1784: call_get_bkz_base
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1784)
      (by omega) hpc dec_1784
      (pc_jal_bwd (idx := 1784) (off := 2095796) (target := 1445) (by decide) (by decide) (by omega) (by omega))
      hregs
    have hregs1 := fpRegs_of_get_bkz_base hr1 hregs
    -- 1785: LD x5, 64(x28) -> col
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1785) (addr := bl.bkzBase + OFF_COL) (by omega) hpc1 dec_1785
      (by rw [hx28_1, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hcol_w.toRead.1 hcol_w.toRead.2.1 hcol_w.toRead.2.2 (by decide)
    have hregs2 := fpRegs_of_ne hr2 not_isSReg_x5 hregs1
    have hx5_val : s2.getReg .x5 = BitVec.ofNat 64 col := by rw [hx5_2, rdW_of_mem_eq hm1, hcol]
    -- 1786: BGE x5, x8, 68 (not taken)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2)
      (idx := 1786) (target := 1787) (by omega) hpc2 dec_1786
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_val, hregs2.hx8, bv64_bge_false_of_lt hcol_lt (by unfold FP_N at hkN; omega), hpc2, pc_add4]; rfl)
    have hregs3 := FPRegs.of_sregs (fun r _ => hr3 r) hregs2
    have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hx28_3 : s3.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := (hr3 .x28).trans ((hr2 .x28 (by decide)).trans hx28_1)
    -- 1787: LD x6, 24(x28) -> pos
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3)
      (idx := 1787) (addr := bl.bkzBase + OFF_POS) (by omega) hpc3 dec_1787
      (by rw [hx28_3, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hpos_w.toRead.1 hpos_w.toRead.2.1 hpos_w.toRead.2.2 (by decide)
    have hregs4 := fpRegs_of_ne hr4 not_isSReg_x6 hregs3
    -- 1788: LD x7, 48(x28) -> u
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4)
      (idx := 1788) (addr := bl.bkzBase + OFF_U) (by omega) hpc4 dec_1788
      (by rw [(hr4 .x28 (by decide)).trans hx28_3, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hu_w.toRead.1 hu_w.toRead.2.1 hu_w.toRead.2.2 (by decide)
    have hregs5 := fpRegs_of_ne hr5 not_isSReg_x7 hregs4
    -- 1789: ADD x6, x6, x7 -> pos + u
    obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ := step_add_nat_ex (regions := regions) (s := s5)
      (idx := 1789) (rd := .x6) (a := pos) (b := u) (by omega) hpc5 dec_1789
      (by rw [hr5 .x6 (by decide), hx6_4, rdW_of_mem_eq hm3_s, hpos])
      (by rw [hx7_5, rdW_of_mem_eq (hm4.trans hm3_s), hu]) (by decide)
    have hregs6 := fpRegs_of_ne hr6 not_isSReg_x6 hregs5
    -- 1790: MUL x6, x6, x27 -> (pos + u) * bStride
    obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ := step_mul_nat_ex (regions := regions) (s := s6)
      (idx := 1790) (rd := .x6) (by omega) hpc6 dec_1790 hx6_6 hregs6.hx27 (by decide)
    have hregs7 := fpRegs_of_ne hr7 not_isSReg_x6 hregs6
    -- 1791: ADD x6, x19, x6 -> bBase + (pos + u) * bStride
    obtain ⟨s8, r8, hpc8, hm8, hx6_8, hr8⟩ := step_add_nat_ex (regions := regions) (s := s7)
      (idx := 1791) (rd := .x6) (by omega) hpc7 dec_1791 hregs7.hx19 hx6_7 (by decide)
    have hregs8 := fpRegs_of_ne hr8 not_isSReg_x6 hregs7
    -- 1792: LI x7, 40 (8 * FP_L_B)
    obtain ⟨s9, r9, hpc9, hm9, hx7_9, hr9⟩ := step_li_nat_ex (regions := regions) (s := s8)
      (idx := 1792) (rd := .x7) (rd_nat := 8 * FP_L_B) (by omega) hpc8 dec_1792 (by decide) (by decide) (by decide)
    have hregs9 := fpRegs_of_ne hr9 not_isSReg_x7 hregs8
    -- 1793: MUL x7, x5, x7 -> col * (8 * FP_L_B)
    have hx5_9 : s9.getReg .x5 = BitVec.ofNat 64 col :=
      (hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans
        ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5).trans hx5_val))))))
    obtain ⟨s10, r10, hpc10, hm10, hx7_10, hr10⟩ := step_mul_nat_ex (regions := regions) (s := s9)
      (idx := 1793) (rd := .x7) (by omega) hpc9 dec_1793 hx5_9 hx7_9 (by decide)
    have hregs10 := fpRegs_of_ne hr10 not_isSReg_x7 hregs9
    -- 1794: ADD x10, x6, x7 -> bAddr (pos + u) col
    obtain ⟨s11, r11, hpc11, hm11, hx10_11, hr11⟩ := step_add_nat_ex (regions := regions) (s := s10)
      (idx := 1794) (rd := .x10) (by omega) hpc10 dec_1794
      ((hr10 .x6 (by decide)).trans ((hr9 .x6 (by decide)).trans hx6_8)) hx7_10 (by decide)
    have hregs11 := fpRegs_of_ne hr11 not_isSReg_x10 hregs10
    -- 1795: ADDI x11, x10, 0
    obtain ⟨s12, r12, hpc12, hm12, hx11_12, hr12⟩ := step_addi_nat_ex (regions := regions) (s := s11)
      (idx := 1795) (rd := .x11) (off := 0) (by omega) hpc11 dec_1795 hx10_11 (by decide) (by decide) (by decide)
    have hregs12 := fpRegs_of_ne hr12 not_isSReg_x11 hregs11
    -- 1796: LI x12, FP_L_B (5)
    obtain ⟨s13, r13, hpc13, hm13, hx12_13, hr13⟩ := step_li_nat_ex (regions := regions) (s := s12)
      (idx := 1796) (rd := .x12) (rd_nat := FP_L_B) (by omega) hpc12 dec_1796 (by decide) (by decide) (by decide)
    have hregs13 := fpRegs_of_ne hr13 not_isSReg_x12 hregs12
    -- 1797: JAL x1, lbl_bi_neg (119)
    obtain ⟨s14, r14, hpc14, hm14, hx1_14, hr14⟩ := step_jal_ex (regions := regions) (s := s13)
      (idx := 1797) (target := lbl_bi_neg) (rd := .x1) (by omega) hpc13 dec_1797
      (pc_jal_bwd (idx := 1797) (off := 2090440) (target := 119) (by decide) (by decide) (by omega) (by omega))
      (by decide)
    have hregs14 := fpRegs_of_ne hr14 not_isSReg_x1 hregs13
    have hm14_s : s14.mem = s.mem :=
      hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans hm3_s))))))))))
    -- Call run_bi_neg
    have haddr_ok := bl.lay.bAddr_ok hrow hcol_lt
    have hx10_14 : s14.getReg .x10 = BitVec.ofNat 64 (bl.lay.bAddr (pos + u) col) := by
      rw [hr14 .x10 (by decide), hr13 .x10 (by decide), hr12 .x10 (by decide), hx10_11]; rfl
    have hx11_14 : s14.getReg .x11 = BitVec.ofNat 64 (bl.lay.bAddr (pos + u) col) := by
      rw [hr14 .x11 (by decide), hr13 .x11 (by decide), hx11_12, add_zero]; rfl
    obtain ⟨s15, r15, hpc15, hr15, hmem15, hneg15⟩ := run_bi_neg (regions := regions) (s := s14)
      (dst := bl.lay.bAddr (pos + u) col) (src := bl.lay.bAddr (pos + u) col) (L := FP_L_B) (ret := 1798)
      haddr_ok haddr_ok.toRead (Or.inl rfl) (by decide) (by omega) hpc14 hx1_14 hx10_14 hx11_14
      ((hr14 .x12 (by decide)).trans hx12_13)
    have hregs15 := FPRegs.of_leaf hr15 hregs14
    -- 1798: call_get_bkz_base
    obtain ⟨s16, r16, hpc16, hm16, hx28_16, hr16⟩ := call_get_bkz_base bl.lay hk1 (idx := 1798)
      (by omega) hpc15 dec_1798
      (pc_jal_bwd (idx := 1798) (off := 2095740) (target := 1445) (by decide) (by decide) (by omega) (by omega))
      hregs15
    have hregs16 := fpRegs_of_get_bkz_base hr16 hregs15
    -- 1799..1802: col := col + 1; J ins_neg_col
    obtain ⟨s17, r17, hpc17, hm17, hx5_17, hr17⟩ := step_ld_ex (regions := regions) (s := s16)
      (idx := 1799) (addr := bl.bkzBase + OFF_COL) (by omega) hpc16 dec_1799
      (by rw [hx28_16, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hcol_w.toRead.1 hcol_w.toRead.2.1 hcol_w.toRead.2.2 (by decide)
    have hregs17 := fpRegs_of_ne hr17 not_isSReg_x5 hregs16
    have hmem_s15 : MemOnlyIn s s15 (bl.lay.bAddr (pos + u) col) (bl.lay.bAddr (pos + u) col + 8 * FP_L_B) :=
      (MemOnlyIn.of_mem_eq hm14_s _ _).trans hmem15
    have hbr := bAddr_in_bRange bl.lay hrow hcol_lt
    have hbtmp_le : bl.lay.btmpBase ≤ bl.bkzBase := by
      unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase; omega
    have hcol_16 : rdW s16 (bl.bkzBase + OFF_COL) = BitVec.ofNat 64 col := by
      rw [rdW_of_mem_eq hm16, hmem_s15.rdW_eq (by unfold OFF_COL BKZ_EXTRA_WORDS at *; omega) (Or.inr (by omega)), hcol]
    obtain ⟨s18, r18, hpc18, hm18, hx5_18, hr18⟩ := step_addi_nat_ex (regions := regions) (s := s17)
      (idx := 1800) (rd := .x5) (a := col) (off := 1) (by omega) hpc17 dec_1800
      (hx5_17.trans hcol_16) (by decide) (by decide) (by decide)
    have hregs18 := fpRegs_of_ne hr18 not_isSReg_x5 hregs17
    obtain ⟨s19, r19, hpc19, hwr19, hfr19, hr19⟩ := step_sd_ex (regions := regions) (s := s18)
      (idx := 1801) (addr := bl.bkzBase + OFF_COL) (by omega) hpc18 dec_1801
      (by rw [(hr18 .x28 (by decide)).trans ((hr17 .x28 (by decide)).trans hx28_16),
              show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hcol_w.1 hcol_w.2.1 hcol_w.2.2
    have hregs19 := FPRegs.of_sregs (fun r _ => hr19 r) hregs18
    obtain ⟨s20, r20, hpc20, hm20, hr20⟩ := step_j_ex (regions := regions) (s := s19)
      (idx := 1802) (target := lbl_ins_neg_col) (by omega) hpc19 dec_1802
      (pc_jal_bwd (idx := 1802) (off := 2097080) (target := 1784) (by decide) (by decide) (by omega) (by omega))
    have hregs20 := FPRegs.of_sregs (fun r _ => hr20 r) hregs19
    have hmem_step : MemExcept s s20 (fun a => InRange a bl.lay.bBase bl.lay.btmpBase ∨ a = bl.bkzBase + OFF_COL) := by
      have h1 : MemExcept s s15 (fun a => InRange a bl.lay.bBase bl.lay.btmpBase ∨ a = bl.bkzBase + OFF_COL) :=
        MemExcept.of_memOnlyIn hmem_s15 fun a ha1 ha2 => Or.inl ⟨by omega, by omega⟩
      have h2 : MemExcept s15 s18 (fun a => InRange a bl.lay.bBase bl.lay.btmpBase ∨ a = bl.bkzBase + OFF_COL) :=
        MemExcept.of_mem_eq (hm18.trans (hm17.trans hm16)) _
      have h3 : MemExcept s18 s19 (fun a => InRange a bl.lay.bBase bl.lay.btmpBase ∨ a = bl.bkzBase + OFF_COL) :=
        fun a ha hnot => hfr19 a ha (fun heq => hnot (Or.inr heq))
      exact (h1.trans h2).trans (h3.trans (MemExcept.of_mem_eq hm20 _))
    have hB_next : ∀ r c (hr : r < k) (hc : c < k), getS s20 (bl.lay.bAddr r c) FP_L_B =
        if r = pos + u ∧ c < col + 1 then -B ⟨r, hr⟩ ⟨c, hc⟩ else B ⟨r, hr⟩ ⟨c, hc⟩ := by
      intro r c hr hc
      have hok_rc := bl.lay.bAddr_ok hr hc
      have hbr_rc := bAddr_in_bRange bl.lay hr hc
      have heq_15 : getS s20 (bl.lay.bAddr r c) FP_L_B = getS s15 (bl.lay.bAddr r c) FP_L_B :=
        getS_congr fun w hw => by
          rw [rdW_of_mem_eq hm20, hfr19 _ (by have := hok_rc.lt_pow64; omega) (by unfold OFF_COL; omega),
              rdW_of_mem_eq (hm18.trans (hm17.trans hm16))]
      rw [heq_15]
      by_cases hrc : r = pos + u ∧ c = col
      · rcases hrc with ⟨rfl, hc_eq⟩
        subst c
        have hprev : getS s14 (bl.lay.bAddr (pos + u) col) FP_L_B = B ⟨pos + u, hrow⟩ ⟨col, hc⟩ := by
          rw [getS_of_mem_eq hm14_s, hB (pos + u) col hrow hc]; simp
        have hres := getS_neg_of_bi_neg (by decide : 0 < FP_L_B) hneg15 (by rw [hprev]; exact hfit ⟨col, hc⟩)
        rw [hres, hprev]; simp [Nat.lt_succ_self]
      · have hdisj := bAddr_disjoint bl.lay (r1 := pos + u) (c1 := col) (r2 := r) (c2 := c) hcol_lt hc (by
          by_contra h
          have h1 : pos + u = r := by by_contra hne; exact h (Or.inl hne)
          have h2 : col = c := by by_contra hne; exact h (Or.inr hne)
          exact hrc ⟨h1.symm, h2.symm⟩)
        rw [hmem_s15.getS_eq hok_rc.lt_pow64 hdisj.symm, hB r c hr hc]
        have hiff : (r = pos + u ∧ c < col) ↔ (r = pos + u ∧ c < col + 1) := by omega
        simp [hiff]
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hBf⟩ := ih (col + 1) s20 (by omega) hpc20 hregs20
      (by rw [hmem_step _ (by unfold OFF_POS BKZ_EXTRA_WORDS at *; omega) (by simp only [InRange, OFF_POS, OFF_COL]; omega), hpos])
      (by rw [hmem_step _ (by unfold OFF_U BKZ_EXTRA_WORDS at *; omega) (by simp only [InRange, OFF_U, OFF_COL]; omega), hu])
      (by rw [rdW_of_mem_eq hm20, hwr19, hx5_18])
      hB_next
    have hr_a := (((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)
    have hr_b := ((((((GuardedRunsLe.of_exact r8).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
      (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)
    have hr_c := ((((r15.thenDo r16).thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo
      (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)
    exact ⟨sf, (((hr_a.thenDo hr_b).thenDo hr_c).thenDo rf).mono (by unfold FP_L_B at *; omega) (by unfold FP_L_B at *; omega),
      hpcf, hregsf, hmem_step.trans hmemf, hBf⟩

-- =====================================================================
-- 4. `ins_abs_lp` (`1772..1807` → `1808`): Make `best_c` Nonnegative
-- =====================================================================

private theorem bv64_neg_ofInt {x : Int} (hlo : -(2 ^ 63 : Int) < x) (hhi : x < 0) :
    (0#64 : BitVec 64) - BitVec.ofInt 64 x = BitVec.ofNat 64 x.natAbs := by
  have h1 : -x = (x.natAbs : Int) := by omega
  rw [BitVec.zero_sub, ← BitVec.ofInt_neg, h1, BitVec.ofInt_natCast]

private theorem ins_abs_lp_loop {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {pos m : Nat}
    (hstop : pos + m ≤ k) (hm26 : m ≤ BKZ_BETA)
    (c0 : Fin m → Int) (hc_fit : ∀ u : Fin m, -(2 ^ 62 : Int) ≤ c0 u ∧ c0 u < 2 ^ 62)
    (B0 : Fin k → Fin k → Int)
    (hB0_fit : ∀ r c (hr : r < k) (hc : c < k), |B0 ⟨r, hr⟩ ⟨c, hc⟩| < (2 : Int) ^ (64 * FP_L_B - 1)) :
    ∀ (rem u : Nat) (Bcur : Fin k → Fin k → Int) (s : State) (hrem : u + rem = m),
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ins_abs_lp) →
      FPRegs bl.lay s →
      rdW s (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos →
      rdW s (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m →
      rdW s (bl.bkzBase + OFF_U) = BitVec.ofNat 64 u →
      (∀ t : Fin m, rdW s (bl.bestCAddr t.val) =
        if t.val < u then BitVec.ofNat 64 (c0 t).natAbs else BitVec.ofInt 64 (c0 t)) →
      (∀ r c (hr : r < k) (hc : c < k), getS s (bl.lay.bAddr r c) FP_L_B = Bcur ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ r c : Fin k, Bcur r c =
        if h : pos ≤ r.val ∧ r.val < pos + u then
          if c0 ⟨r.val - pos, by omega⟩ < 0 then -B0 r c else B0 r c
        else B0 r c) →
      ∃ (sf : State) (Babs : Fin k → Fin k → Int),
        GuardedRunsLe regions s sf (rem * (cyInsNegCol k + 35) + 13) (rem * (cyInsNegCol k + 35) + 13) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ins_gcd_init) ∧
        FPRegs bl.lay sf ∧
        MemExcept s sf (InsLoopMod bl) ∧
        rdW sf (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos ∧
        rdW sf (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m ∧
        (∀ t : Fin m, rdW sf (bl.bestCAddr t.val) = BitVec.ofNat 64 (c0 t).natAbs) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (bl.lay.bAddr r c) FP_L_B = Babs ⟨r, hr⟩ ⟨c, hc⟩) ∧
        SameRowLat Babs Bcur ∧
        (Matrix.of Babs).det ^ 2 = (Matrix.of Bcur).det ^ 2 ∧
        (∀ t, bD (gramMat Babs) t = bD (gramMat Bcur) t) ∧
        (∀ r (hr : r < k), rowSqQ Babs r hr = rowSqQ Bcur r hr) ∧
        (∀ r c : Fin k, Babs r c =
          if h : pos ≤ r.val ∧ r.val < pos + m then
            if c0 ⟨r.val - pos, by omega⟩ < 0 then -B0 r c else B0 r c
          else B0 r c) := by
  have hk1 := bl.lay.hk1
  have hkN := bl.lay.hkN
  have hbkz_lt : bl.bkzBase + 8 * BKZ_EXTRA_WORDS < 2 ^ 64 := bl.hbkz_lt
  have hpos_w := bl.hdr_word_ok (w := 3) (by decide)
  have hm_w := bl.hdr_word_ok (w := 4) (by decide)
  have hu_w := bl.hdr_word_ok (w := 6) (by decide)
  have hcol_w := bl.hdr_word_ok (w := 8) (by decide)
  have hbtmp_le : bl.lay.btmpBase ≤ bl.bkzBase := by
    unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase; omega
  intro rem
  induction rem with
  | zero =>
    intro u Bcur s hrem hpc hregs hpos hm hu hc hB hBcur_eq
    have hu_eq : u = m := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1772)
      (by omega) hpc dec_1772
      (pc_jal_bwd (idx := 1772) (off := 2095844) (target := 1445) (by decide) (by decide) (by omega) (by omega))
      hregs
    have hregs1 := fpRegs_of_get_bkz_base hr1 hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1773) (addr := bl.bkzBase + OFF_U) (by omega) hpc1 dec_1773
      (by rw [hx28_1, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hu_w.toRead.1 hu_w.toRead.2.1 hu_w.toRead.2.2 (by decide)
    have hregs2 := fpRegs_of_ne hr2 not_isSReg_x5 hregs1
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 1774) (addr := bl.bkzBase + OFF_M) (by omega) hpc2 dec_1774
      (by rw [(hr2 .x28 (by decide)).trans hx28_1, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hm_w.toRead.1 hm_w.toRead.2.1 hm_w.toRead.2.2 (by decide)
    have hregs3 := fpRegs_of_ne hr3 not_isSReg_x6 hregs2
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_br_ex (regions := regions) (s := s3)
      (idx := 1775) (target := lbl_ins_gcd_init) (by omega) hpc3 dec_1775
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [(hr3 .x5 (by decide)).trans hx5_2, hx6_3, rdW_of_mem_eq hm1, rdW_of_mem_eq (hm2.trans hm1),
            hu, hm, hu_eq, bv64_bge_true_of_ge le_rfl (by unfold BKZ_BETA at hm26; omega), hpc3]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg s3.setPC (pc_branch_fwd (idx := 1775) (off := 132) (target := 1808) (by decide) (by omega)))
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    refine ⟨s4, Bcur, (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega),
      hpc4, FPRegs.of_sregs (fun r _ => hr4 r) hregs3, MemExcept.of_mem_eq hm4_s _,
      by rw [rdW_of_mem_eq hm4_s, hpos], by rw [rdW_of_mem_eq hm4_s, hm],
      fun t => by rw [rdW_of_mem_eq hm4_s, hc t, if_pos (by omega)],
      fun r c hr hc' => by rw [getS_of_mem_eq hm4_s, hB r c hr hc'],
      sameRowLat_refl Bcur, rfl, fun _ => rfl, fun _ _ => rfl, by simpa [hu_eq] using hBcur_eq⟩
  | succ rem ih =>
    intro u Bcur s hrem hpc hregs hpos hm hu hc hB hBcur_eq
    have hu_lt : u < m := by omega
    have hu_beta : u < BKZ_BETA := by omega
    have hrow_lt : pos + u < k := by omega
    have hbc_w := bl.bestC_word_ok hu_beta
    -- 1772: call_get_bkz_base
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1772)
      (by omega) hpc dec_1772
      (pc_jal_bwd (idx := 1772) (off := 2095844) (target := 1445) (by decide) (by decide) (by omega) (by omega))
      hregs
    have hregs1 := fpRegs_of_get_bkz_base hr1 hregs
    -- 1773: LD x5, 48(x28) -> u
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1773) (addr := bl.bkzBase + OFF_U) (by omega) hpc1 dec_1773
      (by rw [hx28_1, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hu_w.toRead.1 hu_w.toRead.2.1 hu_w.toRead.2.2 (by decide)
    have hregs2 := fpRegs_of_ne hr2 not_isSReg_x5 hregs1
    -- 1774: LD x6, 32(x28) -> m
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 1774) (addr := bl.bkzBase + OFF_M) (by omega) hpc2 dec_1774
      (by rw [(hr2 .x28 (by decide)).trans hx28_1, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hm_w.toRead.1 hm_w.toRead.2.1 hm_w.toRead.2.2 (by decide)
    have hregs3 := fpRegs_of_ne hr3 not_isSReg_x6 hregs2
    have hx5_3 : s3.getReg .x5 = BitVec.ofNat 64 u := by rw [hr3 .x5 (by decide), hx5_2, rdW_of_mem_eq hm1, hu]
    have hx6_3v : s3.getReg .x6 = BitVec.ofNat 64 m := by rw [hx6_3, rdW_of_mem_eq (hm2.trans hm1), hm]
    -- 1775: BGE x5, x6, 132 (not taken)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_br_ex (regions := regions) (s := s3)
      (idx := 1775) (target := 1776) (by omega) hpc3 dec_1775
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_3, hx6_3v, bv64_bge_false_of_lt hu_lt (by unfold BKZ_BETA at hm26; omega), hpc3, pc_add4]; rfl)
    have hregs4 := FPRegs.of_sregs (fun r _ => hr4 r) hregs3
    -- 1776: SLLI x7, x5, 3 -> 8 * u
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_slli3_nat_ex (regions := regions) (s := s4)
      (idx := 1776) (rd := .x7) (by omega) hpc4 dec_1776 ((hr4 .x5).trans hx5_3) (by unfold BKZ_BETA at hm26; omega) (by decide)
    have hregs5 := fpRegs_of_ne hr5 not_isSReg_x7 hregs4
    -- 1777: ADDI x29, x28, 336 (OFF_BEST_C)
    have hx28_5 : s5.getReg .x28 = BitVec.ofNat 64 bl.bkzBase :=
      (hr5 .x28 (by decide)).trans ((hr4 .x28).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1)))
    obtain ⟨s6, r6, hpc6, hm6, hx29_6, hr6⟩ := step_addi_nat_ex (regions := regions) (s := s5)
      (idx := 1777) (rd := .x29) (off := OFF_BEST_C) (by omega) hpc5 dec_1777 hx28_5 (by decide) (by decide) (by decide)
    have hregs6 := fpRegs_of_ne hr6 not_isSReg_x29 hregs5
    -- 1778: ADD x29, x29, x7 -> bl.bestCAddr u
    obtain ⟨s7, r7, hpc7, hm7, hx29_7, hr7⟩ := step_add_nat_ex (regions := regions) (s := s6)
      (idx := 1778) (rd := .x29) (by omega) hpc6 dec_1778 hx29_6 ((hr6 .x7 (by decide)).trans hx7_5) (by decide)
    have hregs7 := fpRegs_of_ne hr7 not_isSReg_x29 hregs6
    -- 1779: LD x30, 0(x29) -> c0 u
    obtain ⟨s8, r8, hpc8, hm8, hx30_8, hr8⟩ := step_ld_ex (regions := regions) (s := s7)
      (idx := 1779) (addr := bl.bestCAddr u) (by omega) hpc7 dec_1779
      (by rw [hx29_7, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), add_zero]; rfl)
      hbc_w.toRead.1 hbc_w.toRead.2.1 hbc_w.toRead.2.2 (by decide)
    have hregs8 := fpRegs_of_ne hr8 not_isSReg_x30 hregs7
    have hm8_s : s8.mem = s.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))
    have hx30_val : s8.getReg .x30 = BitVec.ofInt 64 (c0 ⟨u, hu_lt⟩) := by
      rw [hx30_8, rdW_of_mem_eq (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))),
          hc ⟨u, hu_lt⟩]; simp
    have hcu := hc_fit ⟨u, hu_lt⟩
    -- Helper to finish `ins_abs_next` (`1803..1807`) from any state `sa` at `1803`
    have hr_pre := ((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)
    have hstep_to_1803 : ∃ (sa : State) (Bnext : Fin k → Fin k → Int),
        GuardedRunsLe regions s8 sa (cyInsNegCol k + 4) (cyInsNegCol k + 4) ∧
        sa.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ins_abs_next) ∧
        FPRegs bl.lay sa ∧
        MemExcept s8 sa (InsLoopMod bl) ∧
        rdW sa (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos ∧
        rdW sa (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m ∧
        rdW sa (bl.bkzBase + OFF_U) = BitVec.ofNat 64 u ∧
        (∀ t : Fin m, rdW sa (bl.bestCAddr t.val) =
          if t.val < u + 1 then BitVec.ofNat 64 (c0 t).natAbs else BitVec.ofInt 64 (c0 t)) ∧
        (∀ r c (hr : r < k) (hc' : c < k), getS sa (bl.lay.bAddr r c) FP_L_B = Bnext ⟨r, hr⟩ ⟨c, hc'⟩) ∧
        SameRowLat Bnext Bcur ∧
        (Matrix.of Bnext).det ^ 2 = (Matrix.of Bcur).det ^ 2 ∧
        (∀ t, bD (gramMat Bnext) t = bD (gramMat Bcur) t) ∧
        (∀ r (hr : r < k), rowSqQ Bnext r hr = rowSqQ Bcur r hr) ∧
        (∀ r c : Fin k, Bnext r c =
          if h : pos ≤ r.val ∧ r.val < pos + (u + 1) then
            if c0 ⟨r.val - pos, by omega⟩ < 0 then -B0 r c else B0 r c
          else B0 r c) := by
      by_cases hneg : c0 ⟨u, hu_lt⟩ < 0
      · -- Branch 1780 NOT taken; negate best_c[u] and row pos + u
        obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_br_ex (regions := regions) (s := s8)
          (idx := 1780) (target := 1781) (by omega) hpc8 dec_1780
          rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by
            dsimp only [execInstrBr]
            rw [hx30_val, getReg_x0, show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl,
                bv64_slt_ofInt (by omega) (by omega) (by omega) (by omega),
                decide_eq_true hneg, hpc8, pc_add4]
            rfl)
        have hregs9 := FPRegs.of_sregs (fun r _ => hr9 r) hregs8
        -- 1781: SUB x30, x0, x30
        obtain ⟨s10, r10, hpc10, hm10, hx30_10, hr10⟩ := step_sub_bv_ex (regions := regions) (s := s9)
          (idx := 1781) (rd := .x30) (v1 := 0#64) (v2 := BitVec.ofInt 64 (c0 ⟨u, hu_lt⟩))
          (by omega) hpc9 dec_1781 (by decide) (getReg_x0 (s := s9)) ((hr9 .x30).trans hx30_val)
        have hregs10 := fpRegs_of_ne hr10 not_isSReg_x30 hregs9
        have hx30_nat : s10.getReg .x30 = BitVec.ofNat 64 (c0 ⟨u, hu_lt⟩).natAbs :=
          hx30_10.trans (bv64_neg_ofInt (by omega) hneg)
        -- 1782: SD x29, x30, 0
        have hx29_10 : s10.getReg .x29 = BitVec.ofNat 64 (bl.bestCAddr u) :=
          (hr10 .x29 (by decide)).trans ((hr9 .x29).trans ((hr8 .x29 (by decide)).trans hx29_7))
        obtain ⟨s11, r11, hpc11, hwr11, hfr11, hr11⟩ := step_sd_ex (regions := regions) (s := s10)
          (idx := 1782) (addr := bl.bestCAddr u) (by omega) hpc10 dec_1782
          (by rw [hx29_10, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), add_zero])
          hbc_w.1 hbc_w.2.1 hbc_w.2.2
        have hregs11 := FPRegs.of_sregs (fun r _ => hr11 r) hregs10
        -- 1783: SD x28, x0, 64 (OFF_COL := 0)
        have hx28_11 : s11.getReg .x28 = BitVec.ofNat 64 bl.bkzBase :=
          (hr11 .x28).trans ((hr10 .x28 (by decide)).trans ((hr9 .x28).trans
            ((hr8 .x28 (by decide)).trans ((hr7 .x28 (by decide)).trans ((hr6 .x28 (by decide)).trans hx28_5)))))
        obtain ⟨s12, r12, hpc12, hwr12, hfr12, hr12⟩ := step_sd_ex (regions := regions) (s := s11)
          (idx := 1783) (addr := bl.bkzBase + OFF_COL) (by omega) hpc11 dec_1783
          (by rw [hx28_11, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
          hcol_w.1 hcol_w.2.1 hcol_w.2.2
        have hregs12 := FPRegs.of_sregs (fun r _ => hr12 r) hregs11
        have hmem12_8 : MemExcept s8 s12 (fun a => a = bl.bestCAddr u ∨ a = bl.bkzBase + OFF_COL) :=
          ((MemExcept.of_mem_eq (hm10.trans hm9) _).trans (fun a ha hn => hfr11 a ha (fun heq => hn (Or.inl heq)))).trans
            (fun a ha hn => hfr12 a ha (fun heq => hn (Or.inr heq)))
        have hfit_row : ∀ c : Fin k, -(2 ^ (64 * FP_L_B - 1) : Int) < Bcur ⟨pos + u, hrow_lt⟩ c := by
          intro c
          have h1 := hBcur_eq ⟨pos + u, hrow_lt⟩ c
          rw [dif_neg (by dsimp; omega)] at h1
          rw [h1]; exact (abs_lt.mp (hB0_fit (pos + u) c.val hrow_lt c.isLt)).1
        obtain ⟨s13, r13, hpc13, hregs13, hmem13, hB13⟩ := ins_neg_col_loop bl hrow_lt Bcur hfit_row k 0 s12
          (by omega) hpc12 hregs12
          (by rw [hmem12_8 _ (by unfold OFF_POS BKZ_EXTRA_WORDS at *; omega) (by unfold BkzLayout.bestCAddr OFF_POS OFF_BEST_C OFF_COL; omega), rdW_of_mem_eq hm8_s, hpos])
          (by rw [hmem12_8 _ (by unfold OFF_U BKZ_EXTRA_WORDS at *; omega) (by unfold BkzLayout.bestCAddr OFF_U OFF_BEST_C OFF_COL; omega), rdW_of_mem_eq hm8_s, hu])
          (by rw [hwr12, getReg_x0])
          (fun r c hr hc' => by
            have hok := bl.lay.bAddr_ok hr hc'
            have hbr := bAddr_in_bRange bl.lay hr hc'
            rw [hmem12_8.getS_eq hok.lt_pow64 (fun w hw h => by
                  rcases h with h | h
                  · unfold BkzLayout.bestCAddr OFF_BEST_C at h; omega
                  · unfold OFF_COL at h; omega),
                getS_of_mem_eq hm8_s, hB r c hr hc']
            simp)
        have hmem12_ins : MemExcept s8 s12 (InsLoopMod bl) :=
          hmem12_8.mono fun a ha => by
            rcases ha with rfl | rfl
            · right; right; right; simp only [InRange, BkzLayout.bestCAddr]; omega
            · right; right; left; simp only [InRange, OFF_POS, OFF_QDIV, OFF_COL]; omega
        have hmem13_ins : MemExcept s12 s13 (InsLoopMod bl) :=
          hmem13.mono fun a ha => by
            rcases ha with h | rfl
            · exact Or.inr (Or.inl h)
            · right; right; left; simp only [InRange, OFF_POS, OFF_QDIV, OFF_COL]; omega
        have hrowSq_neg : ∀ r (hr : r < k), rowSqQ (rowNeg Bcur ⟨pos + u, hrow_lt⟩) r hr = rowSqQ Bcur r hr := by
          intro r hr; rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          unfold rowNeg; split_ifs <;> simp
        refine ⟨s13, rowNeg Bcur ⟨pos + u, hrow_lt⟩,
          (((((GuardedRunsLe.of_exact r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo
            (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo r13).mono (by unfold cyInsNegCol; omega) (by unfold cyInsNegCol; omega),
          hpc13, hregs13, hmem12_ins.trans hmem13_ins,
          by rw [hmem13 _ (by unfold OFF_POS BKZ_EXTRA_WORDS at *; omega) (by simp only [InRange, OFF_POS, OFF_COL]; omega),
                 hmem12_8 _ (by unfold OFF_POS BKZ_EXTRA_WORDS at *; omega) (by unfold BkzLayout.bestCAddr OFF_POS OFF_BEST_C OFF_COL; omega),
                 rdW_of_mem_eq hm8_s, hpos],
          by rw [hmem13 _ (by unfold OFF_M BKZ_EXTRA_WORDS at *; omega) (by simp only [InRange, OFF_M, OFF_COL]; omega),
                 hmem12_8 _ (by unfold OFF_M BKZ_EXTRA_WORDS at *; omega) (by unfold BkzLayout.bestCAddr OFF_M OFF_BEST_C OFF_COL; omega),
                 rdW_of_mem_eq hm8_s, hm],
          by rw [hmem13 _ (by unfold OFF_U BKZ_EXTRA_WORDS at *; omega) (by simp only [InRange, OFF_U, OFF_COL]; omega),
                 hmem12_8 _ (by unfold OFF_U BKZ_EXTRA_WORDS at *; omega) (by unfold BkzLayout.bestCAddr OFF_U OFF_BEST_C OFF_COL; omega),
                 rdW_of_mem_eq hm8_s, hu],
          fun t => by
            rw [hmem13 _ (by unfold BkzLayout.bestCAddr OFF_BEST_C BKZ_BETA BKZ_EXTRA_WORDS at *; omega)
                (by simp only [InRange, BkzLayout.bestCAddr, OFF_BEST_C, OFF_COL]; omega)]
            by_cases htu : t.val = u
            · have hteq : t = ⟨u, hu_lt⟩ := Fin.ext htu
              subst hteq
              rw [hfr12 _ (by unfold BkzLayout.bestCAddr OFF_BEST_C BKZ_BETA BKZ_EXTRA_WORDS at *; omega)
                  (by unfold BkzLayout.bestCAddr OFF_BEST_C OFF_COL; omega), hwr11, hx30_nat, if_pos (by omega)]
            · rw [hmem12_8 _ (by unfold BkzLayout.bestCAddr OFF_BEST_C BKZ_BETA BKZ_EXTRA_WORDS at *; omega)
                  (by unfold BkzLayout.bestCAddr OFF_BEST_C OFF_COL; omega), rdW_of_mem_eq hm8_s, hc t]
              have hiff : t.val < u + 1 ↔ t.val < u := by omega
              simp [hiff],
          hB13, sameRowLat_rowNeg Bcur _, det_sq_rowNeg Bcur _, bD_rowNeg Bcur _, hrowSq_neg,
          fun r c => by
            unfold rowNeg
            by_cases hr : r = ⟨pos + u, hrow_lt⟩
            · subst hr
              rw [if_pos rfl, hBcur_eq ⟨pos + u, hrow_lt⟩ c, dif_neg (by dsimp; omega), dif_pos (by dsimp; omega)]
              have hidx : (⟨pos + u - pos, by omega⟩ : Fin m) = ⟨u, hu_lt⟩ := Fin.ext (by dsimp; omega)
              rw [hidx, if_pos hneg]
            · rw [if_neg hr, hBcur_eq r c]
              have hrne : r.val ≠ pos + u := fun h => hr (Fin.ext h)
              by_cases hc1 : pos ≤ r.val ∧ r.val < pos + u
              · rw [dif_pos hc1, dif_pos ⟨hc1.1, by omega⟩]
              · rw [dif_neg hc1, dif_neg (by omega)]⟩
      · -- Branch 1780 TAKEN (c0 u ≥ 0)
        have hnn : 0 ≤ c0 ⟨u, hu_lt⟩ := by omega
        obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_br_ex (regions := regions) (s := s8)
          (idx := 1780) (target := lbl_ins_abs_next) (by omega) hpc8 dec_1780
          rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by
            dsimp only [execInstrBr]
            rw [hx30_val, getReg_x0, show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl,
                bv64_slt_ofInt (by omega) (by omega) (by omega) (by omega),
                decide_eq_false hneg, hpc8]
            simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
            exact congrArg s8.setPC (pc_branch_fwd (idx := 1780) (off := 92) (target := 1803) (by decide) (by omega)))
        have hm9_s : s9.mem = s.mem := hm9.trans hm8_s
        refine ⟨s9, Bcur, (GuardedRunsLe.of_exact r9).mono (by unfold cyInsNegCol; omega) (by unfold cyInsNegCol; omega),
          hpc9, FPRegs.of_sregs (fun r _ => hr9 r) hregs8, MemExcept.of_mem_eq hm9 _,
          by rw [rdW_of_mem_eq hm9_s, hpos], by rw [rdW_of_mem_eq hm9_s, hm], by rw [rdW_of_mem_eq hm9_s, hu],
          fun t => by
            rw [rdW_of_mem_eq hm9_s, hc t]
            by_cases htu : t.val = u
            · have hteq : t = ⟨u, hu_lt⟩ := Fin.ext htu; subst hteq
              rw [if_neg (by omega), if_pos (by omega), ← BitVec.ofInt_natCast, Int.natAbs_of_nonneg hnn]
            · have hiff : t.val < u + 1 ↔ t.val < u := by omega
              simp [hiff],
          fun r c hr hc' => by rw [getS_of_mem_eq hm9_s, hB r c hr hc'],
          sameRowLat_refl Bcur, rfl, fun _ => rfl, fun _ _ => rfl,
          fun r c => by
            rw [hBcur_eq r c]
            by_cases hr : r.val = pos + u
            · rw [dif_neg (by omega), dif_pos (by omega)]
              have hidx : (⟨r.val - pos, by omega⟩ : Fin m) = ⟨u, hu_lt⟩ := Fin.ext (by dsimp; omega)
              rw [hidx, if_neg hneg]
            · by_cases hc1 : pos ≤ r.val ∧ r.val < pos + u
              · rw [dif_pos hc1, dif_pos ⟨hc1.1, by omega⟩]
              · rw [dif_neg hc1, dif_neg (by omega)]⟩
    obtain ⟨sa, Bnext, rsa, hpca, hregsa, hmema, hposa, hma, hua, hca, hBa, hlata, hdeta, hbDa, hsqa, hBeqa⟩ := hstep_to_1803
    -- 1803..1807: ins_abs_next (u := u + 1; J ins_abs_lp)
    obtain ⟨sb1, rb1, hpcb1, hmb1, hx28_b1, hrb1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1803)
      (by omega) hpca dec_1803
      (pc_jal_bwd (idx := 1803) (off := 2095720) (target := 1445) (by decide) (by decide) (by omega) (by omega))
      hregsa
    have hregsb1 := fpRegs_of_get_bkz_base hrb1 hregsa
    obtain ⟨sb2, rb2, hpcb2, hmb2, hx5_b2, hrb2⟩ := step_ld_ex (regions := regions) (s := sb1)
      (idx := 1804) (addr := bl.bkzBase + OFF_U) (by omega) hpcb1 dec_1804
      (by rw [hx28_b1, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hu_w.toRead.1 hu_w.toRead.2.1 hu_w.toRead.2.2 (by decide)
    have hregsb2 := fpRegs_of_ne hrb2 not_isSReg_x5 hregsb1
    obtain ⟨sb3, rb3, hpcb3, hmb3, hx5_b3, hrb3⟩ := step_addi_nat_ex (regions := regions) (s := sb2)
      (idx := 1805) (rd := .x5) (a := u) (off := 1) (by omega) hpcb2 dec_1805
      (by rw [hx5_b2, rdW_of_mem_eq hmb1, hua]) (by decide) (by decide) (by decide)
    have hregsb3 := fpRegs_of_ne hrb3 not_isSReg_x5 hregsb2
    obtain ⟨sb4, rb4, hpcb4, hwr_b4, hfr_b4, hrb4⟩ := step_sd_ex (regions := regions) (s := sb3)
      (idx := 1806) (addr := bl.bkzBase + OFF_U) (by omega) hpcb3 dec_1806
      (by rw [(hrb3 .x28 (by decide)).trans ((hrb2 .x28 (by decide)).trans hx28_b1),
              show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hu_w.1 hu_w.2.1 hu_w.2.2
    have hregsb4 := FPRegs.of_sregs (fun r _ => hrb4 r) hregsb3
    obtain ⟨sb5, rb5, hpcb5, hmb5, hrb5⟩ := step_j_ex (regions := regions) (s := sb4)
      (idx := 1807) (target := lbl_ins_abs_lp) (by omega) hpcb4 dec_1807
      (pc_jal_bwd (idx := 1807) (off := 2097012) (target := 1772) (by decide) (by decide) (by omega) (by omega))
    have hregsb5 := FPRegs.of_sregs (fun r _ => hrb5 r) hregsb4
    have hmem_b5_a : MemExcept sa sb5 (fun a => a = bl.bkzBase + OFF_U) :=
      ((MemExcept.of_mem_eq (hmb3.trans (hmb2.trans hmb1)) _).trans (fun a ha hn => hfr_b4 a ha hn)).trans
        (MemExcept.of_mem_eq hmb5 _)
    have hmem_b5_s : MemExcept s sb5 (InsLoopMod bl) :=
      ((MemExcept.of_mem_eq hm8_s _).trans hmema).trans
        (hmem_b5_a.mono fun a ha => by subst ha; right; right; left; simp only [InRange, OFF_POS, OFF_QDIV, OFF_U]; omega)
    obtain ⟨sf, Babs, rf, hpcf, hregsf, hmemf, hposf, hmf, hcf, hBf, hlatf, hdetf, hbDf, hsqf, hBeqf⟩ :=
      ih (u + 1) Bnext sb5 (by omega) hpcb5 hregsb5
        (by rw [hmem_b5_a _ (by unfold OFF_POS BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_POS OFF_U; omega), hposa])
        (by rw [hmem_b5_a _ (by unfold OFF_M BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_M OFF_U; omega), hma])
        (by rw [rdW_of_mem_eq hmb5, hwr_b4, hx5_b3])
        (fun t => by rw [hmem_b5_a _ (by unfold BkzLayout.bestCAddr OFF_BEST_C BKZ_BETA BKZ_EXTRA_WORDS at *; omega)
                        (by unfold BkzLayout.bestCAddr OFF_BEST_C OFF_U; omega), hca t])
        (fun r c hr hc' => by
          have hok := bl.lay.bAddr_ok hr hc'
          have hbr := bAddr_in_bRange bl.lay hr hc'
          rw [hmem_b5_a.getS_eq hok.lt_pow64 (fun w hw heq => by unfold OFF_U at heq; omega), hBa r c hr hc'])
        hBeqa
    have hr_b := (((rb1.thenDo (GuardedRunsLe.of_exact rb2)).thenDo (GuardedRunsLe.of_exact rb3)).thenDo
      (GuardedRunsLe.of_exact rb4)).thenDo (GuardedRunsLe.of_exact rb5)
    exact ⟨sf, Babs, (((hr_pre.thenDo rsa).thenDo hr_b).thenDo rf).mono (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega),
      hpcf, hregsf, hmem_b5_s.trans hmemf, hposf, hmf, hcf, hBf,
      sameRowLat_trans hlatf hlata, hdetf.trans hdeta,
      fun t => (hbDf t).trans (hbDa t), fun r hr => (hsqf r hr).trans (hsqa r hr), hBeqf⟩

-- =====================================================================
-- 5. `ins_add_col` (`1832..1866` → `1816`): Row Update `row(pos+j-1) += q * row(pos+j)`
-- =====================================================================

private theorem ins_add_col_loop {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {pos j q_div : Nat}
    (hj1 : 1 ≤ j) (hrow : pos + j < k) (hq_lt : q_div < 2 ^ 63)
    (B : Fin k → Fin k → Int)
    (hfit_mul : ∀ c : Fin k,
      -(2 ^ (64 * FP_L_B - 1) : Int) ≤ B ⟨pos + j, hrow⟩ c * (q_div : Int) ∧
      B ⟨pos + j, hrow⟩ c * (q_div : Int) < 2 ^ (64 * FP_L_B - 1))
    (hfit_add : ∀ c : Fin k,
      -(2 ^ (64 * FP_L_B - 1) : Int) ≤ B ⟨pos + j - 1, by omega⟩ c + B ⟨pos + j, hrow⟩ c * (q_div : Int) ∧
      B ⟨pos + j - 1, by omega⟩ c + B ⟨pos + j, hrow⟩ c * (q_div : Int) < 2 ^ (64 * FP_L_B - 1)) :
    ∀ (rem col : Nat) (s : State),
      col + rem = k →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ins_add_col) →
      FPRegs bl.lay s →
      rdW s (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos →
      rdW s (bl.bkzBase + OFF_J) = BitVec.ofNat 64 j →
      rdW s (bl.bkzBase + OFF_QDIV) = BitVec.ofNat 64 q_div →
      rdW s (bl.bkzBase + OFF_COL) = BitVec.ofNat 64 col →
      (∀ r c (hr : r < k) (hc : c < k), getS s (bl.lay.bAddr r c) FP_L_B =
        if r = pos + j - 1 ∧ c < col then
          B ⟨r, hr⟩ ⟨c, hc⟩ + B ⟨pos + j, hrow⟩ ⟨c, hc⟩ * (q_div : Int)
        else B ⟨r, hr⟩ ⟨c, hc⟩) →
      ∃ sf : State, GuardedRunsLe regions s sf (348 * rem + 12) (348 * rem + 12) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ins_gcd_while) ∧
        FPRegs bl.lay sf ∧
        MemExcept s sf (fun a => InRange a (bl.lay.slot 0) (bl.lay.slot 0 + 8 * FP_L_B) ∨
          InRange a bl.lay.bBase bl.lay.btmpBase ∨ a = bl.bkzBase + OFF_COL) ∧
        (∀ r c (hr : r < k) (hc : c < k),
          getS sf (bl.lay.bAddr r c) FP_L_B =
            rowUpdate B ⟨pos + j - 1, by omega⟩ ⟨pos + j, hrow⟩ (-(q_div : Int)) ⟨r, hr⟩ ⟨c, hc⟩) := by
  have hk1 := bl.lay.hk1
  have hkN := bl.lay.hkN
  have hbkz_lt : bl.bkzBase + 8 * BKZ_EXTRA_WORDS < 2 ^ 64 := bl.hbkz_lt
  have hpos_w := bl.hdr_word_ok (w := 3) (by decide)
  have hj_w := bl.hdr_word_ok (w := 7) (by decide)
  have hcol_w := bl.hdr_word_ok (w := 8) (by decide)
  have hq_w := bl.hdr_word_ok (w := 10) (by decide)
  have hslot0_ok : BufOk regions (bl.lay.slot 0) FP_L_B true :=
    (bl.lay.slot_ok (idx := 0) (w := 1) (by decide)).sub (off := 0) (n := FP_L_B) (by decide)
  have hslot0_lt_b : bl.lay.slot 0 + 8 * FP_L_B ≤ bl.lay.bBase := by
    unfold FPLayout.slot FPLayout.bBase FP_L_B FP_L_W; omega
  have hbtmp_le : bl.lay.btmpBase ≤ bl.bkzBase := by
    unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase; omega
  intro rem
  induction rem with
  | zero =>
    intro col s hrem hpc hregs hpos hj hq hcol hB
    have hcol_eq : col = k := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1832)
      (by omega) hpc dec_1832
      (pc_jal_bwd (idx := 1832) (off := 2095604) (target := 1445) (by decide) (by decide) (by omega) (by omega))
      hregs
    have hregs1 := fpRegs_of_get_bkz_base hr1 hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1833) (addr := bl.bkzBase + OFF_COL) (by omega) hpc1 dec_1833
      (by rw [hx28_1, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hcol_w.toRead.1 hcol_w.toRead.2.1 hcol_w.toRead.2.2 (by decide)
    have hregs2 := fpRegs_of_ne hr2 not_isSReg_x5 hregs1
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2)
      (idx := 1834) (target := lbl_ins_gcd_while) (by omega) hpc2 dec_1834
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx5_2, rdW_of_mem_eq hm1, hcol, hcol_eq, hregs2.hx8,
            bv64_bge_true_of_ge le_rfl (by unfold FP_N at hkN; omega), hpc2]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg s2.setPC (pc_branch_bwd (idx := 1834) (off := 8120) (target := 1816) (by decide) (by decide) (by omega) (by omega)))
    have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    refine ⟨s3, ((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).mono (by omega) (by omega),
      hpc3, FPRegs.of_sregs (fun r _ => hr3 r) hregs2, MemExcept.of_mem_eq hm3_s _, fun r c hr hc => ?_⟩
    rw [getS_of_mem_eq hm3_s, hB r c hr hc]
    unfold rowUpdate
    by_cases heq : r = pos + j - 1
    · have hfeq : (⟨r, hr⟩ : Fin k) = ⟨pos + j - 1, by omega⟩ := Fin.ext heq
      simp only [heq, hcol_eq, hc, and_self, ↓reduceIte, hfeq]; ring
    · have hfeq : (⟨r, hr⟩ : Fin k) ≠ ⟨pos + j - 1, by omega⟩ := fun h => heq (congrArg Fin.val h)
      simp [heq, hfeq]
  | succ rem ih =>
    intro col s hrem hpc hregs hpos hj hq hcol hB
    have hcol_lt : col < k := by omega
    -- 1832..1846: bi_mul_small(slot 0, bAddr (pos+j) col, q_div, 5)
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1832)
      (by omega) hpc dec_1832
      (pc_jal_bwd (idx := 1832) (off := 2095604) (target := 1445) (by decide) (by decide) (by omega) (by omega))
      hregs
    have hregs1 := fpRegs_of_get_bkz_base hr1 hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1833) (addr := bl.bkzBase + OFF_COL) (by omega) hpc1 dec_1833
      (by rw [hx28_1, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hcol_w.toRead.1 hcol_w.toRead.2.1 hcol_w.toRead.2.2 (by decide)
    have hregs2 := fpRegs_of_ne hr2 not_isSReg_x5 hregs1
    have hx5_2v : s2.getReg .x5 = BitVec.ofNat 64 col := by rw [hx5_2, rdW_of_mem_eq hm1, hcol]
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2)
      (idx := 1834) (target := 1835) (by omega) hpc2 dec_1834
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_2v, hregs2.hx8, bv64_bge_false_of_lt hcol_lt (by unfold FP_N at hkN; omega), hpc2, pc_add4]; rfl)
    have hregs3 := FPRegs.of_sregs (fun r _ => hr3 r) hregs2
    have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hx28_3 : s3.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := (hr3 .x28).trans ((hr2 .x28 (by decide)).trans hx28_1)
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3)
      (idx := 1835) (addr := bl.bkzBase + OFF_POS) (by omega) hpc3 dec_1835
      (by rw [hx28_3, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hpos_w.toRead.1 hpos_w.toRead.2.1 hpos_w.toRead.2.2 (by decide)
    have hregs4 := fpRegs_of_ne hr4 not_isSReg_x6 hregs3
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4)
      (idx := 1836) (addr := bl.bkzBase + OFF_J) (by omega) hpc4 dec_1836
      (by rw [(hr4 .x28 (by decide)).trans hx28_3, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hj_w.toRead.1 hj_w.toRead.2.1 hj_w.toRead.2.2 (by decide)
    have hregs5 := fpRegs_of_ne hr5 not_isSReg_x7 hregs4
    obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ := step_add_nat_ex (regions := regions) (s := s5)
      (idx := 1837) (rd := .x6) (a := pos) (b := j) (by omega) hpc5 dec_1837
      (by rw [hr5 .x6 (by decide), hx6_4, rdW_of_mem_eq hm3_s, hpos])
      (by rw [hx7_5, rdW_of_mem_eq (hm4.trans hm3_s), hj]) (by decide)
    have hregs6 := fpRegs_of_ne hr6 not_isSReg_x6 hregs5
    obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ := step_mul_nat_ex (regions := regions) (s := s6)
      (idx := 1838) (rd := .x6) (by omega) hpc6 dec_1838 hx6_6 hregs6.hx27 (by decide)
    have hregs7 := fpRegs_of_ne hr7 not_isSReg_x6 hregs6
    obtain ⟨s8, r8, hpc8, hm8, hx6_8, hr8⟩ := step_add_nat_ex (regions := regions) (s := s7)
      (idx := 1839) (rd := .x6) (by omega) hpc7 dec_1839 hregs7.hx19 hx6_7 (by decide)
    have hregs8 := fpRegs_of_ne hr8 not_isSReg_x6 hregs7
    obtain ⟨s9, r9, hpc9, hm9, hx7_9, hr9⟩ := step_li_nat_ex (regions := regions) (s := s8)
      (idx := 1840) (rd := .x7) (rd_nat := 8 * FP_L_B) (by omega) hpc8 dec_1840 (by decide) (by decide) (by decide)
    have hregs9 := fpRegs_of_ne hr9 not_isSReg_x7 hregs8
    have hx5_9 : s9.getReg .x5 = BitVec.ofNat 64 col :=
      (hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans
        ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5).trans hx5_2v))))))
    obtain ⟨s10, r10, hpc10, hm10, hx7_10, hr10⟩ := step_mul_nat_ex (regions := regions) (s := s9)
      (idx := 1841) (rd := .x7) (by omega) hpc9 dec_1841 hx5_9 hx7_9 (by decide)
    have hregs10 := fpRegs_of_ne hr10 not_isSReg_x7 hregs9
    obtain ⟨s11, r11, hpc11, hm11, hx11_11, hr11⟩ := step_add_nat_ex (regions := regions) (s := s10)
      (idx := 1842) (rd := .x11) (by omega) hpc10 dec_1842
      ((hr10 .x6 (by decide)).trans ((hr9 .x6 (by decide)).trans hx6_8)) hx7_10 (by decide)
    have hregs11 := fpRegs_of_ne hr11 not_isSReg_x11 hregs10
    obtain ⟨s12, r12, hpc12, hm12, hx10_12, hr12⟩ := step_addi_nat_ex (regions := regions) (s := s11)
      (idx := 1843) (rd := .x10) (off := 0) (by omega) hpc11 dec_1843 hregs11.hx22 (by decide) (by decide) (by decide)
    have hregs12 := fpRegs_of_ne hr12 not_isSReg_x10 hregs11
    have hx28_12 : s12.getReg .x28 = BitVec.ofNat 64 bl.bkzBase :=
      (hr12 .x28 (by decide)).trans ((hr11 .x28 (by decide)).trans ((hr10 .x28 (by decide)).trans
        ((hr9 .x28 (by decide)).trans ((hr8 .x28 (by decide)).trans ((hr7 .x28 (by decide)).trans
          ((hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans hx28_3))))))))
    obtain ⟨s13, r13, hpc13, hm13, hx12_13, hr13⟩ := step_ld_ex (regions := regions) (s := s12)
      (idx := 1844) (addr := bl.bkzBase + OFF_QDIV) (by omega) hpc12 dec_1844
      (by rw [hx28_12, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hq_w.toRead.1 hq_w.toRead.2.1 hq_w.toRead.2.2 (by decide)
    have hregs13 := fpRegs_of_ne hr13 not_isSReg_x12 hregs12
    obtain ⟨s14, r14, hpc14, hm14, hx13_14, hr14⟩ := step_li_nat_ex (regions := regions) (s := s13)
      (idx := 1845) (rd := .x13) (rd_nat := FP_L_B) (by omega) hpc13 dec_1845 (by decide) (by decide) (by decide)
    have hregs14 := fpRegs_of_ne hr14 not_isSReg_x13 hregs13
    obtain ⟨s15, r15, hpc15, hm15, hx1_15, hr15⟩ := step_jal_ex (regions := regions) (s := s14)
      (idx := 1846) (target := lbl_bi_mul_small) (rd := .x1) (by omega) hpc14 dec_1846
      (pc_jal_bwd (idx := 1846) (off := 2092796) (target := 757) (by decide) (by decide) (by omega) (by omega))
      (by decide)
    have hregs15 := fpRegs_of_ne hr15 not_isSReg_x1 hregs14
    have hm15_s : s15.mem = s.mem :=
      hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans hm3_s)))))))))))
    have hbr_j := bAddr_in_bRange bl.lay hrow hcol_lt
    have hbj_ok := bl.lay.bAddr_ok hrow hcol_lt
    obtain ⟨s16, r16, hpc16, hr16, hmem16, hmul16⟩ := run_bi_mul_small (regions := regions) (s := s15)
      (dst := bl.lay.slot 0) (pa := bl.lay.bAddr (pos + j) col) (L2 := FP_L_B) (ret := 1847)
      (m := BitVec.ofNat 64 q_div)
      hslot0_ok hbj_ok.toRead (Or.inr (Or.inl (by omega))) (by decide) (by omega) hpc15 hx1_15
      (by rw [hr15 .x10 (by decide), hr14 .x10 (by decide), hr13 .x10 (by decide), hx10_12]; simp [FPLayout.slot])
      (by rw [hr15 .x11 (by decide), hr14 .x11 (by decide), hr13 .x11 (by decide), hr12 .x11 (by decide), hx11_11]; rfl)
      (by rw [hr15 .x12 (by decide), hr14 .x12 (by decide), hx12_13,
              rdW_of_mem_eq (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans hm3_s))))))))), hq])
      ((hr15 .x13 (by decide)).trans hx13_14)
    have hregs16 := FPRegs.of_leaf hr16 hregs15
    have hmem16_s : MemOnlyIn s s16 (bl.lay.slot 0) (bl.lay.slot 0 + 8 * FP_L_B) :=
      (MemOnlyIn.of_mem_eq hm15_s _ _).trans hmem16
    have hslot0_val : getS s16 (bl.lay.slot 0) FP_L_B = B ⟨pos + j, hrow⟩ ⟨col, hcol_lt⟩ * (q_div : Int) := by
      have hsrc : getS s15 (bl.lay.bAddr (pos + j) col) FP_L_B = B ⟨pos + j, hrow⟩ ⟨col, hcol_lt⟩ := by
        rw [getS_of_mem_eq hm15_s, hB (pos + j) col hrow hcol_lt]; simp [show pos + j ≠ pos + j - 1 by omega]
      have hqnat : (BitVec.ofNat 64 q_div).toNat = q_div := bv64_toNat_eq (by omega)
      have h := getS_mul_small_of_mod (by decide : 0 < FP_L_B) hmul16
        (by rw [hsrc, hqnat]; exact (hfit_mul ⟨col, hcol_lt⟩).1)
        (by rw [hsrc, hqnat]; exact (hfit_mul ⟨col, hcol_lt⟩).2)
      rwa [hsrc, hqnat] at h
    -- 1847..1861: bi_add(bAddr (pos+j-1) col, bAddr (pos+j-1) col, slot 0, 5)
    obtain ⟨s17, r17, hpc17, hm17, hx28_17, hr17⟩ := call_get_bkz_base bl.lay hk1 (idx := 1847)
      (by omega) hpc16 dec_1847
      (pc_jal_bwd (idx := 1847) (off := 2095544) (target := 1445) (by decide) (by decide) (by omega) (by omega))
      hregs16
    have hregs17 := fpRegs_of_get_bkz_base hr17 hregs16
    have hhdr_eq16 : ∀ off, off < 8 * BKZ_EXTRA_WORDS → rdW s16 (bl.bkzBase + off) = rdW s (bl.bkzBase + off) :=
      fun off hoff => hmem16_s.rdW_eq (by omega) (Or.inr (by have : bl.lay.bBase ≤ bl.lay.btmpBase := (by unfold FPLayout.btmpBase; omega); omega))
    obtain ⟨s18, r18, hpc18, hm18, hx5_18, hr18⟩ := step_ld_ex (regions := regions) (s := s17)
      (idx := 1848) (addr := bl.bkzBase + OFF_COL) (by omega) hpc17 dec_1848
      (by rw [hx28_17, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hcol_w.toRead.1 hcol_w.toRead.2.1 hcol_w.toRead.2.2 (by decide)
    have hregs18 := fpRegs_of_ne hr18 not_isSReg_x5 hregs17
    obtain ⟨s19, r19, hpc19, hm19, hx6_19, hr19⟩ := step_ld_ex (regions := regions) (s := s18)
      (idx := 1849) (addr := bl.bkzBase + OFF_POS) (by omega) hpc18 dec_1849
      (by rw [(hr18 .x28 (by decide)).trans hx28_17, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hpos_w.toRead.1 hpos_w.toRead.2.1 hpos_w.toRead.2.2 (by decide)
    have hregs19 := fpRegs_of_ne hr19 not_isSReg_x6 hregs18
    obtain ⟨s20, r20, hpc20, hm20, hx7_20, hr20⟩ := step_ld_ex (regions := regions) (s := s19)
      (idx := 1850) (addr := bl.bkzBase + OFF_J) (by omega) hpc19 dec_1850
      (by rw [(hr19 .x28 (by decide)).trans ((hr18 .x28 (by decide)).trans hx28_17),
              show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hj_w.toRead.1 hj_w.toRead.2.1 hj_w.toRead.2.2 (by decide)
    have hregs20 := fpRegs_of_ne hr20 not_isSReg_x7 hregs19
    obtain ⟨s21, r21, hpc21, hm21, hx6_21, hr21⟩ := step_add_nat_ex (regions := regions) (s := s20)
      (idx := 1851) (rd := .x6) (a := pos) (b := j) (by omega) hpc20 dec_1851
      (by rw [hr20 .x6 (by decide), hx6_19, rdW_of_mem_eq (hm18.trans hm17), hhdr_eq16 _ (by unfold OFF_POS BKZ_EXTRA_WORDS; omega), hpos])
      (by rw [hx7_20, rdW_of_mem_eq (hm19.trans (hm18.trans hm17)), hhdr_eq16 _ (by unfold OFF_J BKZ_EXTRA_WORDS; omega), hj]) (by decide)
    have hregs21 := fpRegs_of_ne hr21 not_isSReg_x6 hregs20
    obtain ⟨s22, r22, hpc22, hm22, hx6_22, hr22⟩ := step_addi_neg1_ex (regions := regions) (s := s21)
      (idx := 1852) (rd := .x6) (a := pos + j) (by omega) hpc21 dec_1852 hx6_21 (by omega) (by unfold FP_N at hkN; omega) (by decide)
    have hregs22 := fpRegs_of_ne hr22 not_isSReg_x6 hregs21
    obtain ⟨s23, r23, hpc23, hm23, hx6_23, hr23⟩ := step_mul_nat_ex (regions := regions) (s := s22)
      (idx := 1853) (rd := .x6) (by omega) hpc22 dec_1853 hx6_22 hregs22.hx27 (by decide)
    have hregs23 := fpRegs_of_ne hr23 not_isSReg_x6 hregs22
    obtain ⟨s24, r24, hpc24, hm24, hx6_24, hr24⟩ := step_add_nat_ex (regions := regions) (s := s23)
      (idx := 1854) (rd := .x6) (by omega) hpc23 dec_1854 hregs23.hx19 hx6_23 (by decide)
    have hregs24 := fpRegs_of_ne hr24 not_isSReg_x6 hregs23
    obtain ⟨s25, r25, hpc25, hm25, hx7_25, hr25⟩ := step_li_nat_ex (regions := regions) (s := s24)
      (idx := 1855) (rd := .x7) (rd_nat := 8 * FP_L_B) (by omega) hpc24 dec_1855 (by decide) (by decide) (by decide)
    have hregs25 := fpRegs_of_ne hr25 not_isSReg_x7 hregs24
    have hx5_25 : s25.getReg .x5 = BitVec.ofNat 64 col := by
      rw [hr25 .x5 (by decide), hr24 .x5 (by decide), hr23 .x5 (by decide), hr22 .x5 (by decide),
          hr21 .x5 (by decide), hr20 .x5 (by decide), hr19 .x5 (by decide), hx5_18,
          rdW_of_mem_eq hm17, hhdr_eq16 _ (by unfold OFF_COL BKZ_EXTRA_WORDS; omega), hcol]
    obtain ⟨s26, r26, hpc26, hm26, hx7_26, hr26⟩ := step_mul_nat_ex (regions := regions) (s := s25)
      (idx := 1856) (rd := .x7) (by omega) hpc25 dec_1856 hx5_25 hx7_25 (by decide)
    have hregs26 := fpRegs_of_ne hr26 not_isSReg_x7 hregs25
    obtain ⟨s27, r27, hpc27, hm27, hx10_27, hr27⟩ := step_add_nat_ex (regions := regions) (s := s26)
      (idx := 1857) (rd := .x10) (by omega) hpc26 dec_1857
      ((hr26 .x6 (by decide)).trans ((hr25 .x6 (by decide)).trans hx6_24)) hx7_26 (by decide)
    have hregs27 := fpRegs_of_ne hr27 not_isSReg_x10 hregs26
    obtain ⟨s28, r28, hpc28, hm28, hx11_28, hr28⟩ := step_addi_nat_ex (regions := regions) (s := s27)
      (idx := 1858) (rd := .x11) (off := 0) (by omega) hpc27 dec_1858 hx10_27 (by decide) (by decide) (by decide)
    have hregs28 := fpRegs_of_ne hr28 not_isSReg_x11 hregs27
    obtain ⟨s29, r29, hpc29, hm29, hx12_29, hr29⟩ := step_addi_nat_ex (regions := regions) (s := s28)
      (idx := 1859) (rd := .x12) (off := 0) (by omega) hpc28 dec_1859 hregs28.hx22 (by decide) (by decide) (by decide)
    have hregs29 := fpRegs_of_ne hr29 not_isSReg_x12 hregs28
    obtain ⟨s30, r30, hpc30, hm30, hx13_30, hr30⟩ := step_li_nat_ex (regions := regions) (s := s29)
      (idx := 1860) (rd := .x13) (rd_nat := FP_L_B) (by omega) hpc29 dec_1860 (by decide) (by decide) (by decide)
    have hregs30 := fpRegs_of_ne hr30 not_isSReg_x13 hregs29
    obtain ⟨s31, r31, hpc31, hm31, hx1_31, hr31⟩ := step_jal_ex (regions := regions) (s := s30)
      (idx := 1861) (target := lbl_bi_add) (rd := .x1) (by omega) hpc30 dec_1861
      (pc_jal_bwd (idx := 1861) (off := 2090240) (target := 133) (by decide) (by decide) (by omega) (by omega))
      (by decide)
    have hregs31 := fpRegs_of_ne hr31 not_isSReg_x1 hregs30
    have hm31_16 : s31.mem = s16.mem :=
      hm31.trans (hm30.trans (hm29.trans (hm28.trans (hm27.trans (hm26.trans (hm25.trans (hm24.trans
        (hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans hm17)))))))))))))
    have hbr_jm1 := bAddr_in_bRange bl.lay (show pos + j - 1 < k by omega) hcol_lt
    have hbjm1_ok := bl.lay.bAddr_ok (show pos + j - 1 < k by omega) hcol_lt
    obtain ⟨s32, r32, hpc32, hr32, hmem32, hadd32⟩ := run_bi_add (regions := regions) (s := s31)
      (dst := bl.lay.bAddr (pos + j - 1) col) (pa := bl.lay.bAddr (pos + j - 1) col)
      (pb := bl.lay.slot 0) (L := FP_L_B) (ret := 1862)
      hbjm1_ok hbjm1_ok.toRead hslot0_ok.toRead (Or.inl rfl) (Or.inr (Or.inr (by omega)))
      (by decide) (by omega) hpc31 hx1_31
      (by rw [hr31 .x10 (by decide), hr30 .x10 (by decide), hr29 .x10 (by decide), hr28 .x10 (by decide), hx10_27]; rfl)
      (by rw [hr31 .x11 (by decide), hr30 .x11 (by decide), hr29 .x11 (by decide), hx11_28, add_zero]; rfl)
      (by rw [hr31 .x12 (by decide), hr30 .x12 (by decide), hx12_29]; simp [FPLayout.slot])
      ((hr31 .x13 (by decide)).trans hx13_30)
    have hregs32 := FPRegs.of_leaf hr32 hregs31
    have hadd_val : getS s32 (bl.lay.bAddr (pos + j - 1) col) FP_L_B =
        B ⟨pos + j - 1, by omega⟩ ⟨col, hcol_lt⟩ + B ⟨pos + j, hrow⟩ ⟨col, hcol_lt⟩ * (q_div : Int) := by
      have hpa : getS s31 (bl.lay.bAddr (pos + j - 1) col) FP_L_B = B ⟨pos + j - 1, by omega⟩ ⟨col, hcol_lt⟩ := by
        rw [getS_of_mem_eq hm31_16, hmem16_s.getS_eq hbjm1_ok.lt_pow64 (Or.inr (by omega)),
            hB (pos + j - 1) col (by omega) hcol_lt]; simp
      have hpb : getS s31 (bl.lay.slot 0) FP_L_B = B ⟨pos + j, hrow⟩ ⟨col, hcol_lt⟩ * (q_div : Int) := by
        rw [getS_of_mem_eq hm31_16, hslot0_val]
      have h := getS_add_of_bi_add (by decide : 0 < FP_L_B) hadd32
        (by rw [hpa, hpb]; exact (hfit_add ⟨col, hcol_lt⟩).1)
        (by rw [hpa, hpb]; exact (hfit_add ⟨col, hcol_lt⟩).2)
      rwa [hpa, hpb] at h
    -- 1862..1866: col := col + 1; J ins_add_col
    obtain ⟨s33, r33, hpc33, hm33, hx28_33, hr33⟩ := call_get_bkz_base bl.lay hk1 (idx := 1862)
      (by omega) hpc32 dec_1862
      (pc_jal_bwd (idx := 1862) (off := 2095484) (target := 1445) (by decide) (by decide) (by omega) (by omega))
      hregs32
    have hregs33 := fpRegs_of_get_bkz_base hr33 hregs32
    have hmem32_16 : MemOnlyIn s16 s32 (bl.lay.bAddr (pos + j - 1) col) (bl.lay.bAddr (pos + j - 1) col + 8 * FP_L_B) :=
      (MemOnlyIn.of_mem_eq hm31_16 _ _).trans hmem32
    obtain ⟨s34, r34, hpc34, hm34, hx5_34, hr34⟩ := step_ld_ex (regions := regions) (s := s33)
      (idx := 1863) (addr := bl.bkzBase + OFF_COL) (by omega) hpc33 dec_1863
      (by rw [hx28_33, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hcol_w.toRead.1 hcol_w.toRead.2.1 hcol_w.toRead.2.2 (by decide)
    have hregs34 := fpRegs_of_ne hr34 not_isSReg_x5 hregs33
    obtain ⟨s35, r35, hpc35, hm35, hx5_35, hr35⟩ := step_addi_nat_ex (regions := regions) (s := s34)
      (idx := 1864) (rd := .x5) (a := col) (off := 1) (by omega) hpc34 dec_1864
      (by rw [hx5_34, rdW_of_mem_eq hm33, hmem32_16.rdW_eq (by unfold OFF_COL BKZ_EXTRA_WORDS at *; omega) (Or.inr (by omega)),
              hhdr_eq16 _ (by unfold OFF_COL BKZ_EXTRA_WORDS; omega), hcol]) (by decide) (by decide) (by decide)
    have hregs35 := fpRegs_of_ne hr35 not_isSReg_x5 hregs34
    obtain ⟨s36, r36, hpc36, hwr36, hfr36, hr36⟩ := step_sd_ex (regions := regions) (s := s35)
      (idx := 1865) (addr := bl.bkzBase + OFF_COL) (by omega) hpc35 dec_1865
      (by rw [(hr35 .x28 (by decide)).trans ((hr34 .x28 (by decide)).trans hx28_33),
              show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hcol_w.1 hcol_w.2.1 hcol_w.2.2
    have hregs36 := FPRegs.of_sregs (fun r _ => hr36 r) hregs35
    obtain ⟨s37, r37, hpc37, hm37, hr37⟩ := step_j_ex (regions := regions) (s := s36)
      (idx := 1866) (target := lbl_ins_add_col) (by omega) hpc36 dec_1866
      (pc_jal_bwd (idx := 1866) (off := 2097016) (target := 1832) (by decide) (by decide) (by omega) (by omega))
    have hregs37 := FPRegs.of_sregs (fun r _ => hr37 r) hregs36
    let Pmod : Nat → Prop := fun a => InRange a (bl.lay.slot 0) (bl.lay.slot 0 + 8 * FP_L_B) ∨
      InRange a bl.lay.bBase bl.lay.btmpBase ∨ a = bl.bkzBase + OFF_COL
    have hmem_step : MemExcept s s37 Pmod := by
      have h1 : MemExcept s s16 Pmod := MemExcept.of_memOnlyIn hmem16_s fun a ha1 ha2 => Or.inl ⟨ha1, ha2⟩
      have h2 : MemExcept s16 s32 Pmod := MemExcept.of_memOnlyIn hmem32_16 fun a ha1 ha2 => Or.inr (Or.inl ⟨by omega, by omega⟩)
      have h3 : MemExcept s32 s35 Pmod := MemExcept.of_mem_eq (hm35.trans (hm34.trans hm33)) _
      have h4 : MemExcept s35 s36 Pmod := fun a ha hn => hfr36 a ha (fun heq => hn (Or.inr (Or.inr heq)))
      exact (((h1.trans h2).trans h3).trans h4).trans (MemExcept.of_mem_eq hm37 _)
    have hB_next : ∀ r c (hr : r < k) (hc : c < k), getS s37 (bl.lay.bAddr r c) FP_L_B =
        if r = pos + j - 1 ∧ c < col + 1 then
          B ⟨r, hr⟩ ⟨c, hc⟩ + B ⟨pos + j, hrow⟩ ⟨c, hc⟩ * (q_div : Int)
        else B ⟨r, hr⟩ ⟨c, hc⟩ := by
      intro r c hr hc
      have hok := bl.lay.bAddr_ok hr hc
      have hbr := bAddr_in_bRange bl.lay hr hc
      have heq32 : getS s37 (bl.lay.bAddr r c) FP_L_B = getS s32 (bl.lay.bAddr r c) FP_L_B :=
        getS_congr fun w hw => by
          rw [rdW_of_mem_eq hm37, hfr36 _ (by have := hok.lt_pow64; omega) (by unfold OFF_COL; omega),
              rdW_of_mem_eq (hm35.trans (hm34.trans hm33))]
      rw [heq32]
      by_cases hrc : r = pos + j - 1 ∧ c = col
      · rcases hrc with ⟨rfl, hc_eq⟩
        subst c
        rw [hadd_val]; simp [Nat.lt_succ_self]
      · have hdisj := bAddr_disjoint bl.lay (r1 := pos + j - 1) (c1 := col) (r2 := r) (c2 := c) hcol_lt hc (by
          by_contra h
          have h1 : pos + j - 1 = r := by by_contra hne; exact h (Or.inl hne)
          have h2 : col = c := by by_contra hne; exact h (Or.inr hne)
          exact hrc ⟨h1.symm, h2.symm⟩)
        rw [hmem32_16.getS_eq hok.lt_pow64 hdisj.symm, hmem16_s.getS_eq hok.lt_pow64 (Or.inr (by omega)), hB r c hr hc]
        have hiff : (r = pos + j - 1 ∧ c < col) ↔ (r = pos + j - 1 ∧ c < col + 1) := by omega
        simp [hiff]
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hBf⟩ := ih (col + 1) s37 (by omega) hpc37 hregs37
      (by rw [hmem_step _ (by unfold OFF_POS BKZ_EXTRA_WORDS at *; omega)
              (by simp only [Pmod, InRange, OFF_POS, OFF_COL]; have : bl.lay.bBase ≤ bl.lay.btmpBase := (by unfold FPLayout.btmpBase; omega); omega), hpos])
      (by rw [hmem_step _ (by unfold OFF_J BKZ_EXTRA_WORDS at *; omega)
              (by simp only [Pmod, InRange, OFF_J, OFF_COL]; have : bl.lay.bBase ≤ bl.lay.btmpBase := (by unfold FPLayout.btmpBase; omega); omega), hj])
      (by rw [hmem_step _ (by unfold OFF_QDIV BKZ_EXTRA_WORDS at *; omega)
              (by simp only [Pmod, InRange, OFF_QDIV, OFF_COL]; have : bl.lay.bBase ≤ bl.lay.btmpBase := (by unfold FPLayout.btmpBase; omega); omega), hq])
      (by rw [rdW_of_mem_eq hm37, hwr36, hx5_35])
      hB_next
    have hr_1 := (((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)
    have hr_2 := ((((((GuardedRunsLe.of_exact r10).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo
      (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo r16
    have hr_3 := (((((((r17.thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)).thenDo
      (GuardedRunsLe.of_exact r20)).thenDo (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo
      (GuardedRunsLe.of_exact r23)).thenDo (GuardedRunsLe.of_exact r24)).thenDo (GuardedRunsLe.of_exact r25)
    have hr_4 := ((((((GuardedRunsLe.of_exact r26).thenDo (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo
      (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)).thenDo (GuardedRunsLe.of_exact r31)).thenDo r32
    have hr_5 := ((((r33.thenDo (GuardedRunsLe.of_exact r34)).thenDo (GuardedRunsLe.of_exact r35)).thenDo
      (GuardedRunsLe.of_exact r36)).thenDo (GuardedRunsLe.of_exact r37)).thenDo rf
    exact ⟨sf, ((((hr_1.thenDo hr_2).thenDo hr_3).thenDo hr_4).thenDo hr_5).mono
      (by unfold FP_L_B at *; omega) (by unfold FP_L_B at *; omega),
      hpcf, hregsf, hmem_step.trans hmemf, hBf⟩

-- =====================================================================
-- 6. `ins_swap_col` (`1870..1916` → `1816`): Swap Rows `pos+j-1` and `pos+j`
-- =====================================================================

private theorem ins_swap_col_loop {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {pos j : Nat}
    (hj1 : 1 ≤ j) (hrow : pos + j < k) (B : Fin k → Fin k → Int) :
    ∀ (rem col : Nat) (s : State),
      col + rem = k →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ins_swap_col) →
      FPRegs bl.lay s →
      rdW s (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos →
      rdW s (bl.bkzBase + OFF_J) = BitVec.ofNat 64 j →
      rdW s (bl.bkzBase + OFF_COL) = BitVec.ofNat 64 col →
      (∀ r c (hr : r < k) (hc : c < k), getS s (bl.lay.bAddr r c) FP_L_B =
        if c < col then rowSwap B ⟨pos + j - 1, by omega⟩ ⟨pos + j, hrow⟩ ⟨r, hr⟩ ⟨c, hc⟩
        else B ⟨r, hr⟩ ⟨c, hc⟩) →
      ∃ sf : State, GuardedRunsLe regions s sf (318 * rem + 12) (318 * rem + 12) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ins_gcd_while) ∧
        FPRegs bl.lay sf ∧
        MemExcept s sf (fun a => InRange a (bl.lay.slot 0) (bl.lay.slot 0 + 8 * FP_L_B) ∨
          InRange a bl.lay.bBase bl.lay.btmpBase ∨ a = bl.bkzBase + OFF_COL) ∧
        (∀ r c (hr : r < k) (hc : c < k),
          getS sf (bl.lay.bAddr r c) FP_L_B =
            rowSwap B ⟨pos + j - 1, by omega⟩ ⟨pos + j, hrow⟩ ⟨r, hr⟩ ⟨c, hc⟩) := by
  have hk1 := bl.lay.hk1
  have hkN := bl.lay.hkN
  have hbkz_lt : bl.bkzBase + 8 * BKZ_EXTRA_WORDS < 2 ^ 64 := bl.hbkz_lt
  have hpos_w := bl.hdr_word_ok (w := 3) (by decide)
  have hj_w := bl.hdr_word_ok (w := 7) (by decide)
  have hcol_w := bl.hdr_word_ok (w := 8) (by decide)
  have hslot0_ok : BufOk regions (bl.lay.slot 0) FP_L_B true :=
    (bl.lay.slot_ok (idx := 0) (w := 1) (by decide)).sub (off := 0) (n := FP_L_B) (by decide)
  have hslot0_lt_b : bl.lay.slot 0 + 8 * FP_L_B ≤ bl.lay.bBase := by
    unfold FPLayout.slot FPLayout.bBase FP_L_B FP_L_W; omega
  have hbtmp_le : bl.lay.btmpBase ≤ bl.bkzBase := by
    unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase; omega
  intro rem
  induction rem with
  | zero =>
    intro col s hrem hpc hregs hpos hj hcol hB
    have hcol_eq : col = k := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1870)
      (by omega) hpc dec_1870
      (pc_jal_bwd (idx := 1870) (off := 2095452) (target := 1445) (by decide) (by decide) (by omega) (by omega))
      hregs
    have hregs1 := fpRegs_of_get_bkz_base hr1 hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1871) (addr := bl.bkzBase + OFF_COL) (by omega) hpc1 dec_1871
      (by rw [hx28_1, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hcol_w.toRead.1 hcol_w.toRead.2.1 hcol_w.toRead.2.2 (by decide)
    have hregs2 := fpRegs_of_ne hr2 not_isSReg_x5 hregs1
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2)
      (idx := 1872) (target := lbl_ins_gcd_while) (by omega) hpc2 dec_1872
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx5_2, rdW_of_mem_eq hm1, hcol, hcol_eq, hregs2.hx8,
            bv64_bge_true_of_ge le_rfl (by unfold FP_N at hkN; omega), hpc2]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg s2.setPC (pc_branch_bwd (idx := 1872) (off := 7968) (target := 1816) (by decide) (by decide) (by omega) (by omega)))
    have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    refine ⟨s3, ((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).mono (by omega) (by omega),
      hpc3, FPRegs.of_sregs (fun r _ => hr3 r) hregs2, MemExcept.of_mem_eq hm3_s _, fun r c hr hc => ?_⟩
    rw [getS_of_mem_eq hm3_s, hB r c hr hc, if_pos (by omega)]
  | succ rem ih =>
    intro col s hrem hpc hregs hpos hj hcol hB
    have hcol_lt : col < k := by omega
    have hjm1_lt : pos + j - 1 < k := by omega
    have hbr_jm1 := bAddr_in_bRange bl.lay hjm1_lt hcol_lt
    have hbr_j := bAddr_in_bRange bl.lay hrow hcol_lt
    have hbjm1_ok := bl.lay.bAddr_ok hjm1_lt hcol_lt
    have hbj_ok := bl.lay.bAddr_ok hrow hcol_lt
    have hdisj_rows := bAddr_disjoint bl.lay hcol_lt hcol_lt (Or.inl (show pos + j - 1 ≠ pos + j by omega))
    -- 1870..1884: bi_copy(slot 0, bAddr (pos+j-1) col, 5)
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1870)
      (by omega) hpc dec_1870
      (pc_jal_bwd (idx := 1870) (off := 2095452) (target := 1445) (by decide) (by decide) (by omega) (by omega))
      hregs
    have hregs1 := fpRegs_of_get_bkz_base hr1 hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1871) (addr := bl.bkzBase + OFF_COL) (by omega) hpc1 dec_1871
      (by rw [hx28_1, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hcol_w.toRead.1 hcol_w.toRead.2.1 hcol_w.toRead.2.2 (by decide)
    have hregs2 := fpRegs_of_ne hr2 not_isSReg_x5 hregs1
    have hx5_2v : s2.getReg .x5 = BitVec.ofNat 64 col := by rw [hx5_2, rdW_of_mem_eq hm1, hcol]
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2)
      (idx := 1872) (target := 1873) (by omega) hpc2 dec_1872
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_2v, hregs2.hx8, bv64_bge_false_of_lt hcol_lt (by unfold FP_N at hkN; omega), hpc2, pc_add4]; rfl)
    have hregs3 := FPRegs.of_sregs (fun r _ => hr3 r) hregs2
    have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hx28_3 : s3.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := (hr3 .x28).trans ((hr2 .x28 (by decide)).trans hx28_1)
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3)
      (idx := 1873) (addr := bl.bkzBase + OFF_POS) (by omega) hpc3 dec_1873
      (by rw [hx28_3, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hpos_w.toRead.1 hpos_w.toRead.2.1 hpos_w.toRead.2.2 (by decide)
    have hregs4 := fpRegs_of_ne hr4 not_isSReg_x6 hregs3
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4)
      (idx := 1874) (addr := bl.bkzBase + OFF_J) (by omega) hpc4 dec_1874
      (by rw [(hr4 .x28 (by decide)).trans hx28_3, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hj_w.toRead.1 hj_w.toRead.2.1 hj_w.toRead.2.2 (by decide)
    have hregs5 := fpRegs_of_ne hr5 not_isSReg_x7 hregs4
    obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ := step_add_nat_ex (regions := regions) (s := s5)
      (idx := 1875) (rd := .x6) (a := pos) (b := j) (by omega) hpc5 dec_1875
      (by rw [hr5 .x6 (by decide), hx6_4, rdW_of_mem_eq hm3_s, hpos])
      (by rw [hx7_5, rdW_of_mem_eq (hm4.trans hm3_s), hj]) (by decide)
    have hregs6 := fpRegs_of_ne hr6 not_isSReg_x6 hregs5
    obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ := step_addi_neg1_ex (regions := regions) (s := s6)
      (idx := 1876) (rd := .x6) (a := pos + j) (by omega) hpc6 dec_1876 hx6_6 (by omega) (by unfold FP_N at hkN; omega) (by decide)
    have hregs7 := fpRegs_of_ne hr7 not_isSReg_x6 hregs6
    obtain ⟨s8, r8, hpc8, hm8, hx6_8, hr8⟩ := step_mul_nat_ex (regions := regions) (s := s7)
      (idx := 1877) (rd := .x6) (by omega) hpc7 dec_1877 hx6_7 hregs7.hx27 (by decide)
    have hregs8 := fpRegs_of_ne hr8 not_isSReg_x6 hregs7
    obtain ⟨s9, r9, hpc9, hm9, hx6_9, hr9⟩ := step_add_nat_ex (regions := regions) (s := s8)
      (idx := 1878) (rd := .x6) (by omega) hpc8 dec_1878 hregs8.hx19 hx6_8 (by decide)
    have hregs9 := fpRegs_of_ne hr9 not_isSReg_x6 hregs8
    obtain ⟨s10, r10, hpc10, hm10, hx7_10, hr10⟩ := step_li_nat_ex (regions := regions) (s := s9)
      (idx := 1879) (rd := .x7) (rd_nat := 8 * FP_L_B) (by omega) hpc9 dec_1879 (by decide) (by decide) (by decide)
    have hregs10 := fpRegs_of_ne hr10 not_isSReg_x7 hregs9
    have hx5_10 : s10.getReg .x5 = BitVec.ofNat 64 col :=
      (hr10 .x5 (by decide)).trans ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans
        ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans
          ((hr4 .x5 (by decide)).trans ((hr3 .x5).trans hx5_2v)))))))
    obtain ⟨s11, r11, hpc11, hm11, hx7_11, hr11⟩ := step_mul_nat_ex (regions := regions) (s := s10)
      (idx := 1880) (rd := .x7) (by omega) hpc10 dec_1880 hx5_10 hx7_10 (by decide)
    have hregs11 := fpRegs_of_ne hr11 not_isSReg_x7 hregs10
    obtain ⟨s12, r12, hpc12, hm12, hx11_12, hr12⟩ := step_add_nat_ex (regions := regions) (s := s11)
      (idx := 1881) (rd := .x11) (by omega) hpc11 dec_1881
      ((hr11 .x6 (by decide)).trans ((hr10 .x6 (by decide)).trans hx6_9)) hx7_11 (by decide)
    have hregs12 := fpRegs_of_ne hr12 not_isSReg_x11 hregs11
    obtain ⟨s13, r13, hpc13, hm13, hx10_13, hr13⟩ := step_addi_nat_ex (regions := regions) (s := s12)
      (idx := 1882) (rd := .x10) (off := 0) (by omega) hpc12 dec_1882 hregs12.hx22 (by decide) (by decide) (by decide)
    have hregs13 := fpRegs_of_ne hr13 not_isSReg_x10 hregs12
    obtain ⟨s14, r14, hpc14, hm14, hx12_14, hr14⟩ := step_li_nat_ex (regions := regions) (s := s13)
      (idx := 1883) (rd := .x12) (rd_nat := FP_L_B) (by omega) hpc13 dec_1883 (by decide) (by decide) (by decide)
    have hregs14 := fpRegs_of_ne hr14 not_isSReg_x12 hregs13
    obtain ⟨s15, r15, hpc15, hm15, hx1_15, hr15⟩ := step_jal_ex (regions := regions) (s := s14)
      (idx := 1884) (target := lbl_bi_copy) (rd := .x1) (by omega) hpc14 dec_1884
      (pc_jal_bwd (idx := 1884) (off := 2090012) (target := 99) (by decide) (by decide) (by omega) (by omega))
      (by decide)
    have hregs15 := fpRegs_of_ne hr15 not_isSReg_x1 hregs14
    have hm15_s : s15.mem = s.mem :=
      hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans hm3_s)))))))))))
    obtain ⟨s16, r16, hpc16, hr16, hmem16, _, hcp16⟩ := run_bi_copy (regions := regions) (s := s15)
      (dst := bl.lay.slot 0) (src := bl.lay.bAddr (pos + j - 1) col) (L := FP_L_B) (ret := 1885)
      hslot0_ok hbjm1_ok.toRead (Or.inr (Or.inl (by omega))) (by decide) (by omega) hpc15 hx1_15
      (by rw [hr15 .x10 (by decide), hr14 .x10 (by decide), hx10_13]; simp [FPLayout.slot])
      (by rw [hr15 .x11 (by decide), hr14 .x11 (by decide), hr13 .x11 (by decide), hx11_12]; rfl)
      ((hr15 .x12 (by decide)).trans hx12_14)
    have hregs16 := FPRegs.of_leaf hr16 hregs15
    have hmem16_s : MemOnlyIn s s16 (bl.lay.slot 0) (bl.lay.slot 0 + 8 * FP_L_B) :=
      (MemOnlyIn.of_mem_eq hm15_s _ _).trans hmem16
    have hhdr16 : ∀ off, off < 8 * BKZ_EXTRA_WORDS → rdW s16 (bl.bkzBase + off) = rdW s (bl.bkzBase + off) :=
      fun off hoff => hmem16_s.rdW_eq (by omega) (Or.inr (by have : bl.lay.bBase ≤ bl.lay.btmpBase := (by unfold FPLayout.btmpBase; omega); omega))
    -- 1885..1898: bi_copy(bAddr (pos+j-1) col, bAddr (pos+j) col, 5)
    obtain ⟨s17, r17, hpc17, hm17, hx28_17, hr17⟩ := call_get_bkz_base bl.lay hk1 (idx := 1885)
      (by omega) hpc16 dec_1885
      (pc_jal_bwd (idx := 1885) (off := 2095392) (target := 1445) (by decide) (by decide) (by omega) (by omega))
      hregs16
    have hregs17 := fpRegs_of_get_bkz_base hr17 hregs16
    obtain ⟨s18, r18, hpc18, hm18, hx5_18, hr18⟩ := step_ld_ex (regions := regions) (s := s17)
      (idx := 1886) (addr := bl.bkzBase + OFF_COL) (by omega) hpc17 dec_1886
      (by rw [hx28_17, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hcol_w.toRead.1 hcol_w.toRead.2.1 hcol_w.toRead.2.2 (by decide)
    have hregs18 := fpRegs_of_ne hr18 not_isSReg_x5 hregs17
    obtain ⟨s19, r19, hpc19, hm19, hx6_19, hr19⟩ := step_ld_ex (regions := regions) (s := s18)
      (idx := 1887) (addr := bl.bkzBase + OFF_POS) (by omega) hpc18 dec_1887
      (by rw [(hr18 .x28 (by decide)).trans hx28_17, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hpos_w.toRead.1 hpos_w.toRead.2.1 hpos_w.toRead.2.2 (by decide)
    have hregs19 := fpRegs_of_ne hr19 not_isSReg_x6 hregs18
    obtain ⟨s20, r20, hpc20, hm20, hx7_20, hr20⟩ := step_ld_ex (regions := regions) (s := s19)
      (idx := 1888) (addr := bl.bkzBase + OFF_J) (by omega) hpc19 dec_1888
      (by rw [(hr19 .x28 (by decide)).trans ((hr18 .x28 (by decide)).trans hx28_17),
              show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hj_w.toRead.1 hj_w.toRead.2.1 hj_w.toRead.2.2 (by decide)
    have hregs20 := fpRegs_of_ne hr20 not_isSReg_x7 hregs19
    obtain ⟨s21, r21, hpc21, hm21, hx6_21, hr21⟩ := step_add_nat_ex (regions := regions) (s := s20)
      (idx := 1889) (rd := .x6) (a := pos) (b := j) (by omega) hpc20 dec_1889
      (by rw [hr20 .x6 (by decide), hx6_19, rdW_of_mem_eq (hm18.trans hm17), hhdr16 _ (by unfold OFF_POS BKZ_EXTRA_WORDS; omega), hpos])
      (by rw [hx7_20, rdW_of_mem_eq (hm19.trans (hm18.trans hm17)), hhdr16 _ (by unfold OFF_J BKZ_EXTRA_WORDS; omega), hj]) (by decide)
    have hregs21 := fpRegs_of_ne hr21 not_isSReg_x6 hregs20
    obtain ⟨s22, r22, hpc22, hm22, hx6_22, hr22⟩ := step_addi_neg1_ex (regions := regions) (s := s21)
      (idx := 1890) (rd := .x6) (a := pos + j) (by omega) hpc21 dec_1890 hx6_21 (by omega) (by unfold FP_N at hkN; omega) (by decide)
    have hregs22 := fpRegs_of_ne hr22 not_isSReg_x6 hregs21
    obtain ⟨s23, r23, hpc23, hm23, hx6_23, hr23⟩ := step_mul_nat_ex (regions := regions) (s := s22)
      (idx := 1891) (rd := .x6) (by omega) hpc22 dec_1891 hx6_22 hregs22.hx27 (by decide)
    have hregs23 := fpRegs_of_ne hr23 not_isSReg_x6 hregs22
    obtain ⟨s24, r24, hpc24, hm24, hx6_24, hr24⟩ := step_add_nat_ex (regions := regions) (s := s23)
      (idx := 1892) (rd := .x6) (by omega) hpc23 dec_1892 hregs23.hx19 hx6_23 (by decide)
    have hregs24 := fpRegs_of_ne hr24 not_isSReg_x6 hregs23
    obtain ⟨s25, r25, hpc25, hm25, hx7_25, hr25⟩ := step_li_nat_ex (regions := regions) (s := s24)
      (idx := 1893) (rd := .x7) (rd_nat := 8 * FP_L_B) (by omega) hpc24 dec_1893 (by decide) (by decide) (by decide)
    have hregs25 := fpRegs_of_ne hr25 not_isSReg_x7 hregs24
    have hx5_25 : s25.getReg .x5 = BitVec.ofNat 64 col := by
      rw [hr25 .x5 (by decide), hr24 .x5 (by decide), hr23 .x5 (by decide), hr22 .x5 (by decide),
          hr21 .x5 (by decide), hr20 .x5 (by decide), hr19 .x5 (by decide), hx5_18,
          rdW_of_mem_eq hm17, hhdr16 _ (by unfold OFF_COL BKZ_EXTRA_WORDS; omega), hcol]
    obtain ⟨s26, r26, hpc26, hm26, hx7_26, hr26⟩ := step_mul_nat_ex (regions := regions) (s := s25)
      (idx := 1894) (rd := .x7) (by omega) hpc25 dec_1894 hx5_25 hx7_25 (by decide)
    have hregs26 := fpRegs_of_ne hr26 not_isSReg_x7 hregs25
    obtain ⟨s27, r27, hpc27, hm27, hx10_27, hr27⟩ := step_add_nat_ex (regions := regions) (s := s26)
      (idx := 1895) (rd := .x10) (by omega) hpc26 dec_1895
      ((hr26 .x6 (by decide)).trans ((hr25 .x6 (by decide)).trans hx6_24)) hx7_26 (by decide)
    have hregs27 := fpRegs_of_ne hr27 not_isSReg_x10 hregs26
    obtain ⟨s28, r28, hpc28, hm28, hx11_28, hr28⟩ := step_add_nat_ex (regions := regions) (s := s27)
      (idx := 1896) (rd := .x11) (by omega) hpc27 dec_1896 hx10_27 hregs27.hx27 (by decide)
    have hregs28 := fpRegs_of_ne hr28 not_isSReg_x11 hregs27
    obtain ⟨s29, r29, hpc29, hm29, hx12_29, hr29⟩ := step_li_nat_ex (regions := regions) (s := s28)
      (idx := 1897) (rd := .x12) (rd_nat := FP_L_B) (by omega) hpc28 dec_1897 (by decide) (by decide) (by decide)
    have hregs29 := fpRegs_of_ne hr29 not_isSReg_x12 hregs28
    obtain ⟨s30, r30, hpc30, hm30, hx1_30, hr30⟩ := step_jal_ex (regions := regions) (s := s29)
      (idx := 1898) (target := lbl_bi_copy) (rd := .x1) (by omega) hpc29 dec_1898
      (pc_jal_bwd (idx := 1898) (off := 2089956) (target := 99) (by decide) (by decide) (by omega) (by omega))
      (by decide)
    have hregs30 := fpRegs_of_ne hr30 not_isSReg_x1 hregs29
    have hm30_16 : s30.mem = s16.mem :=
      hm30.trans (hm29.trans (hm28.trans (hm27.trans (hm26.trans (hm25.trans (hm24.trans
        (hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans hm17))))))))))))
    have haddr_step : bl.lay.bAddr (pos + j - 1) col + bl.lay.bStride = bl.lay.bAddr (pos + j) col := by
      simp only [FPLayout.bAddr]
      have hsub : pos + j - 1 + 1 = pos + j := by omega
      have h1 : (pos + j - 1) * bl.lay.bStride + bl.lay.bStride = (pos + j) * bl.lay.bStride := by
        calc (pos + j - 1) * bl.lay.bStride + bl.lay.bStride
            = (pos + j - 1 + 1) * bl.lay.bStride := (Nat.succ_mul _ _).symm
          _ = (pos + j) * bl.lay.bStride := by rw [hsub]
      omega
    obtain ⟨s31, r31, hpc31, hr31, hmem31, _, hcp31⟩ := run_bi_copy (regions := regions) (s := s30)
      (dst := bl.lay.bAddr (pos + j - 1) col) (src := bl.lay.bAddr (pos + j) col) (L := FP_L_B) (ret := 1899)
      hbjm1_ok hbj_ok.toRead (Or.inr hdisj_rows) (by decide) (by omega) hpc30 hx1_30
      (by rw [hr30 .x10 (by decide), hr29 .x10 (by decide), hr28 .x10 (by decide), hx10_27]; rfl)
      (by rw [hr30 .x11 (by decide), hr29 .x11 (by decide), hx11_28]; exact congrArg (BitVec.ofNat 64) haddr_step)
      ((hr30 .x12 (by decide)).trans hx12_29)
    have hregs31 := FPRegs.of_leaf hr31 hregs30
    have hmem31_16 : MemOnlyIn s16 s31 (bl.lay.bAddr (pos + j - 1) col) (bl.lay.bAddr (pos + j - 1) col + 8 * FP_L_B) :=
      (MemOnlyIn.of_mem_eq hm30_16 _ _).trans hmem31
    have hhdr31 : ∀ off, off < 8 * BKZ_EXTRA_WORDS → rdW s31 (bl.bkzBase + off) = rdW s (bl.bkzBase + off) :=
      fun off hoff => (hmem31_16.rdW_eq (by omega) (Or.inr (by omega))).trans (hhdr16 off hoff)
    -- 1899..1911: bi_copy(bAddr (pos+j) col, slot 0, 5)
    obtain ⟨s32, r32, hpc32, hm32, hx28_32, hr32⟩ := call_get_bkz_base bl.lay hk1 (idx := 1899)
      (by omega) hpc31 dec_1899
      (pc_jal_bwd (idx := 1899) (off := 2095336) (target := 1445) (by decide) (by decide) (by omega) (by omega))
      hregs31
    have hregs32 := fpRegs_of_get_bkz_base hr32 hregs31
    obtain ⟨s33, r33, hpc33, hm33, hx5_33, hr33⟩ := step_ld_ex (regions := regions) (s := s32)
      (idx := 1900) (addr := bl.bkzBase + OFF_COL) (by omega) hpc32 dec_1900
      (by rw [hx28_32, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hcol_w.toRead.1 hcol_w.toRead.2.1 hcol_w.toRead.2.2 (by decide)
    have hregs33 := fpRegs_of_ne hr33 not_isSReg_x5 hregs32
    obtain ⟨s34, r34, hpc34, hm34, hx6_34, hr34⟩ := step_ld_ex (regions := regions) (s := s33)
      (idx := 1901) (addr := bl.bkzBase + OFF_POS) (by omega) hpc33 dec_1901
      (by rw [(hr33 .x28 (by decide)).trans hx28_32, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hpos_w.toRead.1 hpos_w.toRead.2.1 hpos_w.toRead.2.2 (by decide)
    have hregs34 := fpRegs_of_ne hr34 not_isSReg_x6 hregs33
    obtain ⟨s35, r35, hpc35, hm35, hx7_35, hr35⟩ := step_ld_ex (regions := regions) (s := s34)
      (idx := 1902) (addr := bl.bkzBase + OFF_J) (by omega) hpc34 dec_1902
      (by rw [(hr34 .x28 (by decide)).trans ((hr33 .x28 (by decide)).trans hx28_32),
              show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hj_w.toRead.1 hj_w.toRead.2.1 hj_w.toRead.2.2 (by decide)
    have hregs35 := fpRegs_of_ne hr35 not_isSReg_x7 hregs34
    obtain ⟨s36, r36, hpc36, hm36, hx6_36, hr36⟩ := step_add_nat_ex (regions := regions) (s := s35)
      (idx := 1903) (rd := .x6) (a := pos) (b := j) (by omega) hpc35 dec_1903
      (by rw [hr35 .x6 (by decide), hx6_34, rdW_of_mem_eq (hm33.trans hm32), hhdr31 _ (by unfold OFF_POS BKZ_EXTRA_WORDS; omega), hpos])
      (by rw [hx7_35, rdW_of_mem_eq (hm34.trans (hm33.trans hm32)), hhdr31 _ (by unfold OFF_J BKZ_EXTRA_WORDS; omega), hj]) (by decide)
    have hregs36 := fpRegs_of_ne hr36 not_isSReg_x6 hregs35
    obtain ⟨s37, r37, hpc37, hm37, hx6_37, hr37⟩ := step_mul_nat_ex (regions := regions) (s := s36)
      (idx := 1904) (rd := .x6) (by omega) hpc36 dec_1904 hx6_36 hregs36.hx27 (by decide)
    have hregs37 := fpRegs_of_ne hr37 not_isSReg_x6 hregs36
    obtain ⟨s38, r38, hpc38, hm38, hx6_38, hr38⟩ := step_add_nat_ex (regions := regions) (s := s37)
      (idx := 1905) (rd := .x6) (by omega) hpc37 dec_1905 hregs37.hx19 hx6_37 (by decide)
    have hregs38 := fpRegs_of_ne hr38 not_isSReg_x6 hregs37
    obtain ⟨s39, r39, hpc39, hm39, hx7_39, hr39⟩ := step_li_nat_ex (regions := regions) (s := s38)
      (idx := 1906) (rd := .x7) (rd_nat := 8 * FP_L_B) (by omega) hpc38 dec_1906 (by decide) (by decide) (by decide)
    have hregs39 := fpRegs_of_ne hr39 not_isSReg_x7 hregs38
    have hx5_39 : s39.getReg .x5 = BitVec.ofNat 64 col := by
      rw [hr39 .x5 (by decide), hr38 .x5 (by decide), hr37 .x5 (by decide), hr36 .x5 (by decide),
          hr35 .x5 (by decide), hr34 .x5 (by decide), hx5_33, rdW_of_mem_eq hm32,
          hhdr31 _ (by unfold OFF_COL BKZ_EXTRA_WORDS; omega), hcol]
    obtain ⟨s40, r40, hpc40, hm40, hx7_40, hr40⟩ := step_mul_nat_ex (regions := regions) (s := s39)
      (idx := 1907) (rd := .x7) (by omega) hpc39 dec_1907 hx5_39 hx7_39 (by decide)
    have hregs40 := fpRegs_of_ne hr40 not_isSReg_x7 hregs39
    obtain ⟨s41, r41, hpc41, hm41, hx10_41, hr41⟩ := step_add_nat_ex (regions := regions) (s := s40)
      (idx := 1908) (rd := .x10) (by omega) hpc40 dec_1908
      ((hr40 .x6 (by decide)).trans ((hr39 .x6 (by decide)).trans hx6_38)) hx7_40 (by decide)
    have hregs41 := fpRegs_of_ne hr41 not_isSReg_x10 hregs40
    obtain ⟨s42, r42, hpc42, hm42, hx11_42, hr42⟩ := step_addi_nat_ex (regions := regions) (s := s41)
      (idx := 1909) (rd := .x11) (off := 0) (by omega) hpc41 dec_1909 hregs41.hx22 (by decide) (by decide) (by decide)
    have hregs42 := fpRegs_of_ne hr42 not_isSReg_x11 hregs41
    obtain ⟨s43, r43, hpc43, hm43, hx12_43, hr43⟩ := step_li_nat_ex (regions := regions) (s := s42)
      (idx := 1910) (rd := .x12) (rd_nat := FP_L_B) (by omega) hpc42 dec_1910 (by decide) (by decide) (by decide)
    have hregs43 := fpRegs_of_ne hr43 not_isSReg_x12 hregs42
    obtain ⟨s44, r44, hpc44, hm44, hx1_44, hr44⟩ := step_jal_ex (regions := regions) (s := s43)
      (idx := 1911) (target := lbl_bi_copy) (rd := .x1) (by omega) hpc43 dec_1911
      (pc_jal_bwd (idx := 1911) (off := 2089904) (target := 99) (by decide) (by decide) (by omega) (by omega))
      (by decide)
    have hregs44 := fpRegs_of_ne hr44 not_isSReg_x1 hregs43
    have hm44_31 : s44.mem = s31.mem :=
      hm44.trans (hm43.trans (hm42.trans (hm41.trans (hm40.trans (hm39.trans (hm38.trans
        (hm37.trans (hm36.trans (hm35.trans (hm34.trans (hm33.trans hm32)))))))))))
    obtain ⟨s45, r45, hpc45, hr45, hmem45, _, hcp45⟩ := run_bi_copy (regions := regions) (s := s44)
      (dst := bl.lay.bAddr (pos + j) col) (src := bl.lay.slot 0) (L := FP_L_B) (ret := 1912)
      hbj_ok hslot0_ok.toRead (Or.inr (Or.inr (by omega))) (by decide) (by omega) hpc44 hx1_44
      (by rw [hr44 .x10 (by decide), hr43 .x10 (by decide), hr42 .x10 (by decide), hx10_41]; rfl)
      (by rw [hr44 .x11 (by decide), hr43 .x11 (by decide), hx11_42]; simp [FPLayout.slot])
      ((hr44 .x12 (by decide)).trans hx12_43)
    have hregs45 := FPRegs.of_leaf hr45 hregs44
    have hmem45_31 : MemOnlyIn s31 s45 (bl.lay.bAddr (pos + j) col) (bl.lay.bAddr (pos + j) col + 8 * FP_L_B) :=
      (MemOnlyIn.of_mem_eq hm44_31 _ _).trans hmem45
    -- 1912..1916: col := col + 1; J ins_swap_col
    obtain ⟨s46, r46, hpc46, hm46, hx28_46, hr46⟩ := call_get_bkz_base bl.lay hk1 (idx := 1912)
      (by omega) hpc45 dec_1912
      (pc_jal_bwd (idx := 1912) (off := 2095284) (target := 1445) (by decide) (by decide) (by omega) (by omega))
      hregs45
    have hregs46 := fpRegs_of_get_bkz_base hr46 hregs45
    obtain ⟨s47, r47, hpc47, hm47, hx5_47, hr47⟩ := step_ld_ex (regions := regions) (s := s46)
      (idx := 1913) (addr := bl.bkzBase + OFF_COL) (by omega) hpc46 dec_1913
      (by rw [hx28_46, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hcol_w.toRead.1 hcol_w.toRead.2.1 hcol_w.toRead.2.2 (by decide)
    have hregs47 := fpRegs_of_ne hr47 not_isSReg_x5 hregs46
    obtain ⟨s48, r48, hpc48, hm48, hx5_48, hr48⟩ := step_addi_nat_ex (regions := regions) (s := s47)
      (idx := 1914) (rd := .x5) (a := col) (off := 1) (by omega) hpc47 dec_1914
      (by rw [hx5_47, rdW_of_mem_eq hm46, hmem45_31.rdW_eq (by unfold OFF_COL BKZ_EXTRA_WORDS at *; omega) (Or.inr (by omega)),
              hhdr31 _ (by unfold OFF_COL BKZ_EXTRA_WORDS; omega), hcol]) (by decide) (by decide) (by decide)
    have hregs48 := fpRegs_of_ne hr48 not_isSReg_x5 hregs47
    obtain ⟨s49, r49, hpc49, hwr49, hfr49, hr49⟩ := step_sd_ex (regions := regions) (s := s48)
      (idx := 1915) (addr := bl.bkzBase + OFF_COL) (by omega) hpc48 dec_1915
      (by rw [(hr48 .x28 (by decide)).trans ((hr47 .x28 (by decide)).trans hx28_46),
              show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hcol_w.1 hcol_w.2.1 hcol_w.2.2
    have hregs49 := FPRegs.of_sregs (fun r _ => hr49 r) hregs48
    obtain ⟨s50, r50, hpc50, hm50, hr50⟩ := step_j_ex (regions := regions) (s := s49)
      (idx := 1916) (target := lbl_ins_swap_col) (by omega) hpc49 dec_1916
      (pc_jal_bwd (idx := 1916) (off := 2096968) (target := 1870) (by decide) (by decide) (by omega) (by omega))
    have hregs50 := FPRegs.of_sregs (fun r _ => hr50 r) hregs49
    let Pmod : Nat → Prop := fun a => InRange a (bl.lay.slot 0) (bl.lay.slot 0 + 8 * FP_L_B) ∨
      InRange a bl.lay.bBase bl.lay.btmpBase ∨ a = bl.bkzBase + OFF_COL
    have hmem_step : MemExcept s s50 Pmod := by
      have h1 : MemExcept s s16 Pmod := MemExcept.of_memOnlyIn hmem16_s fun a ha1 ha2 => Or.inl ⟨ha1, ha2⟩
      have h2 : MemExcept s16 s31 Pmod := MemExcept.of_memOnlyIn hmem31_16 fun a ha1 ha2 => Or.inr (Or.inl ⟨by omega, by omega⟩)
      have h3 : MemExcept s31 s45 Pmod := MemExcept.of_memOnlyIn hmem45_31 fun a ha1 ha2 => Or.inr (Or.inl ⟨by omega, by omega⟩)
      have h4 : MemExcept s45 s48 Pmod := MemExcept.of_mem_eq (hm48.trans (hm47.trans hm46)) _
      have h5 : MemExcept s48 s49 Pmod := fun a ha hn => hfr49 a ha (fun heq => hn (Or.inr (Or.inr heq)))
      exact ((((h1.trans h2).trans h3).trans h4).trans h5).trans (MemExcept.of_mem_eq hm50 _)
    have hB_next : ∀ r c (hr : r < k) (hc : c < k), getS s50 (bl.lay.bAddr r c) FP_L_B =
        if c < col + 1 then rowSwap B ⟨pos + j - 1, hjm1_lt⟩ ⟨pos + j, hrow⟩ ⟨r, hr⟩ ⟨c, hc⟩
        else B ⟨r, hr⟩ ⟨c, hc⟩ := by
      intro r c hr hc
      have hok := bl.lay.bAddr_ok hr hc
      have hbr := bAddr_in_bRange bl.lay hr hc
      have heq45 : getS s50 (bl.lay.bAddr r c) FP_L_B = getS s45 (bl.lay.bAddr r c) FP_L_B :=
        getS_congr fun w hw => by
          rw [rdW_of_mem_eq hm50, hfr49 _ (by have := hok.lt_pow64; omega) (by unfold OFF_COL; omega),
              rdW_of_mem_eq (hm48.trans (hm47.trans hm46))]
      rw [heq45]
      by_cases hc_eq : c = col
      · subst c
        rw [if_pos (by omega)]
        by_cases hr1 : r = pos + j - 1
        · subst hr1
          rw [hmem45_31.getS_eq hok.lt_pow64 hdisj_rows, hcp31, getS_of_mem_eq hm30_16,
              hmem16_s.getS_eq hbj_ok.lt_pow64 (Or.inr (by omega)), hB (pos + j) col hrow hc, if_neg (by omega)]
          unfold rowSwap; simp [Equiv.swap_apply_left]
        · by_cases hr2 : r = pos + j
          · subst hr2
            rw [hcp45, getS_of_mem_eq hm44_31, hmem31_16.getS_eq hslot0_ok.lt_pow64 (Or.inl (by omega)),
                hcp16, getS_of_mem_eq hm15_s, hB (pos + j - 1) col hjm1_lt hc, if_neg (by omega)]
            unfold rowSwap; simp [Equiv.swap_apply_right]
          · have hd1 := bAddr_disjoint bl.lay hcol_lt hc (Or.inl (show pos + j ≠ r by omega))
            have hd2 := bAddr_disjoint bl.lay hcol_lt hc (Or.inl (show pos + j - 1 ≠ r by omega))
            rw [hmem45_31.getS_eq hok.lt_pow64 hd1.symm, hmem31_16.getS_eq hok.lt_pow64 hd2.symm,
                hmem16_s.getS_eq hok.lt_pow64 (Or.inr (by omega)), hB r col hr hc, if_neg (by omega)]
            unfold rowSwap
            have hne1 : (⟨r, hr⟩ : Fin k) ≠ ⟨pos + j - 1, hjm1_lt⟩ := fun h => hr1 (congrArg Fin.val h)
            have hne2 : (⟨r, hr⟩ : Fin k) ≠ ⟨pos + j, hrow⟩ := fun h => hr2 (congrArg Fin.val h)
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      · have hd1 := bAddr_disjoint bl.lay (r1 := pos + j) (c1 := col) (r2 := r) (c2 := c) hcol_lt hc (Or.inr (show col ≠ c by omega))
        have hd2 := bAddr_disjoint bl.lay (r1 := pos + j - 1) (c1 := col) (r2 := r) (c2 := c) hcol_lt hc (Or.inr (show col ≠ c by omega))
        rw [hmem45_31.getS_eq hok.lt_pow64 hd1.symm, hmem31_16.getS_eq hok.lt_pow64 hd2.symm,
            hmem16_s.getS_eq hok.lt_pow64 (Or.inr (by omega)), hB r c hr hc]
        have hiff : c < col ↔ c < col + 1 := by omega
        simp [hiff]
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hBf⟩ := ih (col + 1) s50 (by omega) hpc50 hregs50
      (by rw [hmem_step _ (by unfold OFF_POS BKZ_EXTRA_WORDS at *; omega)
              (by simp only [Pmod, InRange, OFF_POS, OFF_COL]; have : bl.lay.bBase ≤ bl.lay.btmpBase := (by unfold FPLayout.btmpBase; omega); omega), hpos])
      (by rw [hmem_step _ (by unfold OFF_J BKZ_EXTRA_WORDS at *; omega)
              (by simp only [Pmod, InRange, OFF_J, OFF_COL]; have : bl.lay.bBase ≤ bl.lay.btmpBase := (by unfold FPLayout.btmpBase; omega); omega), hj])
      (by rw [rdW_of_mem_eq hm50, hwr49, hx5_48])
      hB_next
    have hr_1 := (((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)
    have hr_2 := ((((((GuardedRunsLe.of_exact r10).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo
      (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo r16
    have hr_3 := (((((((r17.thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)).thenDo
      (GuardedRunsLe.of_exact r20)).thenDo (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo
      (GuardedRunsLe.of_exact r23)).thenDo (GuardedRunsLe.of_exact r24)).thenDo (GuardedRunsLe.of_exact r25)
    have hr_4 := (((((GuardedRunsLe.of_exact r26).thenDo (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo
      (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)).thenDo r31
    have hr_5 := (((((((r32.thenDo (GuardedRunsLe.of_exact r33)).thenDo (GuardedRunsLe.of_exact r34)).thenDo
      (GuardedRunsLe.of_exact r35)).thenDo (GuardedRunsLe.of_exact r36)).thenDo (GuardedRunsLe.of_exact r37)).thenDo
      (GuardedRunsLe.of_exact r38)).thenDo (GuardedRunsLe.of_exact r39)).thenDo (GuardedRunsLe.of_exact r40)
    have hr_6 := (((((GuardedRunsLe.of_exact r41).thenDo (GuardedRunsLe.of_exact r42)).thenDo (GuardedRunsLe.of_exact r43)).thenDo
      (GuardedRunsLe.of_exact r44)).thenDo r45)
    have hr_7 := ((((r46.thenDo (GuardedRunsLe.of_exact r47)).thenDo (GuardedRunsLe.of_exact r48)).thenDo
      (GuardedRunsLe.of_exact r49)).thenDo (GuardedRunsLe.of_exact r50)).thenDo rf
    exact ⟨sf, ((((((hr_1.thenDo hr_2).thenDo hr_3).thenDo hr_4).thenDo hr_5).thenDo hr_6).thenDo hr_7).mono
      (by unfold FP_L_B at *; omega) (by unfold FP_L_B at *; omega),
      hpcf, hregsf, hmem_step.trans hmemf, hBf⟩

-- =====================================================================
-- 7. `ins_gcd_while` (`1816..1916` → `1917`): Nonnegative 2-Row Euclidean GCD
-- =====================================================================

set_option maxHeartbeats 800000 in
private theorem ins_gcd_while_loop {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {pos m j a0 b0 : Nat}
    (hj1 : 1 ≤ j) (hjm : j < m) (hstop : pos + m ≤ k) (hm26 : m ≤ BKZ_BETA)
    (ha0_lt : a0 < 2 ^ 28) (hb0_lt : b0 < 2 ^ 28)
    (u0 w0 : Fin k → Int) {Au Aw : ℚ} (hAu : 0 ≤ Au) (hAw : 0 ≤ Aw)
    (hu0_sq : ∑ c : Fin k, (u0 c : ℚ) ^ 2 ≤ Au ^ 2)
    (hw0_sq : ∑ c : Fin k, (w0 c : ℚ) ^ 2 ≤ Aw ^ 2)
    (hbound_B : ((max a0 1 : Nat) : ℚ) * Au + ((max b0 1 : Nat) : ℚ) * Aw < (2 : ℚ) ^ (64 * FP_L_B - 1)) :
    ∀ (fuel a b : Nat) (p q r s_c : Int) (Bcur : Fin k → Fin k → Int) (st : State),
      euclidMes a b ≤ fuel →
      a ≤ max a0 b0 → b ≤ max a0 b0 →
      0 ≤ p → p ≤ max a0 1 → 0 ≤ q → q ≤ max b0 1 →
      0 ≤ r → r ≤ max a0 1 → 0 ≤ s_c → s_c ≤ max b0 1 →
      (a : Int) * p + (b : Int) * r = (a0 : Int) →
      (a : Int) * q + (b : Int) * s_c = (b0 : Int) →
      (∀ col : Fin k, Bcur ⟨pos + j - 1, by omega⟩ col = p * u0 col + q * w0 col) →
      (∀ col : Fin k, Bcur ⟨pos + j, by omega⟩ col = r * u0 col + s_c * w0 col) →
      st.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ins_gcd_while) →
      FPRegs bl.lay st →
      rdW st (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos →
      rdW st (bl.bkzBase + OFF_J) = BitVec.ofNat 64 j →
      rdW st (bl.bestCAddr (j - 1)) = BitVec.ofNat 64 a →
      rdW st (bl.bestCAddr j) = BitVec.ofNat 64 b →
      (∀ row col (hr : row < k) (hc : col < k), getS st (bl.lay.bAddr row col) FP_L_B = Bcur ⟨row, hr⟩ ⟨col, hc⟩) →
      ∃ (sf : State) (Bf : Fin k → Fin k → Int) (af : Nat),
        GuardedRunsLe regions st sf (fuel * cyInsWhileIter k + 16) (fuel * cyInsWhileIter k + 16) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ins_gcd_next) ∧
        FPRegs bl.lay sf ∧
        MemExcept st sf (fun addr =>
          InRange addr (bl.lay.slot 0) (bl.lay.slot 0 + 8 * FP_L_B) ∨
          InRange addr bl.lay.bBase bl.lay.btmpBase ∨
          addr = bl.bkzBase + OFF_COL ∨ addr = bl.bkzBase + OFF_QDIV ∨
          addr = bl.bestCAddr (j - 1) ∨ addr = bl.bestCAddr j) ∧
        af ≤ max a0 b0 ∧
        (af = 0 ↔ a0 = 0 ∧ b0 = 0) ∧
        rdW sf (bl.bestCAddr (j - 1)) = BitVec.ofNat 64 af ∧
        (∀ row col (hr : row < k) (hc : col < k), getS sf (bl.lay.bAddr row col) FP_L_B = Bf ⟨row, hr⟩ ⟨col, hc⟩) ∧
        SameRowLat Bf Bcur ∧
        (Matrix.of Bf).det ^ 2 = (Matrix.of Bcur).det ^ 2 ∧
        (∀ t, (t ≤ pos ∨ pos + m ≤ t) → bD (gramMat Bf) t = bD (gramMat Bcur) t) ∧
        (∀ row : Fin k, row.val ≠ pos + j - 1 → row.val ≠ pos + j → Bf row = Bcur row) ∧
        (b = 0 → Bf = Bcur) ∧
        (∀ col : Fin k, (af : Int) * Bf ⟨pos + j - 1, by omega⟩ col = (a0 : Int) * u0 col + (b0 : Int) * w0 col) ∧
        rowSqQ Bf (pos + j) (by omega) ≤ (((max a0 1 : Nat) : ℚ) * Au + ((max b0 1 : Nat) : ℚ) * Aw) ^ 2 := by
  have hk1 := bl.lay.hk1
  have hkN := bl.lay.hkN
  have hbkz_lt : bl.bkzBase + 8 * BKZ_EXTRA_WORDS < 2 ^ 64 := bl.hbkz_lt
  have hpos_lt64 : bl.bkzBase + OFF_POS < 2 ^ 64 := by unfold OFF_POS BKZ_EXTRA_WORDS at *; omega
  have hj_lt64 : bl.bkzBase + OFF_J < 2 ^ 64 := by unfold OFF_J BKZ_EXTRA_WORDS at *; omega
  have hq_lt64 : bl.bkzBase + OFF_QDIV < 2 ^ 64 := by unfold OFF_QDIV BKZ_EXTRA_WORDS at *; omega
  have hbc_jm1_lt64 : bl.bestCAddr (j - 1) < 2 ^ 64 := by unfold BkzLayout.bestCAddr OFF_BEST_C BKZ_BETA BKZ_EXTRA_WORDS at *; omega
  have hbc_j_lt64 : bl.bestCAddr j < 2 ^ 64 := by unfold BkzLayout.bestCAddr OFF_BEST_C BKZ_BETA BKZ_EXTRA_WORDS at *; omega
  have hj_w := bl.hdr_word_ok (w := 7) (by decide)
  have hcol_w := bl.hdr_word_ok (w := 8) (by decide)
  have hq_w := bl.hdr_word_ok (w := 10) (by decide)
  have hbc_j := bl.bestC_word_ok (u := j) (by omega)
  have hbc_jm1 := bl.bestC_word_ok (u := j - 1) (by omega)
  have hjm1_lt : pos + j - 1 < k := by omega
  have hj_lt : pos + j < k := by omega
  have hslot0_lt_b : bl.lay.slot 0 + 8 * FP_L_B ≤ bl.lay.bBase := by
    unfold FPLayout.slot FPLayout.bBase FP_L_B FP_L_W; omega
  have hbtmp_le : bl.lay.btmpBase ≤ bl.bkzBase := by
    unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase; omega
  have hbc_sub8 : bl.bestCAddr j - 8 = bl.bestCAddr (j - 1) := by
    unfold BkzLayout.bestCAddr; omega
  intro fuel
  induction fuel with
  | zero =>
    intro a b p q r s_c Bcur st hmes ha_le hb_le hp0 hp1 hq0 hq1 hr0 hr1 hs0 hs1 heq1 heq2 hu_eq hw_eq
      hpc hregs hpos hj ha_mem hb_mem hB
    have hb0 : b = 0 := by
      by_contra hne
      unfold euclidMes at hmes
      simp only [hne, ↓reduceIte] at hmes
      split_ifs at hmes <;> omega
    -- 1816..1822: b = 0 -> branch to lbl_ins_gcd_next (1917)
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1'⟩ := call_get_bkz_base bl.lay hk1 (idx := 1816)
      (by omega) hpc dec_1816
      (pc_jal_bwd (idx := 1816) (off := 2095668) (target := 1445) (by decide) (by decide) (by omega) (by omega))
      hregs
    have hregs1 := fpRegs_of_get_bkz_base hr1' hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1817) (addr := bl.bkzBase + OFF_J) (by omega) hpc1 dec_1817
      (by rw [hx28_1, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hj_w.toRead.1 hj_w.toRead.2.1 hj_w.toRead.2.2 (by decide)
    have hregs2 := fpRegs_of_ne hr2 not_isSReg_x5 hregs1
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_slli3_nat_ex (regions := regions) (s := s2)
      (idx := 1818) (rd := .x6) (a := j) (by omega) hpc2 dec_1818
      (by rw [hx5_2, rdW_of_mem_eq hm1, hj]) (by unfold BKZ_BETA at hm26; omega) (by decide)
    have hregs3 := fpRegs_of_ne hr3 not_isSReg_x6 hregs2
    obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_addi_nat_ex (regions := regions) (s := s3)
      (idx := 1819) (rd := .x7) (off := OFF_BEST_C) (by omega) hpc3 dec_1819
      ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1)) (by decide) (by decide) (by decide)
    have hregs4 := fpRegs_of_ne hr4 not_isSReg_x7 hregs3
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_add_nat_ex (regions := regions) (s := s4)
      (idx := 1820) (rd := .x7) (by omega) hpc4 dec_1820 hx7_4 ((hr4 .x6 (by decide)).trans hx6_3) (by decide)
    have hregs5 := fpRegs_of_ne hr5 not_isSReg_x7 hregs4
    obtain ⟨s6, r6, hpc6, hm6, hx29_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5)
      (idx := 1821) (addr := bl.bestCAddr j) (by omega) hpc5 dec_1821
      (by rw [hx7_5, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), add_zero]; rfl)
      hbc_j.toRead.1 hbc_j.toRead.2.1 hbc_j.toRead.2.2 (by decide)
    have hregs6 := fpRegs_of_ne hr6 not_isSReg_x29 hregs5
    have hm6_st : s6.mem = st.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
    obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_br_ex (regions := regions) (s := s6)
      (idx := 1822) (target := lbl_ins_gcd_next) (by omega) hpc6 dec_1822
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx29_6, rdW_of_mem_eq (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))), hb_mem, hb0, getReg_x0, hpc6]
        simp only [beq_self_eq_true, ↓reduceIte]
        exact congrArg s6.setPC (pc_branch_fwd (idx := 1822) (off := 380) (target := 1917) (by decide) (by omega)))
    have hm7_st : s7.mem = st.mem := hm7.trans hm6_st
    have ha_iff : a = 0 ↔ a0 = 0 ∧ b0 = 0 := by
      rw [hb0] at heq1 heq2; simp at heq1 heq2
      constructor
      · intro ha0; rw [ha0] at heq1 heq2; simp at heq1 heq2; omega
      · rintro ⟨ha0, hb0'⟩; omega
    have hcomb : ∀ col : Fin k, (a : Int) * Bcur ⟨pos + j - 1, hjm1_lt⟩ col = (a0 : Int) * u0 col + (b0 : Int) * w0 col := by
      intro col; rw [hu_eq col]
      rw [hb0] at heq1 heq2; simp at heq1 heq2
      calc (a : Int) * (p * u0 col + q * w0 col)
          = ((a : Int) * p) * u0 col + ((a : Int) * q) * w0 col := by ring
        _ = (a0 : Int) * u0 col + (b0 : Int) * w0 col := by rw [heq1, heq2]
    have hw_sq : rowSqQ Bcur (pos + j) hj_lt ≤ (((max a0 1 : Nat) : ℚ) * Au + ((max b0 1 : Nat) : ℚ) * Aw) ^ 2 := by
      rw [rowSqQ_eq_sum]
      have h1 := sum_sq_lincomb2 u0 w0 hr0 hs0 hAu hAw hu0_sq hw0_sq
      have h2 : ∑ col : Fin k, (Bcur ⟨pos + j, hj_lt⟩ col : ℚ) ^ 2 =
          ∑ col : Fin k, ((r * u0 col + s_c * w0 col : Int) : ℚ) ^ 2 :=
        Finset.sum_congr rfl fun col _ => by rw [hw_eq col]
      rw [h2]
      refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
      have hrQ : (r : ℚ) ≤ ((max a0 1 : Nat) : ℚ) := by exact_mod_cast hr1
      have hsQ : (s_c : ℚ) ≤ ((max b0 1 : Nat) : ℚ) := by exact_mod_cast hs1
      have := mul_le_mul_of_nonneg_right hrQ hAu
      have := mul_le_mul_of_nonneg_right hsQ hAw
      linarith
    have hrun := (((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)
    exact ⟨s7, Bcur, a, hrun.mono (by omega) (by omega), hpc7, FPRegs.of_sregs (fun r _ => hr7 r) hregs6,
      MemExcept.of_mem_eq hm7_st _, ha_le, ha_iff, by rw [rdW_of_mem_eq hm7_st, ha_mem],
      fun row col hr hc => by rw [getS_of_mem_eq hm7_st, hB row col hr hc],
      sameRowLat_refl Bcur, rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, hcomb, hw_sq⟩
  | succ fuel ih =>
    intro a b p q r s_c Bcur st hmes ha_le hb_le hp0 hp1 hq0 hq1 hr0 hr1 hs0 hs1 heq1 heq2 hu_eq hw_eq
      hpc hregs hpos hj ha_mem hb_mem hB
    -- 1816..1821: load b = best_c[j]
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1'⟩ := call_get_bkz_base bl.lay hk1 (idx := 1816)
      (by omega) hpc dec_1816
      (pc_jal_bwd (idx := 1816) (off := 2095668) (target := 1445) (by decide) (by decide) (by omega) (by omega))
      hregs
    have hregs1 := fpRegs_of_get_bkz_base hr1' hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1817) (addr := bl.bkzBase + OFF_J) (by omega) hpc1 dec_1817
      (by rw [hx28_1, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hj_w.toRead.1 hj_w.toRead.2.1 hj_w.toRead.2.2 (by decide)
    have hregs2 := fpRegs_of_ne hr2 not_isSReg_x5 hregs1
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_slli3_nat_ex (regions := regions) (s := s2)
      (idx := 1818) (rd := .x6) (a := j) (by omega) hpc2 dec_1818
      (by rw [hx5_2, rdW_of_mem_eq hm1, hj]) (by unfold BKZ_BETA at hm26; omega) (by decide)
    have hregs3 := fpRegs_of_ne hr3 not_isSReg_x6 hregs2
    obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_addi_nat_ex (regions := regions) (s := s3)
      (idx := 1819) (rd := .x7) (off := OFF_BEST_C) (by omega) hpc3 dec_1819
      ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1)) (by decide) (by decide) (by decide)
    have hregs4 := fpRegs_of_ne hr4 not_isSReg_x7 hregs3
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_add_nat_ex (regions := regions) (s := s4)
      (idx := 1820) (rd := .x7) (by omega) hpc4 dec_1820 hx7_4 ((hr4 .x6 (by decide)).trans hx6_3) (by decide)
    have hregs5 := fpRegs_of_ne hr5 not_isSReg_x7 hregs4
    obtain ⟨s6, r6, hpc6, hm6, hx29_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5)
      (idx := 1821) (addr := bl.bestCAddr j) (by omega) hpc5 dec_1821
      (by rw [hx7_5, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), add_zero]; rfl)
      hbc_j.toRead.1 hbc_j.toRead.2.1 hbc_j.toRead.2.2 (by decide)
    have hregs6 := fpRegs_of_ne hr6 not_isSReg_x29 hregs5
    have hm6_st : s6.mem = st.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
    have hx29_6v : s6.getReg .x29 = BitVec.ofNat 64 b := by
      rw [hx29_6, rdW_of_mem_eq (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))), hb_mem]
    have hx7_6 : s6.getReg .x7 = BitVec.ofNat 64 (bl.bestCAddr j) := (hr6 .x7 (by decide)).trans hx7_5
    have hx28_6 : s6.getReg .x28 = BitVec.ofNat 64 bl.bkzBase :=
      (hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans
        ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1))))
    have hr_16 := ((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)
    by_cases hb0 : b = 0
    · -- Exit immediately at 1822
      obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_br_ex (regions := regions) (s := s6)
        (idx := 1822) (target := lbl_ins_gcd_next) (by omega) hpc6 dec_1822
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by
          dsimp only [execInstrBr]
          rw [hx29_6v, hb0, getReg_x0, hpc6]
          simp only [beq_self_eq_true, ↓reduceIte]
          exact congrArg s6.setPC (pc_branch_fwd (idx := 1822) (off := 380) (target := 1917) (by decide) (by omega)))
      have hm7_st : s7.mem = st.mem := hm7.trans hm6_st
      have ha_iff : a = 0 ↔ a0 = 0 ∧ b0 = 0 := by
        rw [hb0] at heq1 heq2
        constructor
        · intro ha0; rw [ha0] at heq1 heq2; simp at heq1 heq2; omega
        · rintro ⟨ha0, hb0'⟩; omega
      have hcomb : ∀ col : Fin k, (a : Int) * Bcur ⟨pos + j - 1, hjm1_lt⟩ col = (a0 : Int) * u0 col + (b0 : Int) * w0 col := by
        intro col; rw [hu_eq col]
        rw [hb0] at heq1 heq2; simp at heq1 heq2
        calc (a : Int) * (p * u0 col + q * w0 col)
            = ((a : Int) * p) * u0 col + ((a : Int) * q) * w0 col := by ring
          _ = (a0 : Int) * u0 col + (b0 : Int) * w0 col := by rw [heq1, heq2]
      have hw_sq : rowSqQ Bcur (pos + j) hj_lt ≤ (((max a0 1 : Nat) : ℚ) * Au + ((max b0 1 : Nat) : ℚ) * Aw) ^ 2 := by
        rw [rowSqQ_eq_sum]
        have h1 := sum_sq_lincomb2 u0 w0 hr0 hs0 hAu hAw hu0_sq hw0_sq
        have h2 : ∑ col : Fin k, (Bcur ⟨pos + j, hj_lt⟩ col : ℚ) ^ 2 =
            ∑ col : Fin k, ((r * u0 col + s_c * w0 col : Int) : ℚ) ^ 2 :=
          Finset.sum_congr rfl fun col _ => by rw [hw_eq col]
        rw [h2]
        refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
        have hrQ : (r : ℚ) ≤ ((max a0 1 : Nat) : ℚ) := by exact_mod_cast hr1
        have hsQ : (s_c : ℚ) ≤ ((max b0 1 : Nat) : ℚ) := by exact_mod_cast hs1
        have := mul_le_mul_of_nonneg_right hrQ hAu
        have := mul_le_mul_of_nonneg_right hsQ hAw
        linarith
      exact ⟨s7, Bcur, a, (hr_16.thenDo (GuardedRunsLe.of_exact r7)).mono (by omega) (by omega),
        hpc7, FPRegs.of_sregs (fun r _ => hr7 r) hregs6, MemExcept.of_mem_eq hm7_st _,
        ha_le, ha_iff, by rw [rdW_of_mem_eq hm7_st, ha_mem],
        fun row col hr hc => by rw [getS_of_mem_eq hm7_st, hB row col hr hc],
        sameRowLat_refl Bcur, rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, hcomb, hw_sq⟩
    · -- b ≠ 0: 1822 not taken; 1823: LD x30, -8(x7) -> a
      have hb_pos : 0 < b := by omega
      have hb_ne0 : (BitVec.ofNat 64 b == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro heq
        have := congrArg BitVec.toNat heq; rw [bv64_toNat_eq (by omega)] at this; simp at this; omega
      obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_br_ex (regions := regions) (s := s6)
        (idx := 1822) (target := 1823) (by omega) hpc6 dec_1822
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx29_6v, getReg_x0, hb_ne0, hpc6, pc_add4]; rfl)
      have hregs7 := FPRegs.of_sregs (fun r _ => hr7 r) hregs6
      have haddr_jm1 : s7.getReg .x7 + signExtend12 (4088 : BitVec 12) = BitVec.ofNat 64 (bl.bestCAddr (j - 1)) := by
        rw [hr7 .x7, hx7_6, bv64_add_sext12_neg8 (by unfold BkzLayout.bestCAddr OFF_BEST_C; omega)
            (by unfold BkzLayout.bestCAddr OFF_BEST_C BKZ_BETA BKZ_EXTRA_WORDS at *; omega), hbc_sub8]
      obtain ⟨s8, r8, hpc8, hm8, hx30_8, hr8⟩ := step_ld_ex (regions := regions) (s := s7)
        (idx := 1823) (addr := bl.bestCAddr (j - 1)) (by omega) hpc7 dec_1823 haddr_jm1
        hbc_jm1.toRead.1 hbc_jm1.toRead.2.1 hbc_jm1.toRead.2.2 (by decide)
      have hregs8 := fpRegs_of_ne hr8 not_isSReg_x30 hregs7
      have hm8_st : s8.mem = st.mem := hm8.trans (hm7.trans hm6_st)
      have hx30_8v : s8.getReg .x30 = BitVec.ofNat 64 a := by rw [hx30_8, rdW_of_mem_eq (hm7.trans hm6_st), ha_mem]
      have hx29_8v : s8.getReg .x29 = BitVec.ofNat 64 b := (hr8 .x29 (by decide)).trans ((hr7 .x29).trans hx29_6v)
      have hx7_8 : s8.getReg .x7 = BitVec.ofNat 64 (bl.bestCAddr j) := (hr8 .x7 (by decide)).trans ((hr7 .x7).trans hx7_6)
      have hx28_8 : s8.getReg .x28 = BitVec.ofNat 64 bl.bkzBase := (hr8 .x28 (by decide)).trans ((hr7 .x28).trans hx28_6)
      -- Helper for swap path (`1867..1916`) when `a = 0 ∨ b < a`
      by_cases hswap : a = 0 ∨ b < a
      · -- Jump to 1867 (`lbl_ins_swap`) via 1824 (if a = 0) or 1825 (if b < a)
        have hto_swap : ∃ ss : State, GuardedRunsLe regions s8 ss 2 2 ∧
            ss.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ins_swap) ∧
            ss.mem = st.mem ∧ FPRegs bl.lay ss ∧
            ss.getReg .x7 = BitVec.ofNat 64 (bl.bestCAddr j) ∧
            ss.getReg .x28 = BitVec.ofNat 64 bl.bkzBase ∧
            ss.getReg .x29 = BitVec.ofNat 64 b ∧
            ss.getReg .x30 = BitVec.ofNat 64 a := by
          by_cases ha0 : a = 0
          · obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_br_ex (regions := regions) (s := s8)
              (idx := 1824) (target := lbl_ins_swap) (by omega) hpc8 dec_1824
              rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
              (by
                dsimp only [execInstrBr]; rw [hx30_8v, ha0, getReg_x0, hpc8]
                simp only [beq_self_eq_true, ↓reduceIte]
                exact congrArg s8.setPC (pc_branch_fwd (idx := 1824) (off := 172) (target := 1867) (by decide) (by omega)))
            exact ⟨s9, (GuardedRunsLe.of_exact r9).mono (by omega) (by omega), hpc9, hm9.trans hm8_st,
              FPRegs.of_sregs (fun r _ => hr9 r) hregs8, (hr9 .x7).trans hx7_8, (hr9 .x28).trans hx28_8,
              (hr9 .x29).trans hx29_8v, (hr9 .x30).trans hx30_8v⟩
          · have hba : b < a := hswap.resolve_left ha0
            have ha_ne0 : (BitVec.ofNat 64 a == 0#64) = false := by
              rw [beq_eq_false_iff_ne]; intro heq
              have := congrArg BitVec.toNat heq; rw [bv64_toNat_eq (by omega)] at this; simp at this; omega
            obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_br_ex (regions := regions) (s := s8)
              (idx := 1824) (target := 1825) (by omega) hpc8 dec_1824
              rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
              (by dsimp only [execInstrBr]; rw [hx30_8v, getReg_x0, ha_ne0, hpc8, pc_add4]; rfl)
            have hregs9 := FPRegs.of_sregs (fun r _ => hr9 r) hregs8
            obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_br_ex (regions := regions) (s := s9)
              (idx := 1825) (target := lbl_ins_swap) (by omega) hpc9 dec_1825
              rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
              (by
                dsimp only [execInstrBr]
                rw [(hr9 .x29).trans hx29_8v, (hr9 .x30).trans hx30_8v,
                    ← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast,
                    bv64_slt_ofInt (by omega) (by omega) (by omega) (by omega),
                    decide_eq_true (by exact_mod_cast hba), hpc9]
                simp only [↓reduceIte]
                exact congrArg s9.setPC (pc_branch_fwd (idx := 1825) (off := 168) (target := 1867) (by decide) (by omega)))
            exact ⟨s10, ((GuardedRunsLe.of_exact r9).thenDo (GuardedRunsLe.of_exact r10)).mono (by omega) (by omega),
              hpc10, hm10.trans (hm9.trans hm8_st), FPRegs.of_sregs (fun r _ => hr10 r) hregs9,
              (hr10 .x7).trans ((hr9 .x7).trans hx7_8), (hr10 .x28).trans ((hr9 .x28).trans hx28_8),
              (hr10 .x29).trans ((hr9 .x29).trans hx29_8v), (hr10 .x30).trans ((hr9 .x30).trans hx30_8v)⟩
        obtain ⟨ss, rss, hpcss, hmss, hregss, hx7_s, hx28_s, hx29_s, hx30_s⟩ := hto_swap
        -- 1867..1869: swap best_c[j-1], best_c[j]; OFF_COL := 0
        obtain ⟨s11, r11, hpc11, hwr11, hfr11, hr11⟩ := step_sd_ex (regions := regions) (s := ss)
          (idx := 1867) (addr := bl.bestCAddr j) (by omega) hpcss dec_1867
          (by rw [hx7_s, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), add_zero])
          hbc_j.1 hbc_j.2.1 hbc_j.2.2
        have hregs11 := FPRegs.of_sregs (fun r _ => hr11 r) hregss
        obtain ⟨s12, r12, hpc12, hwr12, hfr12, hr12⟩ := step_sd_ex (regions := regions) (s := s11)
          (idx := 1868) (addr := bl.bestCAddr (j - 1)) (by omega) hpc11 dec_1868
          (by rw [(hr11 .x7).trans hx7_s, bv64_add_sext12_neg8 (by unfold BkzLayout.bestCAddr OFF_BEST_C; omega)
                  (by unfold BkzLayout.bestCAddr OFF_BEST_C BKZ_BETA BKZ_EXTRA_WORDS at *; omega), hbc_sub8])
          hbc_jm1.1 hbc_jm1.2.1 hbc_jm1.2.2
        have hregs12 := FPRegs.of_sregs (fun r _ => hr12 r) hregs11
        obtain ⟨s13, r13, hpc13, hwr13, hfr13, hr13⟩ := step_sd_ex (regions := regions) (s := s12)
          (idx := 1869) (addr := bl.bkzBase + OFF_COL) (by omega) hpc12 dec_1869
          (by rw [(hr12 .x28).trans ((hr11 .x28).trans hx28_s),
                  show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
          hcol_w.1 hcol_w.2.1 hcol_w.2.2
        have hregs13 := FPRegs.of_sregs (fun r _ => hr13 r) hregs12
        have hmem13_st : MemExcept st s13 (fun addr =>
            addr = bl.bestCAddr j ∨ addr = bl.bestCAddr (j - 1) ∨ addr = bl.bkzBase + OFF_COL) :=
          (((MemExcept.of_mem_eq hmss _).trans (fun addr ha hn => hfr11 addr ha (fun heq => hn (Or.inl heq)))).trans
            (fun addr ha hn => hfr12 addr ha (fun heq => hn (Or.inr (Or.inl heq))))).trans
            (fun addr ha hn => hfr13 addr ha (fun heq => hn (Or.inr (Or.inr heq))))
        -- Run ins_swap_col_loop
        obtain ⟨s14, r14, hpc14, hregs14, hmem14, hB14⟩ := ins_swap_col_loop bl hj1 hj_lt Bcur k 0 s13
          (by omega) hpc13 hregs13
          (by rw [hmem13_st _ (by unfold OFF_POS BKZ_EXTRA_WORDS at *; omega) (by unfold BkzLayout.bestCAddr OFF_POS OFF_BEST_C OFF_COL; omega), hpos])
          (by rw [hmem13_st _ (by unfold OFF_J BKZ_EXTRA_WORDS at *; omega) (by unfold BkzLayout.bestCAddr OFF_J OFF_BEST_C OFF_COL; omega), hj])
          (by rw [hwr13, getReg_x0])
          (fun row col hr hc => by
            have hok := bl.lay.bAddr_ok hr hc
            have hbr := bAddr_in_bRange bl.lay hr hc
            rw [hmem13_st.getS_eq hok.lt_pow64 (fun w hw h => by
                  rcases h with h | h | h
                  · unfold BkzLayout.bestCAddr OFF_BEST_C at h; omega
                  · unfold BkzLayout.bestCAddr OFF_BEST_C at h; omega
                  · unfold OFF_COL at h; omega),
                hB row col hr hc]; simp)
        let Bnext := rowSwap Bcur ⟨pos + j - 1, hjm1_lt⟩ ⟨pos + j, hj_lt⟩
        have hmes_lt : euclidMes b a ≤ fuel := by
          unfold euclidMes at hmes ⊢
          rcases hswap with ha0 | hba
          · simp only [ha0, hb0, ↓reduceIte] at hmes ⊢; omega
          · have ha_ne : a ≠ 0 := by omega
            have hnotlt : ¬(a < b) := by omega
            simp only [hb0, ha_ne, hba, hnotlt, ↓reduceIte] at hmes ⊢; omega
        have hmem14_st : MemExcept st s14 (fun addr =>
            InRange addr (bl.lay.slot 0) (bl.lay.slot 0 + 8 * FP_L_B) ∨
            InRange addr bl.lay.bBase bl.lay.btmpBase ∨
            addr = bl.bkzBase + OFF_COL ∨ addr = bl.bkzBase + OFF_QDIV ∨
            addr = bl.bestCAddr (j - 1) ∨ addr = bl.bestCAddr j) :=
          (hmem13_st.mono fun addr h => by rcases h with h|h|h <;> simp [h]).trans
            (hmem14.mono fun addr h => by rcases h with h|h|h <;> simp [h])
        have hbc_j_14 : rdW s14 (bl.bestCAddr j) = BitVec.ofNat 64 a := by
          rw [hmem14 _ (by unfold BkzLayout.bestCAddr OFF_BEST_C BKZ_BETA BKZ_EXTRA_WORDS at *; omega)
              (by simp only [InRange, BkzLayout.bestCAddr, OFF_BEST_C, OFF_COL]; have : bl.lay.bBase ≤ bl.lay.btmpBase := (by unfold FPLayout.btmpBase; omega); omega),
              hfr13 _ (by unfold BkzLayout.bestCAddr OFF_BEST_C BKZ_BETA BKZ_EXTRA_WORDS at *; omega)
              (by unfold BkzLayout.bestCAddr OFF_BEST_C OFF_COL; omega),
              hfr12 _ (by unfold BkzLayout.bestCAddr OFF_BEST_C BKZ_BETA BKZ_EXTRA_WORDS at *; omega)
              (by unfold BkzLayout.bestCAddr; omega),
              hwr11, hx30_s]
        have hbc_jm1_14 : rdW s14 (bl.bestCAddr (j - 1)) = BitVec.ofNat 64 b := by
          rw [hmem14 _ (by unfold BkzLayout.bestCAddr OFF_BEST_C BKZ_BETA BKZ_EXTRA_WORDS at *; omega)
              (by simp only [InRange, BkzLayout.bestCAddr, OFF_BEST_C, OFF_COL]; have : bl.lay.bBase ≤ bl.lay.btmpBase := (by unfold FPLayout.btmpBase; omega); omega),
              hfr13 _ (by unfold BkzLayout.bestCAddr OFF_BEST_C BKZ_BETA BKZ_EXTRA_WORDS at *; omega)
              (by unfold BkzLayout.bestCAddr OFF_BEST_C OFF_COL; omega),
              hwr12, hr11 .x29, hx29_s]
        obtain ⟨sf, Bf, af, rf, hpcf, hregsf, hmemf, haf_le, haf_iff, hbc_f, hBf, hlatf, hdetf, hbDf, houtf, _, hcombf, hsqf⟩ :=
          ih b a r s_c p q Bnext s14 hmes_lt hb_le ha_le hr0 hr1 hs0 hs1 hp0 hp1 hq0 hq1
            (by linarith) (by linarith)
            (fun col => by dsimp only [Bnext]; unfold rowSwap; simp [Equiv.swap_apply_left, hw_eq col])
            (fun col => by dsimp only [Bnext]; unfold rowSwap; simp [Equiv.swap_apply_right, hu_eq col])
            hpc14 hregs14
            (by rw [hmem14_st _ (by unfold OFF_POS BKZ_EXTRA_WORDS at *; omega)
                    (by simp only [InRange, BkzLayout.bestCAddr, OFF_POS, OFF_COL, OFF_QDIV, OFF_BEST_C]; have : bl.lay.bBase ≤ bl.lay.btmpBase := (by unfold FPLayout.btmpBase; omega); omega), hpos])
            (by rw [hmem14_st _ (by unfold OFF_J BKZ_EXTRA_WORDS at *; omega)
                    (by simp only [InRange, BkzLayout.bestCAddr, OFF_J, OFF_COL, OFF_QDIV, OFF_BEST_C]; have : bl.lay.bBase ≤ bl.lay.btmpBase := (by unfold FPLayout.btmpBase; omega); omega), hj])
            hbc_jm1_14 hbc_j_14 hB14
        have hrun := ((((((hr_16.thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo rss).thenDo
          ((GuardedRunsLe.of_exact r11).thenDo (GuardedRunsLe.of_exact r12))).thenDo (GuardedRunsLe.of_exact r13)).thenDo r14).thenDo rf
        refine ⟨sf, Bf, af, hrun.mono (by rw [Nat.add_mul, one_mul]; unfold cyInsWhileIter; omega) (by rw [Nat.add_mul, one_mul]; unfold cyInsWhileIter; omega),
          hpcf, hregsf, hmem14_st.trans hmemf, haf_le, haf_iff, hbc_f, hBf,
          sameRowLat_trans hlatf (by have hs := sameRowLat_rowSwap Bcur ⟨pos + j - 1, hjm1_lt⟩ ⟨pos + j, hj_lt⟩; exact ⟨hs.2, hs.1⟩),
          by rw [hdetf]; exact det_sq_rowSwap Bcur _ _,
          fun t ht => by
            rw [hbDf t ht]
            exact bD_rowSwap_outside Bcur (i := ⟨pos + j - 1, hjm1_lt⟩) (j := ⟨pos + j, hj_lt⟩)
              (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) ht,
          fun row h1 h2 => by
            rw [houtf row h1 h2]
            funext col; dsimp only [Bnext]; unfold rowSwap
            have hne1 : row ≠ ⟨pos + j - 1, hjm1_lt⟩ := fun h => h1 (congrArg Fin.val h)
            have hne2 : row ≠ ⟨pos + j, hj_lt⟩ := fun h => h2 (congrArg Fin.val h)
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2],
          fun h => absurd h hb0,
          hcombf, hsqf⟩
      · -- Add path: a ≥ 1 and a ≤ b (`1824..1866`)
        have ha_pos : 0 < a := by omega
        have hab : a ≤ b := by omega
        have ha_ne0 : (BitVec.ofNat 64 a == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro heq
          have := congrArg BitVec.toNat heq; rw [bv64_toNat_eq (by omega)] at this; simp at this; omega
        -- 1824: BEQ x30, x0 (not taken)
        obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_br_ex (regions := regions) (s := s8)
          (idx := 1824) (target := 1825) (by omega) hpc8 dec_1824
          rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [hx30_8v, getReg_x0, ha_ne0, hpc8, pc_add4]; rfl)
        have hregs9 := FPRegs.of_sregs (fun r _ => hr9 r) hregs8
        -- 1825: BLT x29, x30 (not taken since a ≤ b)
        obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_br_ex (regions := regions) (s := s9)
          (idx := 1825) (target := 1826) (by omega) hpc9 dec_1825
          rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by
            dsimp only [execInstrBr]
            rw [(hr9 .x29).trans hx29_8v, (hr9 .x30).trans hx30_8v,
                ← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast,
                bv64_slt_ofInt (by omega) (by omega) (by omega) (by omega),
                decide_eq_false (by omega), hpc9, pc_add4]
            rfl)
        have hregs10 := FPRegs.of_sregs (fun r _ => hr10 r) hregs9
        -- 1826: DIV x6, x29, x30 -> q_div = b / a (4 cycles)
        obtain ⟨s11, r11, hpc11, hm11, hx6_11, hr11⟩ := step_div_nonneg_ex (regions := regions) (s := s10)
          (idx := 1826) (a := b) (b := a) (by omega) hpc10 dec_1826 (by decide)
          ((hr10 .x29).trans ((hr9 .x29).trans hx29_8v))
          ((hr10 .x30).trans ((hr9 .x30).trans hx30_8v))
          (by omega) ha_pos (by omega)
        have hregs11 := fpRegs_of_ne hr11 not_isSReg_x6 hregs10
        have hx28_11 : s11.getReg .x28 = BitVec.ofNat 64 bl.bkzBase :=
          (hr11 .x28 (by decide)).trans ((hr10 .x28).trans ((hr9 .x28).trans hx28_8))
        have hx7_11 : s11.getReg .x7 = BitVec.ofNat 64 (bl.bestCAddr j) :=
          (hr11 .x7 (by decide)).trans ((hr10 .x7).trans ((hr9 .x7).trans hx7_8))
        have hx30_11 : s11.getReg .x30 = BitVec.ofNat 64 a :=
          (hr11 .x30 (by decide)).trans ((hr10 .x30).trans ((hr9 .x30).trans hx30_8v))
        have hx29_11 : s11.getReg .x29 = BitVec.ofNat 64 b :=
          (hr11 .x29 (by decide)).trans ((hr10 .x29).trans ((hr9 .x29).trans hx29_8v))
        -- 1827: SD x28, x6, 80 (OFF_QDIV := q_div)
        obtain ⟨s12, r12, hpc12, hwr12, hfr12, hr12⟩ := step_sd_ex (regions := regions) (s := s11)
          (idx := 1827) (addr := bl.bkzBase + OFF_QDIV) (by omega) hpc11 dec_1827
          (by rw [hx28_11, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
          hq_w.1 hq_w.2.1 hq_w.2.2
        have hregs12 := FPRegs.of_sregs (fun r _ => hr12 r) hregs11
        -- 1828: MUL x5, x6, x30 -> (b / a) * a (2 cycles)
        obtain ⟨s13, r13, hpc13, hm13, hx5_13, hr13⟩ := step_mul_nat_ex (regions := regions) (s := s12)
          (idx := 1828) (rd := .x5) (by omega) hpc12 dec_1828
          ((hr12 .x6).trans hx6_11) ((hr12 .x30).trans hx30_11) (by decide)
        have hregs13 := fpRegs_of_ne hr13 not_isSReg_x5 hregs12
        -- 1829: SUB x29, x29, x5 -> b - (b / a) * a = b % a
        have hmul_le : b / a * a ≤ b := Nat.div_mul_le_self b a
        obtain ⟨s14, r14, hpc14, hm14, hx29_14, hr14⟩ := step_sub_nat_ex (regions := regions) (s := s13)
          (idx := 1829) (rd := .x29) (a := b) (b := b / a * a) (by omega) hpc13 dec_1829
          ((hr13 .x29 (by decide)).trans ((hr12 .x29).trans hx29_11)) hx5_13 hmul_le (by omega) (by decide)
        have hregs14 := fpRegs_of_ne hr14 not_isSReg_x29 hregs13
        have hb_mod_eq : b - b / a * a = b % a := by
          have := Nat.div_add_mod b a; rw [mul_comm] at this; omega
        -- 1830: SD x7, x29, 0 (best_c[j] := b % a)
        obtain ⟨s15, r15, hpc15, hwr15, hfr15, hr15⟩ := step_sd_ex (regions := regions) (s := s14)
          (idx := 1830) (addr := bl.bestCAddr j) (by omega) hpc14 dec_1830
          (by rw [(hr14 .x7 (by decide)).trans ((hr13 .x7 (by decide)).trans ((hr12 .x7).trans hx7_11)),
                  show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), add_zero])
          hbc_j.1 hbc_j.2.1 hbc_j.2.2
        have hregs15 := FPRegs.of_sregs (fun r _ => hr15 r) hregs14
        -- 1831: SD x28, x0, 64 (OFF_COL := 0)
        obtain ⟨s16, r16, hpc16, hwr16, hfr16, hr16⟩ := step_sd_ex (regions := regions) (s := s15)
          (idx := 1831) (addr := bl.bkzBase + OFF_COL) (by omega) hpc15 dec_1831
          (by rw [(hr15 .x28).trans ((hr14 .x28 (by decide)).trans ((hr13 .x28 (by decide)).trans ((hr12 .x28).trans hx28_11))),
                  show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
          hcol_w.1 hcol_w.2.1 hcol_w.2.2
        have hregs16 := FPRegs.of_sregs (fun r _ => hr16 r) hregs15
        have hmem16_st : MemExcept st s16 (fun addr =>
            addr = bl.bkzBase + OFF_QDIV ∨ addr = bl.bestCAddr j ∨ addr = bl.bkzBase + OFF_COL) :=
          (((((MemExcept.of_mem_eq (hm11.trans (hm10.trans (hm9.trans hm8_st))) _).trans
            (fun addr ha hn => hfr12 addr ha (fun heq => hn (Or.inl heq)))).trans
            (MemExcept.of_mem_eq (hm14.trans hm13) _)).trans
            (fun addr ha hn => hfr15 addr ha (fun heq => hn (Or.inr (Or.inl heq))))).trans
            (fun addr ha hn => hfr16 addr ha (fun heq => hn (Or.inr (Or.inr heq)))))
        -- Compute updated nonnegative coefficients (p', q') = (p + q_div * r, q + q_div * s_c)
        let qd : Nat := b / a
        let p' : Int := p + (qd : Int) * r
        let q' : Int := q + (qd : Int) * s_c
        have hp'0 : 0 ≤ p' := by dsimp only [p']; positivity
        have hq'0 : 0 ≤ q' := by dsimp only [q']; positivity
        have hdiv_z : (b : Int) = (qd : Int) * (a : Int) + ((b % a : Nat) : Int) := by
          have := Nat.div_add_mod b a; rw [mul_comm] at this; dsimp only [qd]; omega
        have heq1' : (a : Int) * p' + ((b % a : Nat) : Int) * r = (a0 : Int) := by
          dsimp only [p']
          calc (a : Int) * (p + (qd : Int) * r) + ((b % a : Nat) : Int) * r
              = (a : Int) * p + ((qd : Int) * (a : Int) + ((b % a : Nat) : Int)) * r := by ring
            _ = (a : Int) * p + (b : Int) * r := by rw [← hdiv_z]
            _ = (a0 : Int) := heq1
        have heq2' : (a : Int) * q' + ((b % a : Nat) : Int) * s_c = (b0 : Int) := by
          dsimp only [q']
          calc (a : Int) * (q + (qd : Int) * s_c) + ((b % a : Nat) : Int) * s_c
              = (a : Int) * q + ((qd : Int) * (a : Int) + ((b % a : Nat) : Int)) * s_c := by ring
            _ = (a : Int) * q + (b : Int) * s_c := by rw [← hdiv_z]
            _ = (b0 : Int) := heq2
        have heuc := euclid2_nonneg_bounds (by positivity : (0 : Int) ≤ a) (by positivity : (0 : Int) ≤ (b % a : Nat))
          hp'0 hq'0 hr0 hs0 heq1' heq2'
        have hp'1 : p' ≤ max a0 1 := by
          clear hbound_B
          have h1 := (heuc.1 (by omega)).1
          have h2 : (a0 : Int) ≤ ((max a0 1 : Nat) : Int) := by exact_mod_cast le_max_left a0 1
          omega
        have hq'1 : q' ≤ max b0 1 := by
          clear hbound_B
          have h1 := (heuc.1 (by omega)).2
          have h2 : (b0 : Int) ≤ ((max b0 1 : Nat) : Int) := by exact_mod_cast le_max_left b0 1
          omega
        -- Bound intermediate qd * Bcur[pos+j] and updated Bcur[pos+j-1] + qd * Bcur[pos+j]
        have hfit_mul : ∀ col : Fin k,
            -(2 ^ (64 * FP_L_B - 1) : Int) ≤ Bcur ⟨pos + j, hj_lt⟩ col * (qd : Int) ∧
            Bcur ⟨pos + j, hj_lt⟩ col * (qd : Int) < 2 ^ (64 * FP_L_B - 1) := by
          intro col
          have hqr_le : (qd : Int) * r ≤ max a0 1 := by dsimp only [p'] at hp'1; linarith
          have hqs_le : (qd : Int) * s_c ≤ max b0 1 := by dsimp only [q'] at hq'1; linarith
          have h1 := sum_sq_lincomb2 u0 w0 (by positivity : 0 ≤ (qd : Int) * r) (by positivity : 0 ≤ (qd : Int) * s_c)
            hAu hAw hu0_sq hw0_sq
          have hval : Bcur ⟨pos + j, hj_lt⟩ col * (qd : Int) = ((qd : Int) * r) * u0 col + ((qd : Int) * s_c) * w0 col := by
            rw [hw_eq col]; ring
          set Mmul : ℚ := (((qd : Int) * r : Int) : ℚ) * Au + (((qd : Int) * s_c : Int) : ℚ) * Aw
          have hMmul_nn : 0 ≤ Mmul := by dsimp only [Mmul]; positivity
          have hterm : ((Bcur ⟨pos + j, hj_lt⟩ col * (qd : Int) : Int) : ℚ) ^ 2 ≤ Mmul ^ 2 := by
            have hsq_eq : ((Bcur ⟨pos + j, hj_lt⟩ col * (qd : Int) : Int) : ℚ) ^ 2 =
                ((((qd : Int) * r) * u0 col + ((qd : Int) * s_c) * w0 col : Int) : ℚ) ^ 2 := by rw [hval]
            rw [hsq_eq]
            exact (Finset.single_le_sum (f := fun c : Fin k => ((((qd : Int) * r) * u0 c + ((qd : Int) * s_c) * w0 c : Int) : ℚ) ^ 2)
              (fun c _ => sq_nonneg _) (Finset.mem_univ col)).trans h1
          have hlin : Mmul < (2 : ℚ) ^ (64 * FP_L_B - 1) := by
            have hA : (((qd : Int) * r : Int) : ℚ) ≤ ((max a0 1 : Nat) : ℚ) := by exact_mod_cast hqr_le
            have hB' : (((qd : Int) * s_c : Int) : ℚ) ≤ ((max b0 1 : Nat) : ℚ) := by exact_mod_cast hqs_le
            have hmA := mul_le_mul_of_nonneg_right hA hAu
            have hmB := mul_le_mul_of_nonneg_right hB' hAw
            exact (add_le_add hmA hmB).trans_lt hbound_B
          have habs_le : |(Bcur ⟨pos + j, hj_lt⟩ col * (qd : Int) : ℚ)| ≤ Mmul := by
            have hsq : |(Bcur ⟨pos + j, hj_lt⟩ col * (qd : Int) : ℚ)| ^ 2 ≤ Mmul ^ 2 := by
              rw [sq_abs]; exact_mod_cast hterm
            exact abs_le_of_sq_le_sq hMmul_nn hsq
          have habsQ : |(Bcur ⟨pos + j, hj_lt⟩ col * (qd : Int) : ℚ)| < (2 : ℚ) ^ (64 * FP_L_B - 1) :=
            habs_le.trans_lt hlin
          have habsI : |Bcur ⟨pos + j, hj_lt⟩ col * (qd : Int)| < (2 : Int) ^ (64 * FP_L_B - 1) := by
            exact_mod_cast habsQ
          exact ⟨(abs_lt.mp habsI).1.le, (abs_lt.mp habsI).2⟩
        have hfit_add : ∀ col : Fin k,
            -(2 ^ (64 * FP_L_B - 1) : Int) ≤ Bcur ⟨pos + j - 1, hjm1_lt⟩ col + Bcur ⟨pos + j, hj_lt⟩ col * (qd : Int) ∧
            Bcur ⟨pos + j - 1, hjm1_lt⟩ col + Bcur ⟨pos + j, hj_lt⟩ col * (qd : Int) < 2 ^ (64 * FP_L_B - 1) := by
          intro col
          have h1 := sum_sq_lincomb2 u0 w0 hp'0 hq'0 hAu hAw hu0_sq hw0_sq
          have hval : Bcur ⟨pos + j - 1, hjm1_lt⟩ col + Bcur ⟨pos + j, hj_lt⟩ col * (qd : Int) = p' * u0 col + q' * w0 col := by
            rw [hu_eq col, hw_eq col]; dsimp only [p', q']; ring
          set Madd : ℚ := (p' : ℚ) * Au + (q' : ℚ) * Aw
          have hMadd_nn : 0 ≤ Madd := by dsimp only [Madd]; positivity
          have hterm : ((Bcur ⟨pos + j - 1, hjm1_lt⟩ col + Bcur ⟨pos + j, hj_lt⟩ col * (qd : Int) : Int) : ℚ) ^ 2 ≤ Madd ^ 2 := by
            have hsq_eq : ((Bcur ⟨pos + j - 1, hjm1_lt⟩ col + Bcur ⟨pos + j, hj_lt⟩ col * (qd : Int) : Int) : ℚ) ^ 2 =
                ((p' * u0 col + q' * w0 col : Int) : ℚ) ^ 2 := by rw [hval]
            rw [hsq_eq]
            exact (Finset.single_le_sum (f := fun c : Fin k => ((p' * u0 c + q' * w0 c : Int) : ℚ) ^ 2)
              (fun c _ => sq_nonneg _) (Finset.mem_univ col)).trans h1
          have hlin : Madd < (2 : ℚ) ^ (64 * FP_L_B - 1) := by
            have hA : (p' : ℚ) ≤ ((max a0 1 : Nat) : ℚ) := by exact_mod_cast hp'1
            have hB' : (q' : ℚ) ≤ ((max b0 1 : Nat) : ℚ) := by exact_mod_cast hq'1
            have hmA := mul_le_mul_of_nonneg_right hA hAu
            have hmB := mul_le_mul_of_nonneg_right hB' hAw
            exact (add_le_add hmA hmB).trans_lt hbound_B
          have habs_le : |(Bcur ⟨pos + j - 1, hjm1_lt⟩ col + Bcur ⟨pos + j, hj_lt⟩ col * (qd : Int) : ℚ)| ≤ Madd := by
            have hsq : |(Bcur ⟨pos + j - 1, hjm1_lt⟩ col + Bcur ⟨pos + j, hj_lt⟩ col * (qd : Int) : ℚ)| ^ 2 ≤ Madd ^ 2 := by
              rw [sq_abs]; exact_mod_cast hterm
            exact abs_le_of_sq_le_sq hMadd_nn hsq
          have habsQ : |(Bcur ⟨pos + j - 1, hjm1_lt⟩ col + Bcur ⟨pos + j, hj_lt⟩ col * (qd : Int) : ℚ)| < (2 : ℚ) ^ (64 * FP_L_B - 1) :=
            habs_le.trans_lt hlin
          have habsI : |Bcur ⟨pos + j - 1, hjm1_lt⟩ col + Bcur ⟨pos + j, hj_lt⟩ col * (qd : Int)| < (2 : Int) ^ (64 * FP_L_B - 1) := by
            exact_mod_cast habsQ
          exact ⟨(abs_lt.mp habsI).1.le, (abs_lt.mp habsI).2⟩
        have hqd_lt : qd < 2 ^ 63 := by
          clear hbound_B
          have h1 : qd ≤ b := Nat.div_le_self b a
          omega
        have hb_le_btmp : bl.lay.bBase ≤ bl.lay.btmpBase := by unfold FPLayout.btmpBase; omega
        have hdisj_slot0_bkz : ∀ a, bl.bkzBase ≤ a → ¬ InRange a (bl.lay.slot 0) (bl.lay.slot 0 + 8 * FP_L_B) := by
          intro a ha; unfold InRange; omega
        have hdisj_b_bkz : ∀ a, bl.bkzBase ≤ a → ¬ InRange a bl.lay.bBase bl.lay.btmpBase := by
          intro a ha; unfold InRange; omega
        -- Run ins_add_col_loop
        obtain ⟨s17, r17, hpc17, hregs17, hmem17, hB17⟩ := ins_add_col_loop bl hj1 hj_lt hqd_lt Bcur hfit_mul hfit_add
          k 0 s16 (by omega) hpc16 hregs16
          (by rw [hmem16_st _ hpos_lt64 (by unfold BkzLayout.bestCAddr OFF_POS OFF_QDIV OFF_BEST_C OFF_COL; omega), hpos])
          (by rw [hmem16_st _ hj_lt64 (by unfold BkzLayout.bestCAddr OFF_J OFF_QDIV OFF_BEST_C OFF_COL; omega), hj])
          (by rw [hfr16 _ hq_lt64 (by unfold OFF_QDIV OFF_COL; omega),
                  hfr15 _ hq_lt64 (by unfold BkzLayout.bestCAddr OFF_QDIV OFF_BEST_C; omega),
                  rdW_of_mem_eq (hm14.trans hm13), hwr12, hx6_11])
          (by rw [hwr16, getReg_x0])
          (fun row col hr hc => by
            have hok := bl.lay.bAddr_ok hr hc
            have hbr := bAddr_in_bRange bl.lay hr hc
            rw [hmem16_st.getS_eq hok.lt_pow64 (fun w hw h => by
                  rcases h with h | h | h
                  · unfold OFF_QDIV at h; omega
                  · unfold BkzLayout.bestCAddr OFF_BEST_C at h; omega
                  · unfold OFF_COL at h; omega),
                hB row col hr hc]; simp)
        let Bnext := rowUpdate Bcur ⟨pos + j - 1, hjm1_lt⟩ ⟨pos + j, hj_lt⟩ (-(qd : Int))
        have hmes_lt : euclidMes a (b % a) ≤ fuel := by
          have := euclidMes_mod_lt ha_pos hab; omega
        have hb'_le : b % a ≤ max a0 b0 := (Nat.mod_lt b ha_pos).le.trans ha_le
        have hmem17_st : MemExcept st s17 (fun addr =>
            InRange addr (bl.lay.slot 0) (bl.lay.slot 0 + 8 * FP_L_B) ∨
            InRange addr bl.lay.bBase bl.lay.btmpBase ∨
            addr = bl.bkzBase + OFF_COL ∨ addr = bl.bkzBase + OFF_QDIV ∨
            addr = bl.bestCAddr (j - 1) ∨ addr = bl.bestCAddr j) :=
          (hmem16_st.mono fun addr h => by rcases h with h|h|h <;> simp [h]).trans
            (hmem17.mono fun addr h => by rcases h with h|h|h <;> simp [h])
        have hbc_jm1_17 : rdW s17 (bl.bestCAddr (j - 1)) = BitVec.ofNat 64 a := by
          have hge : bl.bkzBase ≤ bl.bestCAddr (j - 1) := by unfold BkzLayout.bestCAddr; omega
          rw [hmem17 _ hbc_jm1_lt64 (by rintro (h | h | h); exact hdisj_slot0_bkz _ hge h; exact hdisj_b_bkz _ hge h; simp only [BkzLayout.bestCAddr, OFF_BEST_C, OFF_COL] at h; omega),
              hmem16_st _ hbc_jm1_lt64 (by simp only [BkzLayout.bestCAddr, OFF_BEST_C, OFF_QDIV, OFF_COL]; omega), ha_mem]
        have hbc_j_17 : rdW s17 (bl.bestCAddr j) = BitVec.ofNat 64 (b % a) := by
          have hge : bl.bkzBase ≤ bl.bestCAddr j := by unfold BkzLayout.bestCAddr; omega
          rw [hmem17 _ hbc_j_lt64 (by rintro (h | h | h); exact hdisj_slot0_bkz _ hge h; exact hdisj_b_bkz _ hge h; simp only [BkzLayout.bestCAddr, OFF_BEST_C, OFF_COL] at h; omega),
              hfr16 _ hbc_j_lt64 (by simp only [BkzLayout.bestCAddr, OFF_BEST_C, OFF_COL]; omega),
              hwr15, hx29_14, hb_mod_eq]
        have hpos_17 : rdW s17 (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos := by
          have hge : bl.bkzBase ≤ bl.bkzBase + OFF_POS := by omega
          rw [hmem17_st _ hpos_lt64 (by rintro (h | h | h | h | h | h); exact hdisj_slot0_bkz _ hge h; exact hdisj_b_bkz _ hge h; all_goals (simp only [BkzLayout.bestCAddr, OFF_POS, OFF_COL, OFF_QDIV, OFF_BEST_C] at h; omega)), hpos]
        have hj_17 : rdW s17 (bl.bkzBase + OFF_J) = BitVec.ofNat 64 j := by
          have hge : bl.bkzBase ≤ bl.bkzBase + OFF_J := by omega
          rw [hmem17_st _ hj_lt64 (by rintro (h | h | h | h | h | h); exact hdisj_slot0_bkz _ hge h; exact hdisj_b_bkz _ hge h; all_goals (simp only [BkzLayout.bestCAddr, OFF_J, OFF_COL, OFF_QDIV, OFF_BEST_C] at h; omega)), hj]
        obtain ⟨sf, Bf, af, rf, hpcf, hregsf, hmemf, haf_le, haf_iff, hbc_f, hBf, hlatf, hdetf, hbDf, houtf, _, hcombf, hsqf⟩ :=
          ih a (b % a) p' q' r s_c Bnext s17 hmes_lt ha_le hb'_le hp'0 hp'1 hq'0 hq'1 hr0 hr1 hs0 hs1
            heq1' heq2'
            (fun col => by dsimp only [Bnext, p', q']; unfold rowUpdate; simp only [↓reduceIte, hu_eq col, hw_eq col]; ring)
            (fun col => by
              dsimp only [Bnext]; unfold rowUpdate
              have hne : (⟨pos + j, hj_lt⟩ : Fin k) ≠ ⟨pos + j - 1, hjm1_lt⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              rw [if_neg hne, hw_eq col])
            hpc17 hregs17 hpos_17 hj_17 hbc_jm1_17 hbc_j_17 hB17
        have hrun_mid := ((((((GuardedRunsLe.of_exact r7).thenDo (GuardedRunsLe.of_exact r8)).thenDo
          (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
          (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo
          ((((GuardedRunsLe.of_exact r13).thenDo (GuardedRunsLe.of_exact r14)).thenDo
          (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16))
        have hne_ij : (⟨pos + j - 1, hjm1_lt⟩ : Fin k) ≠ ⟨pos + j, hj_lt⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        refine ⟨sf, Bf, af, (((hr_16.thenDo hrun_mid).thenDo r17).thenDo rf).mono
          (by rw [Nat.add_mul, one_mul]; unfold cyInsWhileIter; omega) (by rw [Nat.add_mul, one_mul]; unfold cyInsWhileIter; omega),
          hpcf, hregsf, hmem17_st.trans hmemf, haf_le, haf_iff, hbc_f, hBf,
          sameRowLat_trans hlatf (by have hs := sameRowLat_rowUpdate Bcur hne_ij (-(qd : Int)); exact ⟨hs.2, hs.1⟩),
          by rw [hdetf, det_rowUpdate Bcur hne_ij],
          fun t ht => by
            rw [hbDf t ht]
            exact bD_rowUpdate_outside Bcur (i := ⟨pos + j - 1, hjm1_lt⟩) (j := ⟨pos + j, hj_lt⟩) hne_ij
              (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) _ ht,
          fun row h1 h2 => by
            rw [houtf row h1 h2]
            funext col; dsimp only [Bnext]; unfold rowUpdate
            have hne1 : row ≠ ⟨pos + j - 1, hjm1_lt⟩ := fun h => h1 (congrArg Fin.val h)
            rw [if_neg hne1],
          fun h => absurd h hb0,
          hcombf, hsqf⟩

-- =====================================================================
-- 8. `ins_gcd_outer` (`1812..1921` → `1922`) & `run_fpbkz_insert` (`1767..1924`)
-- =====================================================================

private theorem ins_gcd_outer_loop {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {pos m : Nat}
    (hm2 : 2 ≤ m) (hstop : pos + m ≤ k) (hm26 : m ≤ BKZ_BETA)
    (a_orig : Fin m → Nat) (ha_max : ∀ t : Fin m, a_orig t < 2 ^ 28)
    (ha_sum : ∑ t : Fin m, a_orig t < 2 ^ 30)
    (Babs : Fin k → Fin k → Int)
    (hBabs_sq : ∀ r (hr : r < k), rowSqQ Babs r hr ≤ (2 : ℚ) ^ 1015) :
    ∀ (j gj : Nat) (Bcur : Fin k → Fin k → Int) (st : State) (hjm : j < m),
      gj < 2 ^ 28 →
      (gj = 0 ↔ ∀ t : Fin m, j ≤ t.val → a_orig t = 0) →
      (∀ col : Fin k, (gj : Int) * Bcur ⟨pos + j, by omega⟩ col =
        ∑ t : Fin m, if j ≤ t.val then (a_orig t : Int) * Babs ⟨pos + t.val, by omega⟩ col else 0) →
      (∀ row : Fin k, (row.val < pos + j ∨ pos + m ≤ row.val) → Bcur row = Babs row) →
      (∀ row (hr : row < k), pos + j < row → row < pos + m → rowSqQ Bcur row hr ≤ (2 : ℚ) ^ 1132) →
      (gj = 0 → Bcur ⟨pos + j, by omega⟩ = Babs ⟨pos + j, by omega⟩) →
      st.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ins_gcd_outer) →
      FPRegs bl.lay st →
      rdW st (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos →
      rdW st (bl.bkzBase + OFF_J) = BitVec.ofNat 64 j →
      (∀ t : Fin m, t.val < j → rdW st (bl.bestCAddr t.val) = BitVec.ofNat 64 (a_orig t)) →
      rdW st (bl.bestCAddr j) = BitVec.ofNat 64 gj →
      (∀ row col (hr : row < k) (hc : col < k), getS st (bl.lay.bAddr row col) FP_L_B = Bcur ⟨row, hr⟩ ⟨col, hc⟩) →
      ∃ (sf : State) (Bf : Fin k → Fin k → Int) (g0 : Nat),
        GuardedRunsLe regions st sf (j * (cyInsWhile k + 27) + 13) (j * (cyInsWhile k + 27) + 13) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ins_done) ∧
        FPRegs bl.lay sf ∧
        MemExcept st sf (InsLoopMod bl) ∧
        rdW sf (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos ∧
        (g0 = 0 ↔ ∀ t : Fin m, a_orig t = 0) ∧
        (∀ row col (hr : row < k) (hc : col < k), getS sf (bl.lay.bAddr row col) FP_L_B = Bf ⟨row, hr⟩ ⟨col, hc⟩) ∧
        SameRowLat Bf Bcur ∧
        (Matrix.of Bf).det ^ 2 = (Matrix.of Bcur).det ^ 2 ∧
        (∀ t, (t ≤ pos ∨ pos + m ≤ t) → bD (gramMat Bf) t = bD (gramMat Bcur) t) ∧
        (∀ row : Fin k, (row.val < pos ∨ pos + m ≤ row.val) → Bf row = Babs row) ∧
        (∀ col : Fin k, (g0 : Int) * Bf ⟨pos, by omega⟩ col =
          ∑ t : Fin m, (a_orig t : Int) * Babs ⟨pos + t.val, by omega⟩ col) ∧
        (∀ row (hr : row < k), rowSqQ Bf row hr ≤ (2 : ℚ) ^ 1132) := by
  have hk1 := bl.lay.hk1
  have hkN := bl.lay.hkN
  have hbkz_lt : bl.bkzBase + 8 * BKZ_EXTRA_WORDS < 2 ^ 64 := bl.hbkz_lt
  have hj_w := bl.hdr_word_ok (w := 7) (by decide)
  have hbtmp_le : bl.lay.btmpBase ≤ bl.bkzBase := by
    unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase; omega
  have hslot0_lt_b : bl.lay.slot 0 + 8 * FP_L_B ≤ bl.lay.bBase := by
    unfold FPLayout.slot FPLayout.bBase FP_L_B FP_L_W; omega
  have hM_row_sq : (2 : ℚ) ^ 1015 ≤ (3 * (2 : ℚ) ^ 506) ^ 2 := by
    have h1 : (3 * (2 : ℚ) ^ 506) ^ 2 = 9 * (2 : ℚ) ^ 1012 := by rw [mul_pow, ← pow_mul]; ring
    have h2 : (2 : ℚ) ^ 1015 = 8 * (2 : ℚ) ^ 1012 := by rw [show (1015 : Nat) = 1012 + 3 by decide, pow_add]; ring
    have h0 : (0 : ℚ) ≤ (2 : ℚ) ^ 1012 := by positivity
    rw [h1, h2]; generalize (2 : ℚ) ^ 1012 = X at h0 ⊢; linarith
  intro j
  induction j with
  | zero =>
    intro gj Bcur st _ hgj_lt hgj_iff hcomb hpre htail hgz hpc hregs hpos hj _ _ hB
    -- 1812..1815: j = 0 < 1 -> branch to lbl_ins_done (1922)
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1812)
      (by omega) hpc dec_1812
      (pc_jal_bwd (idx := 1812) (off := 2095684) (target := 1445) (by decide) (by decide) (by omega) (by omega))
      hregs
    have hregs1 := fpRegs_of_get_bkz_base hr1 hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1813) (addr := bl.bkzBase + OFF_J) (by omega) hpc1 dec_1813
      (by rw [hx28_1, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hj_w.toRead.1 hj_w.toRead.2.1 hj_w.toRead.2.2 (by decide)
    have hregs2 := fpRegs_of_ne hr2 not_isSReg_x5 hregs1
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_li_nat_ex (regions := regions) (s := s2)
      (idx := 1814) (rd := .x6) (rd_nat := 1) (by omega) hpc2 dec_1814 (by decide) (by decide) (by decide)
    have hregs3 := fpRegs_of_ne hr3 not_isSReg_x6 hregs2
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_br_ex (regions := regions) (s := s3)
      (idx := 1815) (target := lbl_ins_done) (by omega) hpc3 dec_1815
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [(hr3 .x5 (by decide)).trans hx5_2, rdW_of_mem_eq hm1, hj, hx6_3,
            show BitVec.ofNat 64 0 = BitVec.ofInt 64 0 from rfl,
            show BitVec.ofNat 64 1 = BitVec.ofInt 64 1 from rfl,
            bv64_slt_ofInt (by omega) (by omega) (by omega) (by omega),
            decide_eq_true (by omega), hpc3]
        simp only [↓reduceIte]
        exact congrArg s3.setPC (pc_branch_fwd (idx := 1815) (off := 428) (target := 1922) (by decide) (by omega)))
    have hm4_st : s4.mem = st.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hrows_all : ∀ row (hr : row < k), rowSqQ Bcur row hr ≤ (2 : ℚ) ^ 1132 := by
      intro row hr
      by_cases hlt : row < pos ∨ pos + m ≤ row
      · have heq := hpre ⟨row, hr⟩ (by omega)
        have hsq_eq : rowSqQ Bcur row hr = rowSqQ Babs row hr := by
          rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
          exact Finset.sum_congr rfl fun c _ => by rw [congrFun heq c]
        rw [hsq_eq]; exact (hBabs_sq row hr).trans (pow_le_pow_right₀ (by norm_num) (by decide))
      · by_cases hgt : pos < row
        · exact htail row hr (by omega) (by omega)
        · have hrow_eq : row = pos := by omega
          subst row
          by_cases hgj0 : gj = 0
          · have heq := hgz hgj0
            have hsq_eq : rowSqQ Bcur pos hr = rowSqQ Babs pos hr := by
              rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
              exact Finset.sum_congr rfl fun c _ => by simpa using congrArg (fun x : Int => (x : ℚ) ^ 2) (congrFun heq c)
            rw [hsq_eq]; exact (hBabs_sq pos hr).trans (pow_le_pow_right₀ (by norm_num) (by decide))
          · have hgj1 : (1 : ℚ) ≤ (gj : ℚ) ^ 2 := by
              have h1 : (1 : ℚ) ≤ (gj : ℚ) := by exact_mod_cast (show 1 ≤ gj by omega)
              rw [sq]; exact one_le_mul_of_one_le_of_one_le h1 h1
            have hsum_le : ∑ c : Fin k, ((gj : ℚ) * (Bcur ⟨pos, hr⟩ c : ℚ)) ^ 2 ≤
                ((∑ t : Fin m, (a_orig t : ℚ)) * (3 * (2 : ℚ) ^ 506)) ^ 2 := by
              have heq_c : ∀ c : Fin k, (gj : ℚ) * (Bcur ⟨pos, hr⟩ c : ℚ) =
                  ∑ t : Fin m, (a_orig t : ℚ) * (Babs ⟨pos + t.val, by omega⟩ c : ℚ) := by
                intro c
                have h := hcomb c
                have h' : (gj : Int) * Bcur ⟨pos, hr⟩ c = ∑ t : Fin m, (a_orig t : Int) * Babs ⟨pos + t.val, by omega⟩ c := by
                  simpa using h
                exact_mod_cast h'
              simp_rw [heq_c]
              exact sum_sq_lincomb_finset (fun t c => Babs ⟨pos + t.val, by omega⟩ c) a_orig (by positivity)
                (fun t => by rw [← rowSqQ_eq_sum]; exact (hBabs_sq (pos + t.val) (by omega)).trans hM_row_sq)
            have hmul : (gj : ℚ) ^ 2 * rowSqQ Bcur pos hr = ∑ c : Fin k, ((gj : ℚ) * (Bcur ⟨pos, hr⟩ c : ℚ)) ^ 2 := by
              rw [rowSqQ_eq_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
            have hsum_a : ∑ t : Fin m, (a_orig t : ℚ) ≤ (2 : ℚ) ^ 30 := by exact_mod_cast ha_sum.le
            have hsq_bound : ((∑ t : Fin m, (a_orig t : ℚ)) * (3 * (2 : ℚ) ^ 506)) ^ 2 ≤ (2 : ℚ) ^ 1132 := by
              have hlin : (∑ t : Fin m, (a_orig t : ℚ)) * (3 * (2 : ℚ) ^ 506) ≤ (2 : ℚ) ^ 566 := by
                have h34 : 3 * (2 : ℚ) ^ 506 ≤ 4 * (2 : ℚ) ^ 506 := by
                  have h0 : (0 : ℚ) ≤ (2 : ℚ) ^ 506 := by positivity
                  generalize (2 : ℚ) ^ 506 = X at h0 ⊢; linarith
                calc (∑ t : Fin m, (a_orig t : ℚ)) * (3 * (2 : ℚ) ^ 506)
                    ≤ (2 : ℚ) ^ 30 * (4 * (2 : ℚ) ^ 506) := mul_le_mul hsum_a h34 (by positivity) (by positivity)
                  _ = (2 : ℚ) ^ 538 := by rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← mul_assoc, ← pow_add, ← pow_add]
                  _ ≤ (2 : ℚ) ^ 566 := pow_le_pow_right₀ (by norm_num) (by decide)
              calc ((∑ t : Fin m, (a_orig t : ℚ)) * (3 * (2 : ℚ) ^ 506)) ^ 2
                  ≤ ((2 : ℚ) ^ 566) ^ 2 := pow_le_pow_left₀ (by positivity) hlin 2
                _ = (2 : ℚ) ^ 1132 := by rw [← pow_mul]
            have hnn : 0 ≤ rowSqQ Bcur pos hr := by rw [rowSqQ_eq_sum]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
            have hle1 : rowSqQ Bcur pos hr ≤ (gj : ℚ) ^ 2 * rowSqQ Bcur pos hr := le_mul_of_one_le_left hnn hgj1
            exact hle1.trans ((hmul ▸ hsum_le).trans hsq_bound)
    have hrun := (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4))
    exact ⟨s4, Bcur, gj, hrun.mono (by omega) (by omega), hpc4, FPRegs.of_sregs (fun r _ => hr4 r) hregs3,
      MemExcept.of_mem_eq hm4_st _, by rw [rdW_of_mem_eq hm4_st, hpos],
      by simpa using hgj_iff,
      fun row col hr hc => by rw [getS_of_mem_eq hm4_st, hB row col hr hc],
      sameRowLat_refl Bcur, rfl, fun _ _ => rfl, fun row h => hpre row (by omega),
      fun col => by simpa using hcomb col, hrows_all⟩
  | succ j ih =>
    intro gj Bcur st hjm hgj_lt hgj_iff hcomb hpre htail hgz hpc hregs hpos hj ha_mem hgj_mem hB
    -- 1812..1815: j + 1 ≥ 1 -> fall through to lbl_ins_gcd_while (1816)
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1812)
      (by omega) hpc dec_1812
      (pc_jal_bwd (idx := 1812) (off := 2095684) (target := 1445) (by decide) (by decide) (by omega) (by omega))
      hregs
    have hregs1 := fpRegs_of_get_bkz_base hr1 hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1813) (addr := bl.bkzBase + OFF_J) (by omega) hpc1 dec_1813
      (by rw [hx28_1, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hj_w.toRead.1 hj_w.toRead.2.1 hj_w.toRead.2.2 (by decide)
    have hregs2 := fpRegs_of_ne hr2 not_isSReg_x5 hregs1
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_li_nat_ex (regions := regions) (s := s2)
      (idx := 1814) (rd := .x6) (rd_nat := 1) (by omega) hpc2 dec_1814 (by decide) (by decide) (by decide)
    have hregs3 := fpRegs_of_ne hr3 not_isSReg_x6 hregs2
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_br_ex (regions := regions) (s := s3)
      (idx := 1815) (target := lbl_ins_gcd_while) (by omega) hpc3 dec_1815
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [(hr3 .x5 (by decide)).trans hx5_2, rdW_of_mem_eq hm1, hj, hx6_3,
            ← BitVec.ofInt_natCast, show BitVec.ofNat 64 1 = BitVec.ofInt 64 1 from rfl,
            bv64_slt_ofInt (by omega) (by unfold BKZ_BETA at hm26; omega) (by omega) (by omega),
            decide_eq_false (by omega), hpc3, pc_add4]
        rfl)
    have hregs4 := FPRegs.of_sregs (fun r _ => hr4 r) hregs3
    have hm4_st : s4.mem = st.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    -- Set up Euclidean while-loop on (a0 = a_orig[j], b0 = gj) and (u0 = Babs[pos+j], w0 = Bcur[pos+j+1])
    let a0 : Nat := a_orig ⟨j, by omega⟩
    let u0 : Fin k → Int := Bcur ⟨pos + j, by omega⟩
    let w0 : Fin k → Int := Bcur ⟨pos + (j + 1), by omega⟩
    have ha0_lt : a0 < 2 ^ 28 := ha_max ⟨j, by omega⟩
    have hu0_eq_abs : u0 = Babs ⟨pos + j, by omega⟩ := hpre ⟨pos + j, by omega⟩ (Or.inl (by dsimp; omega))
    have hu0_sq : ∑ c : Fin k, (u0 c : ℚ) ^ 2 ≤ (3 * (2 : ℚ) ^ 506) ^ 2 := by
      rw [hu0_eq_abs, ← rowSqQ_eq_sum]
      exact (hBabs_sq (pos + j) (by omega)).trans hM_row_sq
    have hw0_sq : ∑ c : Fin k, (w0 c : ℚ) ^ 2 ≤ (3 * (2 : ℚ) ^ 536) ^ 2 := by
      by_cases hgj0 : gj = 0
      · have heq := hgz hgj0
        have : w0 = Babs ⟨pos + (j + 1), by omega⟩ := heq
        rw [this, ← rowSqQ_eq_sum]
        exact ((hBabs_sq (pos + (j + 1)) (by omega)).trans hM_row_sq).trans
          (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by decide)) (by norm_num)) 2)
      · have hgj1 : (1 : ℚ) ≤ (gj : ℚ) ^ 2 := by
          have h1 : (1 : ℚ) ≤ (gj : ℚ) := by exact_mod_cast (show 1 ≤ gj by omega)
          rw [sq]; exact one_le_mul_of_one_le_of_one_le h1 h1
        let a_tail : Fin m → Nat := fun t => if j + 1 ≤ t.val then a_orig t else 0
        have hsum_le : ∑ c : Fin k, ((gj : ℚ) * (w0 c : ℚ)) ^ 2 ≤
            ((∑ t : Fin m, (a_tail t : ℚ)) * (3 * (2 : ℚ) ^ 506)) ^ 2 := by
          have heq_c : ∀ c : Fin k, (gj : ℚ) * (w0 c : ℚ) =
              ∑ t : Fin m, (a_tail t : ℚ) * (Babs ⟨pos + t.val, by omega⟩ c : ℚ) := by
            intro c
            have h := hcomb c
            have h' : (gj : Int) * w0 c = ∑ t : Fin m, (a_tail t : Int) * Babs ⟨pos + t.val, by omega⟩ c := by
              rw [h]; refine Finset.sum_congr rfl fun t _ => by dsimp only [a_tail]; split_ifs <;> simp
            exact_mod_cast h'
          simp_rw [heq_c]
          exact sum_sq_lincomb_finset (fun t c => Babs ⟨pos + t.val, by omega⟩ c) a_tail (by positivity)
            (fun t => by rw [← rowSqQ_eq_sum]; exact (hBabs_sq (pos + t.val) (by omega)).trans hM_row_sq)
        have htail_sum : ∑ t : Fin m, (a_tail t : ℚ) ≤ (2 : ℚ) ^ 30 := by
          have hle : ∑ t : Fin m, a_tail t ≤ ∑ t : Fin m, a_orig t :=
            Finset.sum_le_sum fun t _ => by dsimp only [a_tail]; split_ifs <;> omega
          exact_mod_cast (hle.trans ha_sum.le)
        have hmul : (gj : ℚ) ^ 2 * (∑ c : Fin k, (w0 c : ℚ) ^ 2) = ∑ c : Fin k, ((gj : ℚ) * (w0 c : ℚ)) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
        have hsq_b : ((∑ t : Fin m, (a_tail t : ℚ)) * (3 * (2 : ℚ) ^ 506)) ^ 2 ≤ (3 * (2 : ℚ) ^ 536) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          calc (∑ t : Fin m, (a_tail t : ℚ)) * (3 * (2 : ℚ) ^ 506)
              ≤ (2 : ℚ) ^ 30 * (3 * (2 : ℚ) ^ 506) := mul_le_mul_of_nonneg_right htail_sum (by positivity)
            _ = 3 * (2 : ℚ) ^ 536 := by rw [mul_left_comm, ← pow_add]
        have hnn : 0 ≤ ∑ c : Fin k, (w0 c : ℚ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hle1 : ∑ c : Fin k, (w0 c : ℚ) ^ 2 ≤ (gj : ℚ) ^ 2 * ∑ c : Fin k, (w0 c : ℚ) ^ 2 :=
          le_mul_of_one_le_left hnn hgj1
        exact hle1.trans ((hmul ▸ hsum_le).trans hsq_b)
    have hlin_le : ((max a0 1 : Nat) : ℚ) * (3 * (2 : ℚ) ^ 506) +
        ((max gj 1 : Nat) : ℚ) * (3 * (2 : ℚ) ^ 536) ≤ (2 : ℚ) ^ 566 := by
      have h1 : ((max a0 1 : Nat) : ℚ) ≤ (2 : ℚ) ^ 28 := by exact_mod_cast (show max a0 1 ≤ 2 ^ 28 by omega)
      have h2 : ((max gj 1 : Nat) : ℚ) ≤ (2 : ℚ) ^ 28 := by exact_mod_cast (show max gj 1 ≤ 2 ^ 28 by omega)
      have hm1 : ((max a0 1 : Nat) : ℚ) * (3 * (2 : ℚ) ^ 506) ≤ (2 : ℚ) ^ 28 * (3 * (2 : ℚ) ^ 506) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have hm2 : ((max gj 1 : Nat) : ℚ) * (3 * (2 : ℚ) ^ 536) ≤ (2 : ℚ) ^ 28 * (3 * (2 : ℚ) ^ 536) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      have hp1 : (2 : ℚ) ^ 28 * (3 * (2 : ℚ) ^ 506) = 3 * (2 : ℚ) ^ 534 := by rw [mul_left_comm, ← pow_add]
      have hp2 : (2 : ℚ) ^ 28 * (3 * (2 : ℚ) ^ 536) = 3 * (2 : ℚ) ^ 564 := by rw [mul_left_comm, ← pow_add]
      have hp4 : (2 : ℚ) ^ 566 = 4 * (2 : ℚ) ^ 564 := by rw [show (566 : Nat) = 564 + 2 by decide, pow_add]; ring
      have hp5 : 3 * (2 : ℚ) ^ 534 ≤ (2 : ℚ) ^ 564 := by
        have hpow : (2 : ℚ) ^ 564 = (2 : ℚ) ^ 30 * (2 : ℚ) ^ 534 := by rw [← pow_add]
        rw [hpow]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have hsum : 3 * (2 : ℚ) ^ 534 + 3 * (2 : ℚ) ^ 564 ≤ 4 * (2 : ℚ) ^ 564 := by
        have h0 : (0 : ℚ) ≤ (2 : ℚ) ^ 564 := by positivity
        generalize (2 : ℚ) ^ 564 = Y at hp5 h0 ⊢
        generalize (2 : ℚ) ^ 534 = Z at hp5 ⊢
        linarith
      exact (add_le_add hm1 hm2).trans (by rw [hp1, hp2, hp4]; exact hsum)
    have hbound_B : ((max a0 1 : Nat) : ℚ) * (3 * (2 : ℚ) ^ 506) +
        ((max gj 1 : Nat) : ℚ) * (3 * (2 : ℚ) ^ 536) < (2 : ℚ) ^ (64 * FP_L_B - 1) := by
      exact hlin_le.trans_lt (pow_lt_pow_right₀ (by norm_num) (by unfold FP_L_B; decide))
    -- Run ins_gcd_while_loop with fuel = 81
    obtain ⟨s5, B5, gnext, r5, hpc5, hregs5, hmem5, hgnext_le, hgnext_iff, hbc_j_5, hB5, hlat5, hdet5, hbD5, hout5, hB5_eq, hcomb5, hsq5⟩ :=
      ins_gcd_while_loop bl (pos := pos) (m := m) (j := j + 1) (a0 := a0) (b0 := gj)
        (by omega) hjm hstop hm26 ha0_lt hgj_lt u0 w0 (by positivity) (by positivity)
        hu0_sq hw0_sq hbound_B
        113 a0 gj 1 0 0 1 Bcur s4
        (euclidMes_le_81 ha0_lt hgj_lt) (le_max_left _ _) (le_max_right _ _)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by ring) (by ring)
        (fun col => by dsimp only [u0]; simp)
        (fun col => by dsimp only [w0]; simp)
        hpc4 hregs4
        (by rw [rdW_of_mem_eq hm4_st, hpos])
        (by rw [rdW_of_mem_eq hm4_st, hj])
        (by rw [rdW_of_mem_eq hm4_st]; simpa using ha_mem ⟨j, by omega⟩ (by dsimp; omega))
        (by rw [rdW_of_mem_eq hm4_st, hgj_mem])
        (fun row col hr hc => by rw [getS_of_mem_eq hm4_st, hB row col hr hc])
    -- 1917..1921: ins_gcd_next (`j := j - 1; J ins_gcd_outer`)
    obtain ⟨s6, r6, hpc6, hm6, hx28_6, hr6⟩ := call_get_bkz_base bl.lay hk1 (idx := 1917)
      (by omega) hpc5 dec_1917
      (pc_jal_bwd (idx := 1917) (off := 2095264) (target := 1445) (by decide) (by decide) (by omega) (by omega))
      hregs5
    have hregs6 := fpRegs_of_get_bkz_base hr6 hregs5
    obtain ⟨s7, r7, hpc7, hm7, hx5_7, hr7⟩ := step_ld_ex (regions := regions) (s := s6)
      (idx := 1918) (addr := bl.bkzBase + OFF_J) (by omega) hpc6 dec_1918
      (by rw [hx28_6, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hj_w.toRead.1 hj_w.toRead.2.1 hj_w.toRead.2.2 (by decide)
    have hregs7 := fpRegs_of_ne hr7 not_isSReg_x5 hregs6
    have hj_s5 : rdW s5 (bl.bkzBase + OFF_J) = BitVec.ofNat 64 (j + 1) := by
      rw [hmem5 _ (by unfold OFF_J BKZ_EXTRA_WORDS at *; omega)
          (by simp only [InRange, BkzLayout.bestCAddr, OFF_J, OFF_COL, OFF_QDIV, OFF_BEST_C]; have : bl.lay.bBase ≤ bl.lay.btmpBase := (by unfold FPLayout.btmpBase; omega); omega), rdW_of_mem_eq hm4_st, hj]
    obtain ⟨s8, r8, hpc8, hm8, hx5_8, hr8⟩ := step_addi_neg1_ex (regions := regions) (s := s7)
      (idx := 1919) (rd := .x5) (a := j + 1) (by omega) hpc7 dec_1919
      (by rw [hx5_7, rdW_of_mem_eq hm6, hj_s5]) (by omega) (by unfold BKZ_BETA at hm26; omega) (by decide)
    have hregs8 := fpRegs_of_ne hr8 not_isSReg_x5 hregs7
    obtain ⟨s9, r9, hpc9, hwr9, hfr9, hr9⟩ := step_sd_ex (regions := regions) (s := s8)
      (idx := 1920) (addr := bl.bkzBase + OFF_J) (by omega) hpc8 dec_1920
      (by rw [(hr8 .x28 (by decide)).trans ((hr7 .x28 (by decide)).trans hx28_6),
              show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hj_w.1 hj_w.2.1 hj_w.2.2
    have hregs9 := FPRegs.of_sregs (fun r _ => hr9 r) hregs8
    obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_j_ex (regions := regions) (s := s9)
      (idx := 1921) (target := lbl_ins_gcd_outer) (by omega) hpc9 dec_1921
      (pc_jal_bwd (idx := 1921) (off := 2096716) (target := 1812) (by decide) (by decide) (by omega) (by omega))
    have hregs10 := FPRegs.of_sregs (fun r _ => hr10 r) hregs9
    have hmem_10_5 : MemExcept s5 s10 (fun addr => addr = bl.bkzBase + OFF_J) :=
      ((MemExcept.of_mem_eq (hm8.trans (hm7.trans hm6)) _).trans (fun addr ha hn => hfr9 addr ha hn)).trans
        (MemExcept.of_mem_eq hm10 _)
    have hmem_10_st : MemExcept st s10 (InsLoopMod bl) :=
      ((MemExcept.of_mem_eq hm4_st _).trans (hmem5.mono fun addr h => by
        rcases h with h | h | rfl | rfl | rfl | rfl
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · right; right; left; simp only [InRange, OFF_POS, OFF_QDIV, OFF_COL]; omega
        · right; right; left; simp only [InRange, OFF_POS, OFF_QDIV]; omega
        · right; right; right; simp only [InRange, BkzLayout.bestCAddr]; omega
        · right; right; right; simp only [InRange, BkzLayout.bestCAddr]; omega)).trans
      (hmem_10_5.mono fun addr h => by subst h; right; right; left; simp only [InRange, OFF_POS, OFF_QDIV, OFF_J]; omega)
    -- Verify invariants for inductive call at `j`
    have hgnext_lt : gnext < 2 ^ 28 := by omega
    have hgnext_iff' : gnext = 0 ↔ ∀ t : Fin m, j ≤ t.val → a_orig t = 0 := by
      rw [hgnext_iff, hgj_iff]
      constructor
      · rintro ⟨ha0z, htailz⟩ t ht
        by_cases htj : t.val = j
        · have hteq : t = ⟨j, by omega⟩ := Fin.ext htj; rw [hteq]; exact ha0z
        · exact htailz t (by omega)
      · intro hall
        exact ⟨hall ⟨j, by omega⟩ le_rfl, fun t ht => hall t (by omega)⟩
    have hcomb_next : ∀ col : Fin k, (gnext : Int) * B5 ⟨pos + j, by omega⟩ col =
        ∑ t : Fin m, if j ≤ t.val then (a_orig t : Int) * Babs ⟨pos + t.val, by omega⟩ col else 0 := by
      intro col
      have h1 := hcomb5 col
      have h2 : (pos + (j + 1) - 1) = pos + j := by omega
      have h3 : (gnext : Int) * B5 ⟨pos + j, by omega⟩ col = (a0 : Int) * u0 col + (gj : Int) * w0 col := by
        simpa [h2] using h1
      rw [h3, hu0_eq_abs, hcomb col]
      have hsplit : ∑ t : Fin m, (if j ≤ t.val then (a_orig t : Int) * Babs ⟨pos + t.val, by omega⟩ col else 0) =
          (a_orig ⟨j, by omega⟩ : Int) * Babs ⟨pos + j, by omega⟩ col +
          ∑ t : Fin m, (if j + 1 ≤ t.val then (a_orig t : Int) * Babs ⟨pos + t.val, by omega⟩ col else 0) := by
        have hpoint : ∀ t : Fin m,
            (if j ≤ t.val then (a_orig t : Int) * Babs ⟨pos + t.val, by omega⟩ col else 0) =
            (if t = ⟨j, by omega⟩ then (a_orig ⟨j, by omega⟩ : Int) * Babs ⟨pos + j, by omega⟩ col else 0) +
            (if j + 1 ≤ t.val then (a_orig t : Int) * Babs ⟨pos + t.val, by omega⟩ col else 0) := by
          intro t
          by_cases ht : t = ⟨j, by omega⟩
          · subst ht; simp
          · have hne : t.val ≠ j := fun h => ht (Fin.ext h)
            have hiff : j ≤ t.val ↔ j + 1 ≤ t.val := by omega
            simp [ht, hiff]
        simp only [hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsplit]
    have hpre_next : ∀ row : Fin k, (row.val < pos + j ∨ pos + m ≤ row.val) → B5 row = Babs row := by
      intro row hr
      rw [hout5 row (by omega) (by omega)]
      exact hpre row (by omega)
    have htail_next : ∀ row (hr : row < k), pos + j < row → row < pos + m → rowSqQ B5 row hr ≤ (2 : ℚ) ^ 1132 := by
      intro row hr h1 h2
      by_cases hrow_eq : row = pos + (j + 1)
      · subst hrow_eq
        exact hsq5.trans ((pow_le_pow_left₀ (by positivity) hlin_le 2).trans (by rw [← pow_mul]))
      · have heq := hout5 ⟨row, hr⟩ (by dsimp; omega) (by dsimp; omega)
        have hsq_eq : rowSqQ B5 row hr = rowSqQ Bcur row hr := by
          rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
          exact Finset.sum_congr rfl fun c _ => by rw [congrFun heq c]
        rw [hsq_eq]; exact htail row hr (by omega) h2
    have hgz_next : gnext = 0 → B5 ⟨pos + j, by omega⟩ = Babs ⟨pos + j, by omega⟩ := by
      intro hg0
      have ⟨_, hgjz⟩ := hgnext_iff.mp hg0
      rw [hB5_eq hgjz]
      exact hpre ⟨pos + j, by omega⟩ (Or.inl (by dsimp; omega))
    obtain ⟨sf, Bf, g0, rf, hpcf, hregsf, hmemf, hposf, hg0_iff, hBf, hlatf, hdetf, hbDf, hpref, hcombf, hsqf⟩ :=
      ih gnext B5 s10 (by omega) hgnext_lt hgnext_iff' hcomb_next hpre_next htail_next hgz_next
        hpc10 hregs10
        (by rw [hmem_10_5 _ (by unfold OFF_POS BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_POS OFF_J; omega),
                hmem5 _ (by unfold OFF_POS BKZ_EXTRA_WORDS at *; omega)
                  (by simp only [InRange, BkzLayout.bestCAddr, OFF_POS, OFF_COL, OFF_QDIV, OFF_BEST_C]; have : bl.lay.bBase ≤ bl.lay.btmpBase := (by unfold FPLayout.btmpBase; omega); omega), rdW_of_mem_eq hm4_st, hpos])
        (by rw [rdW_of_mem_eq hm10, hwr9, hx5_8]; simp)
        (fun t ht => by
          rw [hmem_10_5 _ (by unfold BkzLayout.bestCAddr OFF_BEST_C BKZ_BETA BKZ_EXTRA_WORDS at *; omega)
              (by unfold BkzLayout.bestCAddr OFF_BEST_C OFF_J; omega),
              hmem5 _ (by unfold BkzLayout.bestCAddr OFF_BEST_C BKZ_BETA BKZ_EXTRA_WORDS at *; omega)
              (by simp only [InRange, BkzLayout.bestCAddr, OFF_BEST_C, OFF_COL, OFF_QDIV]; have : bl.lay.bBase ≤ bl.lay.btmpBase := (by unfold FPLayout.btmpBase; omega); omega), rdW_of_mem_eq hm4_st, ha_mem t (by omega)])
        (by rw [hmem_10_5 _ (by unfold BkzLayout.bestCAddr OFF_BEST_C BKZ_BETA BKZ_EXTRA_WORDS at *; omega)
                (by unfold BkzLayout.bestCAddr OFF_BEST_C OFF_J; omega)]; simpa using hbc_j_5)
        (fun row col hr hc => by
          have hok := bl.lay.bAddr_ok hr hc
          have hbr := bAddr_in_bRange bl.lay hr hc
          rw [hmem_10_5.getS_eq hok.lt_pow64 (fun w hw heq => by unfold OFF_J at heq; omega), hB5 row col hr hc])
    have hr_head := (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4))
    have hr_tail := ((((r6.thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo
      (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10))
    refine ⟨sf, Bf, g0, (((hr_head.thenDo r5).thenDo hr_tail).thenDo rf).mono
      (by rw [Nat.add_mul, one_mul]; unfold cyInsWhile; omega) (by rw [Nat.add_mul, one_mul]; unfold cyInsWhile; omega),
      hpcf, hregsf, hmem_10_st.trans hmemf, hposf, hg0_iff, hBf,
      sameRowLat_trans hlatf hlat5, hdetf.trans hdet5,
      fun t ht => (hbDf t ht).trans (hbD5 t ht), hpref, hcombf, hsqf⟩

/-- Full certified `fpbkz_insert(a0 = pos, a1 = m)` (`1767..1924`). -/
theorem run_fpbkz_insert {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {pos m ret : Nat}
    (hm2 : 2 ≤ m) (hstop : pos + m ≤ k) (hm26 : m ≤ BKZ_BETA) (hret : 4096 + 4 * ret < 2 ^ 64)
    (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hB_sq : ∀ r (hr : r < k), rowSqQ B r hr ≤ (2 : ℚ) ^ 1015)
    (best_c : Fin m → Int) (hnz : ∃ u : Fin m, best_c u ≠ 0)
    (hc_max : ∀ u : Fin m, (best_c u).natAbs < 2 ^ 28)
    (hc_sum : ∑ u : Fin m, (best_c u).natAbs < 2 ^ 30)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fpbkz_insert))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 pos)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 m)
    (hregs : FPRegs bl.lay s)
    (hc_mem : ∀ u : Fin m, rdW s (bl.bestCAddr u.val) = BitVec.ofInt 64 (best_c u))
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (bl.lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩) :
    ∃ (sf : State) (Bf : Fin k → Fin k → Int),
      GuardedRunsLe regions s sf (cyInsert k m) (cyInsert k m) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs bl.lay sf ∧
      MemExcept s sf (InsMod bl) ∧
      rdW sf (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (bl.lay.bAddr r c) FP_L_B = Bf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      SameRowLat Bf B ∧
      (Matrix.of Bf).det ≠ 0 ∧
      (∀ t, (t ≤ pos ∨ pos + m ≤ t) → bD (gramMat Bf) t = bD (gramMat B) t) ∧
      (bD (gramMat Bf) (pos + 1) : ℚ) ≤ (bD (gramMat B) pos : ℚ) * projSqNormQ B pos m hstop best_c ∧
      (∀ r (hr : r < k), rowSqQ Bf r hr ≤ (2 : ℚ) ^ 1132) := by
  have hk1 := bl.lay.hk1
  have hbkz_lt : bl.bkzBase + 8 * BKZ_EXTRA_WORDS < 2 ^ 64 := bl.hbkz_lt
  have hra_w := bl.hdr_word_ok (w := 1) (by decide)
  have hpos_w := bl.hdr_word_ok (w := 3) (by decide)
  have hm_w := bl.hdr_word_ok (w := 4) (by decide)
  have hu_w := bl.hdr_word_ok (w := 6) (by decide)
  have hj_w := bl.hdr_word_ok (w := 7) (by decide)
  have hbtmp_le : bl.lay.btmpBase ≤ bl.bkzBase := by
    unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase; omega
  -- 1767..1771: save ra, pos, m; u := 0
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_get_bkz_base bl.lay hk1 (idx := 1767)
    (by omega) hpc dec_1767
    (pc_jal_bwd (idx := 1767) (off := 2095864) (target := 1445) (by decide) (by decide) (by omega) (by omega))
    hregs
  have hregs1 := fpRegs_of_get_bkz_base hr1 hregs
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1)
    (idx := 1768) (addr := bl.bkzBase + OFF_RA_SUB) (by omega) hpc1 dec_1768
    (by rw [hx28_1, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hra_w.1 hra_w.2.1 hra_w.2.2
  have hregs2 := FPRegs.of_sregs (fun r _ => hr2 r) hregs1
  obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (regions := regions) (s := s2)
    (idx := 1769) (addr := bl.bkzBase + OFF_POS) (by omega) hpc2 dec_1769
    (by rw [(hr2 .x28).trans hx28_1, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hpos_w.1 hpos_w.2.1 hpos_w.2.2
  have hregs3 := FPRegs.of_sregs (fun r _ => hr3 r) hregs2
  obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (regions := regions) (s := s3)
    (idx := 1770) (addr := bl.bkzBase + OFF_M) (by omega) hpc3 dec_1770
    (by rw [(hr3 .x28).trans ((hr2 .x28).trans hx28_1), show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hm_w.1 hm_w.2.1 hm_w.2.2
  have hregs4 := FPRegs.of_sregs (fun r _ => hr4 r) hregs3
  obtain ⟨s5, r5, hpc5, hwr5, hfr5, hr5⟩ := step_sd_ex (regions := regions) (s := s4)
    (idx := 1771) (addr := bl.bkzBase + OFF_U) (by omega) hpc4 dec_1771
    (by rw [(hr4 .x28).trans ((hr3 .x28).trans ((hr2 .x28).trans hx28_1)),
            show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hu_w.1 hu_w.2.1 hu_w.2.2
  have hregs5 := FPRegs.of_sregs (fun r _ => hr5 r) hregs4
  have hmem5_s : MemExcept s s5 (fun a => a = bl.bkzBase + OFF_RA_SUB ∨ a = bl.bkzBase + OFF_POS ∨
      a = bl.bkzBase + OFF_M ∨ a = bl.bkzBase + OFF_U) :=
    ((((MemExcept.of_mem_eq hm1 _).trans (fun a ha hn => hfr2 a ha (fun h => hn (Or.inl h)))).trans
      (fun a ha hn => hfr3 a ha (fun h => hn (Or.inr (Or.inl h))))).trans
      (fun a ha hn => hfr4 a ha (fun h => hn (Or.inr (Or.inr (Or.inl h)))))).trans
      (fun a ha hn => hfr5 a ha (fun h => hn (Or.inr (Or.inr (Or.inr h)))))
  have hmem5_ins : MemExcept s s5 (InsMod bl) :=
    hmem5_s.mono fun a ha => by
      rcases ha with rfl | rfl | rfl | rfl
      · left; rfl
      · right; right; right; left; simp only [InRange, OFF_POS, OFF_QDIV]; omega
      · right; right; right; left; simp only [InRange, OFF_POS, OFF_QDIV, OFF_M]; omega
      · right; right; right; left; simp only [InRange, OFF_POS, OFF_QDIV, OFF_U]; omega
  have hra_s5 : rdW s5 (bl.bkzBase + OFF_RA_SUB) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hfr5 _ (by unfold OFF_RA_SUB BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_RA_SUB OFF_U; omega),
        hfr4 _ (by unfold OFF_RA_SUB BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_RA_SUB OFF_M; omega),
        hfr3 _ (by unfold OFF_RA_SUB BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_RA_SUB OFF_POS; omega),
        hwr2, hr1 .x1 (by decide) (by decide) (by decide), hra]
  have hpos_s5 : rdW s5 (bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos := by
    rw [hfr5 _ (by unfold OFF_POS BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_POS OFF_U; omega),
        hfr4 _ (by unfold OFF_POS BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_POS OFF_M; omega),
        hwr3, hr2 .x10, hr1 .x10 (by decide) (by decide) (by decide), hx10]
  have hm_s5 : rdW s5 (bl.bkzBase + OFF_M) = BitVec.ofNat 64 m := by
    rw [hfr5 _ (by unfold OFF_M BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_M OFF_U; omega),
        hwr4, hr3 .x11, hr2 .x11, hr1 .x11 (by decide) (by decide) (by decide), hx11]
  -- Entry bounds for ins_abs_lp
  have hc_fit : ∀ u : Fin m, -(2 ^ 62 : Int) ≤ best_c u ∧ best_c u < 2 ^ 62 := fun u => by
    have h := hc_max u; omega
  have hB_fit : ∀ r c (hr : r < k) (hc : c < k), |B ⟨r, hr⟩ ⟨c, hc⟩| < (2 : Int) ^ (64 * FP_L_B - 1) := by
    intro r c hr hc
    have hsq : rowSqQ B r hr ≤ ((2 : ℚ) ^ 508) ^ 2 :=
      (hB_sq r hr).trans (by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide))
    have h1 := entry_abs_le_of_rowSqQ hr hc (by positivity) hsq
    have h2 : |(B ⟨r, hr⟩ ⟨c, hc⟩ : ℚ)| < (2 : ℚ) ^ (64 * FP_L_B - 1) :=
      h1.trans_lt (pow_lt_pow_right₀ (by norm_num) (by unfold FP_L_B; decide))
    exact_mod_cast h2
  -- Run ins_abs_lp (`1772..1807` -> `1808`)
  obtain ⟨s6, Babs, r6, hpc6, hregs6, hmem6, hpos6, hm6, hc6, hB6, hlat6, hdet6, hbD6, hsq6, hBeq6⟩ :=
    ins_abs_lp_loop bl hstop hm26 best_c hc_fit B hB_fit m 0 B s5 (by omega) hpc5 hregs5
      hpos_s5 hm_s5 (by rw [hwr5, getReg_x0])
      (fun t => by
        rw [hmem5_s _ (by unfold BkzLayout.bestCAddr OFF_BEST_C BKZ_BETA BKZ_EXTRA_WORDS at *; omega)
            (by unfold BkzLayout.bestCAddr OFF_BEST_C OFF_RA_SUB OFF_POS OFF_M OFF_U; omega), hc_mem t]; simp)
      (fun r c hr hc => by
        have hok := bl.lay.bAddr_ok hr hc
        have hbr := bAddr_in_bRange bl.lay hr hc
        rw [hmem5_s.getS_eq hok.lt_pow64 (fun w hw h => by
              rcases h with h | h | h | h
              · unfold OFF_RA_SUB at h; omega
              · unfold OFF_POS at h; omega
              · unfold OFF_M at h; omega
              · unfold OFF_U at h; omega),
            hB_mem r c hr hc])
      (fun r c => by rw [dif_neg (by omega)])
  -- 1808..1811: ins_gcd_init (`j := m - 1`)
  obtain ⟨s7, r7, hpc7, hm7, hx28_7, hr7⟩ := call_get_bkz_base bl.lay hk1 (idx := 1808)
    (by omega) hpc6 dec_1808
    (pc_jal_bwd (idx := 1808) (off := 2095700) (target := 1445) (by decide) (by decide) (by omega) (by omega))
    hregs6
  have hregs7 := fpRegs_of_get_bkz_base hr7 hregs6
  obtain ⟨s8, r8, hpc8, hm8, hx5_8, hr8⟩ := step_ld_ex (regions := regions) (s := s7)
    (idx := 1809) (addr := bl.bkzBase + OFF_M) (by omega) hpc7 dec_1809
    (by rw [hx28_7, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hm_w.toRead.1 hm_w.toRead.2.1 hm_w.toRead.2.2 (by decide)
  have hregs8 := fpRegs_of_ne hr8 not_isSReg_x5 hregs7
  obtain ⟨s9, r9, hpc9, hm9, hx5_9, hr9⟩ := step_addi_neg1_ex (regions := regions) (s := s8)
    (idx := 1810) (rd := .x5) (a := m) (by omega) hpc8 dec_1810
    (by rw [hx5_8, rdW_of_mem_eq hm7, hm6]) (by omega) (by unfold BKZ_BETA at hm26; omega) (by decide)
  have hregs9 := fpRegs_of_ne hr9 not_isSReg_x5 hregs8
  obtain ⟨s10, r10, hpc10, hwr10, hfr10, hr10⟩ := step_sd_ex (regions := regions) (s := s9)
    (idx := 1811) (addr := bl.bkzBase + OFF_J) (by omega) hpc9 dec_1811
    (by rw [(hr9 .x28 (by decide)).trans ((hr8 .x28 (by decide)).trans hx28_7),
            show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hj_w.1 hj_w.2.1 hj_w.2.2
  have hregs10 := FPRegs.of_sregs (fun r _ => hr10 r) hregs9
  have hmem10_6 : MemExcept s6 s10 (fun a => a = bl.bkzBase + OFF_J) :=
    (MemExcept.of_mem_eq (hm9.trans (hm8.trans hm7)) _).trans (fun a ha hn => hfr10 a ha hn)
  -- Run ins_gcd_outer_loop from j = m - 1 down to 0
  let a_orig : Fin m → Nat := fun t => (best_c t).natAbs
  have hBabs_sq : ∀ r (hr : r < k), rowSqQ Babs r hr ≤ (2 : ℚ) ^ 1015 := fun r hr => by
    rw [hsq6 r hr]; exact hB_sq r hr
  obtain ⟨s11, Bf, g0, r11, hpc11, hregs11, hmem11, hpos11, hg0_iff, hBf, hlat11, hdet11, hbD11, hpre11, hcomb11, hsq11⟩ :=
    ins_gcd_outer_loop bl hm2 hstop hm26 a_orig hc_max hc_sum Babs hBabs_sq
      (m - 1) (a_orig ⟨m - 1, by omega⟩) Babs s10
      (by omega) (hc_max ⟨m - 1, by omega⟩)
      (by
        constructor
        · intro hz t ht; have hteq : t = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega); rwa [hteq]
        · intro hall; exact hall ⟨m - 1, by omega⟩ le_rfl)
      (fun col => by
        rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
        · simp
        · intro t _ hne; have : t.val ≠ m - 1 := fun h => hne (Fin.ext h); simp [show ¬(m - 1 ≤ t.val) by omega]
        · intro hm'; exact absurd (Finset.mem_univ _) hm')
      (fun _ _ => rfl)
      (fun _ _ h1 h2 => by omega)
      (fun _ => rfl)
      hpc10 hregs10
      (by rw [hmem10_6 _ (by unfold OFF_POS BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_POS OFF_J; omega), hpos6])
      (hwr10.trans hx5_9)
      (fun t _ => by
        rw [hmem10_6 _ (by unfold BkzLayout.bestCAddr OFF_BEST_C BKZ_BETA BKZ_EXTRA_WORDS at *; omega)
            (by unfold BkzLayout.bestCAddr OFF_BEST_C OFF_J; omega), hc6 t])
      (by rw [hmem10_6 _ (by unfold BkzLayout.bestCAddr OFF_BEST_C BKZ_BETA BKZ_EXTRA_WORDS at *; omega)
              (by unfold BkzLayout.bestCAddr OFF_BEST_C OFF_J; omega), hc6 ⟨m - 1, by omega⟩])
      (fun row col hr hc => by
        have hok := bl.lay.bAddr_ok hr hc
        have hbr := bAddr_in_bRange bl.lay hr hc
        rw [hmem10_6.getS_eq hok.lt_pow64 (fun w hw heq => by unfold OFF_J at heq; omega), hB6 row col hr hc])
  -- 1922..1924: ins_done (`ra := OFF_RA_SUB; ret`)
  obtain ⟨s12, r12, hpc12, hm12, hx28_12, hr12⟩ := call_get_bkz_base bl.lay hk1 (idx := 1922)
    (by omega) hpc11 dec_1922
    (pc_jal_bwd (idx := 1922) (off := 2095244) (target := 1445) (by decide) (by decide) (by omega) (by omega))
    hregs11
  have hregs12 := fpRegs_of_get_bkz_base hr12 hregs11
  have hra_11 : rdW s11 (bl.bkzBase + OFF_RA_SUB) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    have hdisj := insLoopMod_disjoint_ra_sub bl
    rw [hmem11 _ (by unfold OFF_RA_SUB BKZ_EXTRA_WORDS at *; omega) hdisj,
        hmem10_6 _ (by unfold OFF_RA_SUB BKZ_EXTRA_WORDS at *; omega) (by unfold OFF_RA_SUB OFF_J; omega),
        hmem6 _ (by unfold OFF_RA_SUB BKZ_EXTRA_WORDS at *; omega) hdisj, hra_s5]
  obtain ⟨s13, r13, hpc13, hm13, hx1_13, hr13⟩ := step_ld_ex (regions := regions) (s := s12)
    (idx := 1923) (addr := bl.bkzBase + OFF_RA_SUB) (by omega) hpc12 dec_1923
    (by rw [hx28_12, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hra_w.toRead.1 hra_w.toRead.2.1 hra_w.toRead.2.2 (by decide)
  have hregs13 := fpRegs_of_ne hr13 not_isSReg_x1 hregs12
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (s := s13)
    (idx := 1924) (target := ret) (by omega) hpc13 dec_1924
    (by rw [hx1_13, rdW_of_mem_eq hm12, hra_11]) hret
  have hregs_f := FPRegs.of_sregs (fun r _ => hrf r) hregs13
  have hmf_11 : sf.mem = s11.mem := hmf.trans (hm13.trans hm12)
  have hmem_all : MemExcept s sf (InsMod bl) :=
    (((hmem5_ins.trans (hmem6.mono fun _ h => Or.inr h)).trans
      (hmem10_6.mono fun a ha => by subst ha; right; right; right; left; simp only [InRange, OFF_POS, OFF_QDIV, OFF_J]; omega)).trans
      (hmem11.mono fun _ h => Or.inr h)).trans (MemExcept.of_mem_eq hmf_11 _)
  -- Mathematical conclusions: det ≠ 0, bD(pos+1) ≤ bD(pos) * projSqNormQ
  have hdet_sq : (Matrix.of Bf).det ^ 2 = (Matrix.of B).det ^ 2 := hdet11.trans hdet6
  have hdet_f : (Matrix.of Bf).det ≠ 0 := fun hz => by
    rw [hz] at hdet_sq; simp at hdet_sq; exact hdet (sq_eq_zero_iff.mp hdet_sq.symm)
  have hg0_ne : (g0 : Int) ≠ 0 := by
    intro hz
    have hgn : g0 = 0 := by omega
    obtain ⟨u, hu⟩ := hnz
    have := (hg0_iff.mp hgn) u
    dsimp only [a_orig] at this
    exact hu (Int.natAbs_eq_zero.mp this)
  have hpre_B : ∀ r (hr : r < pos), Bf ⟨r, by omega⟩ = B ⟨r, by omega⟩ := by
    intro r hr
    rw [hpre11 ⟨r, by omega⟩ (Or.inl hr)]
    funext col
    rw [hBeq6 ⟨r, by omega⟩ col]
    simp [show ¬(pos ≤ r) by omega]
  have hcomb_B : ∀ col : Fin k, (g0 : Int) * Bf ⟨pos, by omega⟩ col =
      ∑ t : Fin m, best_c t * B ⟨pos + t.val, by omega⟩ col := by
    intro col
    rw [hcomb11 col]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hBeq6 ⟨pos + t.val, by omega⟩ col, dif_pos (by dsimp; omega)]
    have hidx : (⟨pos + t.val - pos, by omega⟩ : Fin m) = t := Fin.ext (by dsimp; omega)
    rw [hidx]
    by_cases hneg : best_c t < 0
    · rw [if_pos hneg]
      dsimp only [a_orig]
      have : ((best_c t).natAbs : Int) = -best_c t := by omega
      rw [this]; ring
    · rw [if_neg hneg]
      dsimp only [a_orig]
      have : ((best_c t).natAbs : Int) = best_c t := by omega
      rw [this]
  have hbD_proj := bD_pos_succ_le_proj B Bf hdet hdet_f hstop (by omega) hpre_B best_c (g0 : Int) hg0_ne hcomb_B
  have hr_pre := (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)
  have hr_init := ((r7.thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo
    (GuardedRunsLe.of_exact r10)
  have hr_done := (r12.thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact rf)
  refine ⟨sf, Bf, (((((hr_pre.thenDo r6).thenDo hr_init).thenDo r11).thenDo hr_done).mono
    (by unfold cyInsert cyInsAbsLp cyInsOuter; omega)
    (by unfold cyInsert cyInsAbsLp cyInsOuter; omega)),
    hpcf, hregs_f, hmem_all,
    by rw [rdW_of_mem_eq hmf_11, hpos11],
    fun r c hr hc => by rw [getS_of_mem_eq hmf_11, hBf r c hr hc],
    sameRowLat_trans hlat11 hlat6, hdet_f,
    fun t ht => (hbD11 t ht).trans (hbD6 t), hbD_proj, hsq11⟩

end HermiteSVP.Gen
