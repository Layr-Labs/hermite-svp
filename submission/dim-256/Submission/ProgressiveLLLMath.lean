import Submission.LLLMathGen3

section _mod_Submission_GenFPEuclidPrimal

/-!
# Verified Row Operations & Primal Block Euclid (`GenFPEuclidPrimal`)

100% parameter-invariant across all Layer 2 Dual-BKZ tracks (`dim-64..dim-1024`):
1. `SameRowBlock` algebra for row swaps and row add-mul inside `[a, a + q)`.
2. Exact conservation law `Φ(u, M) = ∑ |u[t]| * M[t]` and halving bound `2 * (A % B) < A`.
3. `run_db_row_swap` (`1822..1835`): exact word-by-word swap of two `B`-rows.
4. `run_db_row_addmul` (`1836..1906`): exact signed `B[dst][c] += q * B[src][c]` (`c = 0..k-1`).
5. `run_fp_euclid_primal` (`1907..2015`): unimodular insertion placing a primitive divisor of
   `∑ bestX[t] * B[a + t]` into row `B[a]` while proving `SameRowBlock a q B_init B_final`
   and universal entry bound `|B_final[r][c]| ≤ Φ_init`.
-/

namespace HermiteSVP.Gen

open scoped BigOperators Classical
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPDBKZ

-- =====================================================================
-- 1. Row-Update Algebra & `SameRowBlock` Composition Lemmas
-- =====================================================================

/-- Row-swapped basis function. -/
def swapRow (B : Nat → Nat → Int) (r1 r2 : Nat) (r c : Nat) : Int :=
  if r = r1 then B r2 c else if r = r2 then B r1 c else B r c

/-- Row add-mul basis function (`B'[dst] = B[dst] + q * B[src]`). -/
def addmulRow (B : Nat → Nat → Int) (dst src : Nat) (q : Int) (r c : Nat) : Int :=
  if r = dst then B dst c + q * B src c else B r c

/-- Convert `Nat → Nat → Int` row basis to `Fin k → Fin k → ℤ`. -/
def toFinRow (k : Nat) (B : Nat → Nat → Int) : Fin k → Fin k → ℤ :=
  fun i c => B i.val c.val

theorem sameRowBlock_refl {n a q : Nat} (R : Fin n → Fin n → ℤ) :
    SameRowBlock a q R R where
  sameLat := ⟨fun i => ⟨fun j => if i = j then 1 else 0, fun r => by simp⟩,
              fun i => ⟨fun j => if i = j then 1 else 0, fun r => by simp⟩⟩
  fixLeft := fun _ _ => rfl
  fixRight := fun _ _ => rfl
  spanBlock := fun i _ hi =>
    ⟨fun j => if i = j then 1 else 0,
     fun j hj => by
       have hne : i ≠ j := fun h => by subst h; omega
       simp [hne],
     fun r => by simp⟩

theorem sameRowBlock_trans {n a q : Nat} {R1 R2 R3 : Fin n → Fin n → ℤ}
    (h12 : SameRowBlock a q R1 R2) (h23 : SameRowBlock a q R2 R3) :
    SameRowBlock a q R1 R3 where
  sameLat :=
    ⟨fun i => by
        obtain ⟨c, hc⟩ := h23.sameLat.1 i
        choose d hd using h12.sameLat.1
        refine ⟨fun l => ∑ j : Fin n, c j * d j l, fun r => ?_⟩
        rw [hc r]
        simp_rw [hd _ r, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring,
     fun i => by
        obtain ⟨c, hc⟩ := h12.sameLat.2 i
        choose d hd using h23.sameLat.2
        refine ⟨fun l => ∑ j : Fin n, c j * d j l, fun r => ?_⟩
        rw [hc r]
        simp_rw [hd _ r, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring⟩
  fixLeft := fun i hi => (h23.fixLeft i hi).trans (h12.fixLeft i hi)
  fixRight := fun i hi => (h23.fixRight i hi).trans (h12.fixRight i hi)
  spanBlock := fun i h1 h2 => by
    obtain ⟨c, hc0, hc⟩ := h23.spanBlock i h1 h2
    have hrow : ∀ j : Fin n, j.val < a + q →
        ∃ d : Fin n → ℤ, (∀ l : Fin n, a + q ≤ l.val → d l = 0) ∧
          ∀ r : Fin n, R2 j r = ∑ l : Fin n, d l * R1 l r := fun j hj => by
      by_cases hlt : j.val < a
      · refine ⟨fun l => if j = l then 1 else 0,
          fun l hl => by
            have hne : j ≠ l := fun h => by subst h; omega
            simp [hne],
          fun r => by rw [h12.fixLeft j hlt]; simp⟩
      · exact h12.spanBlock j (by omega) hj
    let d : Fin n → Fin n → ℤ := fun j l =>
      if hj : j.val < a + q then (Classical.choose (hrow j hj)) l else 0
    refine ⟨fun l => ∑ j : Fin n, c j * d j l, fun l hl => ?_, fun r => ?_⟩
    · refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j.val < a + q
      · have hdl : d j l = 0 := by
          simp only [d, dif_pos hj]
          exact (Classical.choose_spec (hrow j hj)).1 l hl
        rw [hdl, mul_zero]
      · rw [hc0 j (by omega), zero_mul]
    · rw [hc r]
      have hterm : ∀ j : Fin n, c j * R2 j r = ∑ l : Fin n, c j * d j l * R1 l r := fun j => by
        by_cases hj : j.val < a + q
        · have hspec := (Classical.choose_spec (hrow j hj)).2 r
          rw [hspec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [d, dif_pos hj]; ring
        · rw [hc0 j (by omega), zero_mul]
          exact (Finset.sum_eq_zero fun l _ => by simp [hc0 j (by omega)]).symm
      simp_rw [hterm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => (Finset.sum_mul ..).symm

theorem sameRowBlock_swap {k a q r1 r2 : Nat} {B : Nat → Nat → Int}
    (ha1 : a ≤ r1) (hr1 : r1 < a + q) (hr1k : r1 < k)
    (ha2 : a ≤ r2) (hr2 : r2 < a + q) (hr2k : r2 < k) :
    SameRowBlock a q (toFinRow k B) (toFinRow k (swapRow B r1 r2)) where
  sameLat :=
    ⟨fun i => by
        let idx : Fin k :=
          if i.val = r1 then ⟨r2, hr2k⟩ else if i.val = r2 then ⟨r1, hr1k⟩ else i
        refine ⟨fun j => if idx = j then 1 else 0, fun c => ?_⟩
        simp only [toFinRow, swapRow, idx]
        split_ifs <;> simp,
     fun i => by
        let idx : Fin k :=
          if i.val = r1 then ⟨r2, hr2k⟩ else if i.val = r2 then ⟨r1, hr1k⟩ else i
        refine ⟨fun j => if idx = j then 1 else 0, fun c => ?_⟩
        rw [Finset.sum_eq_single idx]
        · simp only [↓reduceIte, one_mul, toFinRow, swapRow, idx]
          by_cases h1 : i.val = r1
          · rw [if_pos h1]; dsimp only
            by_cases h21 : r2 = r1
            · rw [if_pos h21, h1, ← h21]
            · rw [if_neg h21, if_pos rfl, h1]
          · rw [if_neg h1]
            by_cases h2 : i.val = r2
            · rw [if_pos h2]; dsimp only; rw [if_pos rfl, h2]
            · rw [if_neg h2, if_neg h1, if_neg h2]
        · intro x _ hx; dsimp only; rw [if_neg (Ne.symm hx), zero_mul]
        · intro h; exact absurd (Finset.mem_univ idx) h⟩
  fixLeft := fun i hi => by
    funext c; simp only [toFinRow, swapRow]
    rw [if_neg (by omega), if_neg (by omega)]
  fixRight := fun i hi => by
    funext c; simp only [toFinRow, swapRow]
    rw [if_neg (by omega), if_neg (by omega)]
  spanBlock := fun i _ hi => by
    let idx : Fin k :=
      if i.val = r1 then ⟨r2, hr2k⟩ else if i.val = r2 then ⟨r1, hr1k⟩ else i
    refine ⟨fun j => if idx = j then 1 else 0, fun j hj => ?_, fun c => ?_⟩
    · have hlt : idx.val < a + q := by
        simp only [idx]; split_ifs <;> omega
      have hne : idx ≠ j := fun h => by subst h; omega
      simp [hne]
    · simp only [toFinRow, swapRow, idx]
      split_ifs <;> simp

theorem sameRowBlock_addmul {k a q dst src : Nat} {qv : Int} {B : Nat → Nat → Int}
    (hd1 : a ≤ dst) (hd2 : dst < a + q) (hdk : dst < k)
    (hs1 : a ≤ src) (hs2 : src < a + q) (hsk : src < k) (hne : dst ≠ src) :
    SameRowBlock a q (toFinRow k B) (toFinRow k (addmulRow B dst src qv)) where
  sameLat :=
    ⟨fun i => by
        by_cases hi : i.val = dst
        · refine ⟨fun j => (if j.val = dst then 1 else 0) + (if j.val = src then qv else 0), fun c => ?_⟩
          simp only [toFinRow, addmulRow, hi, if_true]
          simp_rw [add_mul, ite_mul, one_mul, zero_mul]
          rw [Finset.sum_add_distrib]
          have hfd : ∑ x : Fin k, (if x.val = dst then B x.val c.val else 0) = B dst c.val := by
            rw [Finset.sum_eq_single ⟨dst, hdk⟩]
            · simp
            · intro b _ hb; rw [if_neg (fun h => hb (Fin.ext h))]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hfs : ∑ x : Fin k, (if x.val = src then qv * B x.val c.val else 0) = qv * B src c.val := by
            rw [Finset.sum_eq_single ⟨src, hsk⟩]
            · simp
            · intro b _ hb; rw [if_neg (fun h => hb (Fin.ext h))]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hfd, hfs]
        · refine ⟨fun j => if i = j then 1 else 0, fun c => ?_⟩
          simp [toFinRow, addmulRow, hi],
     fun i => by
        by_cases hi : i.val = dst
        · refine ⟨fun j => (if j.val = dst then 1 else 0) + (if j.val = src then -qv else 0), fun c => ?_⟩
          simp only [toFinRow, addmulRow, hi, if_true]
          simp_rw [add_mul, ite_mul, one_mul, zero_mul]
          rw [Finset.sum_add_distrib]
          have hfd : ∑ x : Fin k, (if x.val = dst then (if x.val = dst then B dst c.val + qv * B src c.val else B x.val c.val) else 0) =
              B dst c.val + qv * B src c.val := by
            rw [Finset.sum_eq_single ⟨dst, hdk⟩]
            · simp
            · intro b _ hb; rw [if_neg (fun h => hb (Fin.ext h))]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hfs : ∑ x : Fin k, (if x.val = src then -qv * (if x.val = dst then B dst c.val + qv * B src c.val else B x.val c.val) else 0) =
              -qv * B src c.val := by
            rw [Finset.sum_eq_single ⟨src, hsk⟩]
            · simp [hne.symm]
            · intro b _ hb; rw [if_neg (fun h => hb (Fin.ext h))]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hfd, hfs]; ring
        · refine ⟨fun j => if i = j then 1 else 0, fun c => ?_⟩
          rw [Finset.sum_eq_single i]
          · simp [toFinRow, addmulRow, hi]
          · intro x _ hx; dsimp only; rw [if_neg (Ne.symm hx), zero_mul]
          · intro h; exact absurd (Finset.mem_univ i) h⟩
  fixLeft := fun i hi => by
    funext c; simp only [toFinRow, addmulRow]; rw [if_neg (by omega)]
  fixRight := fun i hi => by
    funext c; simp only [toFinRow, addmulRow]; rw [if_neg (by omega)]
  spanBlock := fun i _ hi => by
    by_cases hid : i.val = dst
    · refine ⟨fun j => (if j.val = dst then 1 else 0) + (if j.val = src then qv else 0),
        fun j hj => by dsimp only; rw [if_neg (by omega), if_neg (by omega), add_zero], fun c => ?_⟩
      simp only [toFinRow, addmulRow, hid, if_true]
      simp_rw [add_mul, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_add_distrib]
      have hfd : ∑ x : Fin k, (if x.val = dst then B x.val c.val else 0) = B dst c.val := by
        rw [Finset.sum_eq_single ⟨dst, hdk⟩]
        · simp
        · intro b _ hb; rw [if_neg (fun h => hb (Fin.ext h))]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hfs : ∑ x : Fin k, (if x.val = src then qv * B x.val c.val else 0) = qv * B src c.val := by
        rw [Finset.sum_eq_single ⟨src, hsk⟩]
        · simp
        · intro b _ hb; rw [if_neg (fun h => hb (Fin.ext h))]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hfd, hfs]
    · refine ⟨fun j => if i = j then 1 else 0,
        fun j hj => by
          have hne_ij : i ≠ j := fun h => by subst h; omega
          simp [hne_ij],
        fun c => by simp [toFinRow, addmulRow, hid]⟩

-- =====================================================================
-- 2. Primal Euclid Halving & Exact Conservation Law
-- =====================================================================

/-- Exact halving for truncating division: for any `0 < b ≤ a`, `2 * (a % b) < a`. -/
theorem two_mul_mod_lt {a b : Nat} (hb : 0 < b) (hle : b ≤ a) : 2 * (a % b) < a := by
  have h1 := Nat.mod_lt a hb
  have h2 := Nat.div_add_mod a b
  by_cases hq : a / b = 1
  · rw [hq, mul_one] at h2; omega
  · have hge2 : 2 ≤ a / b := by
      have : 1 ≤ a / b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
      omega
    have : 2 * b ≤ b * (a / b) := by nlinarith
    omega

/-- Signed truncating quotient matching RV64IM `DIVU + XOR-sign`:
`truncQ ur um = sign(ur * um) * (|ur| / |um|)`. -/
def truncQ (ur um : Int) : Int :=
  let qa : Int := (ur.natAbs / um.natAbs : Nat)
  if (ur < 0 ∧ 0 ≤ um) ∨ (0 ≤ ur ∧ um < 0) then -qa else qa

theorem truncQ_spec {ur um : Int} (hum : um ≠ 0) (hle : um.natAbs ≤ ur.natAbs) :
    let q := truncQ ur um
    let rem := ur - q * um
    q.natAbs = ur.natAbs / um.natAbs ∧
    rem.natAbs = ur.natAbs % um.natAbs ∧
    ur.natAbs = q.natAbs * um.natAbs + rem.natAbs ∧
    2 * rem.natAbs < ur.natAbs := by
  have hbm : 0 < um.natAbs := Int.natAbs_pos.mpr hum
  have hdm := Nat.div_add_mod ur.natAbs um.natAbs
  have hrem_lt := two_mul_mod_lt hbm hle
  unfold truncQ
  dsimp only
  have hqa_abs : (↑(ur.natAbs / um.natAbs) : Int).natAbs = ur.natAbs / um.natAbs := Int.natAbs_natCast _
  have hneg_abs : (-(↑(ur.natAbs / um.natAbs) : Int)).natAbs = ur.natAbs / um.natAbs := by
    rw [Int.natAbs_neg, Int.natAbs_natCast]
  have hrem_abs : (↑(ur.natAbs % um.natAbs) : Int).natAbs = ur.natAbs % um.natAbs := Int.natAbs_natCast _
  have hrem_neg_abs : (-(↑(ur.natAbs % um.natAbs) : Int)).natAbs = ur.natAbs % um.natAbs := by
    rw [Int.natAbs_neg, Int.natAbs_natCast]
  have hdm_comm : ur.natAbs = ur.natAbs / um.natAbs * um.natAbs + ur.natAbs % um.natAbs := by
    rw [Nat.mul_comm]; exact hdm.symm
  have hdm_int : (um.natAbs : Int) * (↑(ur.natAbs / um.natAbs) : Int) + (↑(ur.natAbs % um.natAbs) : Int) = (ur.natAbs : Int) := by
    exact_mod_cast hdm
  by_cases hu : 0 ≤ ur <;> by_cases hv : 0 ≤ um
  · have hcond : ¬((ur < 0 ∧ 0 ≤ um) ∨ (0 ≤ ur ∧ um < 0)) := by omega
    rw [if_neg hcond]
    have h1 : (ur.natAbs : Int) = ur := Int.natAbs_of_nonneg hu
    have h2 : (um.natAbs : Int) = um := Int.natAbs_of_nonneg hv
    have hsub : ur - (↑(ur.natAbs / um.natAbs) : Int) * um = (↑(ur.natAbs % um.natAbs) : Int) := by
      have h3 := hdm_int; rw [h1, h2, mul_comm] at h3; linarith
    rw [hsub, hqa_abs, hrem_abs]; exact ⟨rfl, rfl, hdm_comm, hrem_lt⟩
  · have hcond : (ur < 0 ∧ 0 ≤ um) ∨ (0 ≤ ur ∧ um < 0) := Or.inr ⟨hu, by omega⟩
    rw [if_pos hcond]
    have h1 : (ur.natAbs : Int) = ur := Int.natAbs_of_nonneg hu
    have h2 : (um.natAbs : Int) = -um := by omega
    have hsub : ur - -(↑(ur.natAbs / um.natAbs) : Int) * um = (↑(ur.natAbs % um.natAbs) : Int) := by
      have h3 := hdm_int; rw [h1, h2] at h3; have hmc : (-um) * (↑(ur.natAbs / um.natAbs) : Int) = -(↑(ur.natAbs / um.natAbs) : Int) * um := by ring
      rw [hmc] at h3; linarith
    rw [hsub, hneg_abs, hrem_abs]; exact ⟨rfl, rfl, hdm_comm, hrem_lt⟩
  · have hcond : (ur < 0 ∧ 0 ≤ um) ∨ (0 ≤ ur ∧ um < 0) := Or.inl ⟨by omega, hv⟩
    rw [if_pos hcond]
    have h1 : (ur.natAbs : Int) = -ur := by omega
    have h2 : (um.natAbs : Int) = um := Int.natAbs_of_nonneg hv
    have hsub : ur - -(↑(ur.natAbs / um.natAbs) : Int) * um = -(↑(ur.natAbs % um.natAbs) : Int) := by
      have h3 := hdm_int; rw [h1, h2, mul_comm] at h3; linarith
    rw [hsub, hneg_abs, hrem_neg_abs]; exact ⟨rfl, rfl, hdm_comm, hrem_lt⟩
  · have hcond : ¬((ur < 0 ∧ 0 ≤ um) ∨ (0 ≤ ur ∧ um < 0)) := by omega
    rw [if_neg hcond]
    have h1 : (ur.natAbs : Int) = -ur := by omega
    have h2 : (um.natAbs : Int) = -um := by omega
    have hsub : ur - (↑(ur.natAbs / um.natAbs) : Int) * um = -(↑(ur.natAbs % um.natAbs) : Int) := by
      have h3 := hdm_int; rw [h1, h2] at h3; have hmc : (-um) * (↑(ur.natAbs / um.natAbs) : Int) = -((↑(ur.natAbs / um.natAbs) : Int) * um) := by ring
      rw [hmc] at h3; linarith
    rw [hsub, hqa_abs, hrem_neg_abs]; exact ⟨rfl, rfl, hdm_comm, hrem_lt⟩

-- =====================================================================
-- 3. Verified `db_row_swap` (`1822..1835`) & `db_row_addmul` (`1836..1906`)
-- =====================================================================

def cyDbRowSwap (k : Nat) : Nat := 14 + 9 * (k * FP_L_B)

def cyDbRowAddmul (k : Nat) : Nat :=
  16 + k * (58 + (3 + 8 * FP_L_B) + (4 + 15 * FP_L_B) + (4 + 15 * FP_L_B))

private theorem bv64_slt_of_nat_lt63_ep {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true ↔ a < b := by
  rw [BitVec.slt_iff_toInt_lt, ← bv64_ofInt_natCast, ← bv64_ofInt_natCast,
      bv64_toInt_ofInt (by omega) (by omega), bv64_toInt_ofInt (by omega) (by omega)]
  exact Int.ofNat_lt

private theorem dbrs_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {r1 r2 ret : Nat}
    (hr1 : r1 < k) (hr2 : r2 < k) (hne : r1 ≠ r2)
    (hb_lt63 : lay.bBase + k * lay.bStride < 2 ^ 63)
    (hret : 4096 + 4 * ret < 2 ^ 64) :
    ∀ (rem j : Nat) (s : State),
      j + rem = k * FP_L_B →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_dbrs_lp) →
      FPRegs lay s →
      s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) →
      s.getReg .x5 = BitVec.ofNat 64 (lay.bBase + r1 * lay.bStride + 8 * j) →
      s.getReg .x6 = BitVec.ofNat 64 (lay.bBase + r2 * lay.bStride + 8 * j) →
      s.getReg .x7 = BitVec.ofNat 64 (lay.bBase + r1 * lay.bStride + lay.bStride) →
      ∃ sf : State,
        GuardedRunsLe regions s sf (2 + 9 * rem) (2 + 9 * rem) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        FPRegs lay sf ∧
        MemExcept s sf (fun a =>
          InRange a (lay.bBase + r1 * lay.bStride + 8 * j) (lay.bBase + r1 * lay.bStride + lay.bStride) ∨
          InRange a (lay.bBase + r2 * lay.bStride + 8 * j) (lay.bBase + r2 * lay.bStride + lay.bStride)) ∧
        (∀ t < rem,
          rdW sf (lay.bBase + r1 * lay.bStride + 8 * (j + t)) =
            rdW s (lay.bBase + r2 * lay.bStride + 8 * (j + t)) ∧
          rdW sf (lay.bBase + r2 * lay.bStride + 8 * (j + t)) =
            rdW s (lay.bBase + r1 * lay.bStride + 8 * (j + t))) := by
  have hrow1_ok : BufOk regions (lay.bBase + r1 * lay.bStride) (k * FP_L_B) true := by
    have hmul : r1 * (k * FP_L_B) + k * FP_L_B ≤ k * k * FP_L_B := by
      have : r1 * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr1
      have h1 : (r1 * k + k) * FP_L_B ≤ (k * k) * FP_L_B := Nat.mul_le_mul_right FP_L_B this
      linarith
    have h := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + r1 * (k * FP_L_B)) (n := k * FP_L_B) (by omega)
    rwa [show lay.sb + 8 * (32 + 21 * FP_L_W + r1 * (k * FP_L_B)) = lay.bBase + r1 * lay.bStride by
      simp [FPLayout.bBase, FPLayout.bStride, FPLayout.tb]; ring] at h
  have hrow2_ok : BufOk regions (lay.bBase + r2 * lay.bStride) (k * FP_L_B) true := by
    have hmul : r2 * (k * FP_L_B) + k * FP_L_B ≤ k * k * FP_L_B := by
      have : r2 * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr2
      have h1 : (r2 * k + k) * FP_L_B ≤ (k * k) * FP_L_B := Nat.mul_le_mul_right FP_L_B this
      linarith
    have h := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + r2 * (k * FP_L_B)) (n := k * FP_L_B) (by omega)
    rwa [show lay.sb + 8 * (32 + 21 * FP_L_W + r2 * (k * FP_L_B)) = lay.bBase + r2 * lay.bStride by
      simp [FPLayout.bBase, FPLayout.bStride, FPLayout.tb]; ring] at h
  have hlt63_1 : lay.bBase + r1 * lay.bStride + lay.bStride < 2 ^ 63 := by
    have hmul : r1 * lay.bStride + lay.bStride ≤ k * lay.bStride := by
      have : (r1 + 1) * lay.bStride ≤ k * lay.bStride := Nat.mul_le_mul_right _ hr1
      linarith
    omega
  have hlt63_2 : lay.bBase + r2 * lay.bStride + lay.bStride < 2 ^ 63 := by
    have hmul : r2 * lay.bStride + lay.bStride ≤ k * lay.bStride := by
      have : (r2 + 1) * lay.bStride ≤ k * lay.bStride := Nat.mul_le_mul_right _ hr2
      linarith
    omega
  have hstr : 8 * (k * FP_L_B) = lay.bStride := by simp [FPLayout.bStride]; ring
  intro rem
  induction rem with
  | zero =>
    intro j s hj hpc hregs hra hx5 hx6 hx7
    have hge : ¬ BitVec.slt (s.getReg .x5) (s.getReg .x7) := by
      rw [hx5, hx7, bv64_slt_of_nat_lt63_ep (by omega) hlt63_1]; omega
    obtain ⟨s1, r1s, hpc1, hm1, hr1s⟩ := step_bge_ex (idx := 1827) (target := 1835)
      (by omega) hpc dec_1827 (Or.inl ⟨hge, pc_branch_fwd (off := 32) (by decide) (by omega)⟩)
    obtain ⟨s2, r2s, hpc2, hm2, hr2s⟩ := step_ret_ex (idx := 1835) (target := ret)
      (by omega) hpc1 dec_1835 ((hr1s .x1).trans hra) hret
    exact ⟨s2, ((GuardedRunsLe.of_exact r1s).thenDo (GuardedRunsLe.of_exact r2s)).mono (by omega) (by omega),
      hpc2, FPRegs.of_sregs (fun r _ => (hr2s r).trans (hr1s r)) hregs,
      MemExcept.of_mem_eq (hm2.trans hm1) _, fun t ht => by omega⟩
  | succ rem' ih =>
    intro j s hj hpc hregs hra hx5 hx6 hx7
    have hlt_j : j < k * FP_L_B := by omega
    have hlt_b : BitVec.slt (s.getReg .x5) (s.getReg .x7) = true := by
      rw [hx5, hx7, bv64_slt_of_nat_lt63_ep (by omega) hlt63_1]; omega
    have hw1 := hrow1_ok.word hlt_j
    have hw2 := hrow2_ok.word hlt_j
    have hdisj_addr : lay.bBase + r1 * lay.bStride + 8 * j ≠ lay.bBase + r2 * lay.bStride + 8 * j := by
      intro hc
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : r1 * lay.bStride + lay.bStride ≤ r2 * lay.bStride := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
        omega
      · have : r2 * lay.bStride + lay.bStride ≤ r1 * lay.bStride := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hgt
        omega
    obtain ⟨s1, r1s, hpc1, hm1, hr1s⟩ := step_bge_ex (idx := 1827) (target := 1828)
      (by omega) hpc dec_1827 (Or.inr ⟨hlt_b, rfl⟩)
    obtain ⟨s2, r2s, hpc2, hm2, hx28_2, hr2s⟩ := step_ld_ex (idx := 1828)
      (addr := lay.bBase + r1 * lay.bStride + 8 * j) (by omega) hpc1 dec_1828
      (by rw [hr1s .x5, hx5, sext12_zero, BitVec.add_zero]) hw1.1 hw1.2.1 (hrow1_ok.toRead.word hlt_j).2.2 (by decide)
    obtain ⟨s3, r3s, hpc3, hm3, hx29_3, hr3s⟩ := step_ld_ex (idx := 1829)
      (addr := lay.bBase + r2 * lay.bStride + 8 * j) (by omega) hpc2 dec_1829
      (by rw [hr2s .x6 (by decide), hr1s .x6, hx6, sext12_zero, BitVec.add_zero])
      hw2.1 hw2.2.1 (hrow2_ok.toRead.word hlt_j).2.2 (by decide)
    obtain ⟨s4, r4s, hpc4, hsd4_eq, hsd4_ne, hr4s⟩ := step_sd_ex (idx := 1830)
      (addr := lay.bBase + r1 * lay.bStride + 8 * j) (by omega) hpc3 dec_1830
      (by rw [hr3s .x5 (by decide), hr2s .x5 (by decide), hr1s .x5, hx5, sext12_zero, BitVec.add_zero])
      hw1.1 hw1.2.1 hw1.2.2
    obtain ⟨s5, r5s, hpc5, hsd5_eq, hsd5_ne, hr5s⟩ := step_sd_ex (idx := 1831)
      (addr := lay.bBase + r2 * lay.bStride + 8 * j) (by omega) hpc4 dec_1831
      (by rw [hr4s .x6, hr3s .x6 (by decide), hr2s .x6 (by decide), hr1s .x6, hx6, sext12_zero, BitVec.add_zero])
      hw2.1 hw2.2.1 hw2.2.2
    obtain ⟨s6, r6s, hpc6, hm6, hx5_6, hr6s⟩ := step_addi_nat_ex (idx := 1832) (off := 8)
      (by omega) hpc5 dec_1832
      (by rw [hr5s .x5, hr4s .x5, hr3s .x5 (by decide), hr2s .x5 (by decide), hr1s .x5, hx5])
      (by decide) rfl (by decide)
    obtain ⟨s7, r7s, hpc7, hm7, hx6_7, hr7s⟩ := step_addi_nat_ex (idx := 1833) (off := 8)
      (by omega) hpc6 dec_1833
      (by rw [hr6s .x6 (by decide), hr5s .x6, hr4s .x6, hr3s .x6 (by decide), hr2s .x6 (by decide), hr1s .x6, hx6])
      (by decide) rfl (by decide)
    obtain ⟨s8, r8s, hpc8, hm8, hr8s⟩ := step_j_ex (idx := 1834) (target := lbl_dbrs_lp)
      (by omega) hpc7 dec_1834 (pc_jal_bwd (off := 2097124) (by decide) (by decide) (by omega) (by simp [lbl_dbrs_lp]))
    have hregs8 : FPRegs lay s8 := FPRegs.of_sregs (fun r hr => by
      have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h6 : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h28 : r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h29 : r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr8s r).trans ((hr7s r h6).trans ((hr6s r h5).trans ((hr5s r).trans
        ((hr4s r).trans ((hr3s r h29).trans ((hr2s r h28).trans (hr1s r)))))))) hregs
    have hmem_step : MemExcept s s8 (fun a =>
        a = lay.bBase + r1 * lay.bStride + 8 * j ∨ a = lay.bBase + r2 * lay.bStride + 8 * j) := fun a ha hne_a => by
      have h1 : a ≠ lay.bBase + r1 * lay.bStride + 8 * j := fun h => hne_a (Or.inl h)
      have h2 : a ≠ lay.bBase + r2 * lay.bStride + 8 * j := fun h => hne_a (Or.inr h)
      rw [rdW_of_mem_eq (hm8.trans (hm7.trans hm6)), hsd5_ne a ha h2, hsd4_ne a ha h1,
          rdW_of_mem_eq (hm3.trans (hm2.trans hm1))]
    have hw_j1 : rdW s8 (lay.bBase + r1 * lay.bStride + 8 * j) = rdW s (lay.bBase + r2 * lay.bStride + 8 * j) := by
      rw [rdW_of_mem_eq (hm8.trans (hm7.trans hm6)), hsd5_ne _ (by omega) hdisj_addr,
          hsd4_eq, hx29_3, rdW_of_mem_eq (hm2.trans hm1)]
    have hw_j2 : rdW s8 (lay.bBase + r2 * lay.bStride + 8 * j) = rdW s (lay.bBase + r1 * lay.bStride + 8 * j) := by
      rw [rdW_of_mem_eq (hm8.trans (hm7.trans hm6)), hsd5_eq, hr4s .x28, hr3s .x28 (by decide),
          hx28_2, rdW_of_mem_eq hm1]
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hswapf⟩ := ih (j + 1) s8 (by omega) hpc8 hregs8
      (by rw [hr8s .x1, hr7s .x1 (by decide), hr6s .x1 (by decide), hr5s .x1, hr4s .x1,
              hr3s .x1 (by decide), hr2s .x1 (by decide), hr1s .x1, hra])
      (by rw [hr8s .x5, hr7s .x5 (by decide), hx5_6, show lay.bBase + r1 * lay.bStride + 8 * j + 8 =
            lay.bBase + r1 * lay.bStride + 8 * (j + 1) by ring])
      (by rw [hr8s .x6, hx6_7, show lay.bBase + r2 * lay.bStride + 8 * j + 8 =
            lay.bBase + r2 * lay.bStride + 8 * (j + 1) by ring])
      (by rw [hr8s .x7, hr7s .x7 (by decide), hr6s .x7 (by decide), hr5s .x7, hr4s .x7,
              hr3s .x7 (by decide), hr2s .x7 (by decide), hr1s .x7, hx7])
    have r_iter : GuardedRunsLe regions s s8 9 9 :=
      ((((((((GuardedRunsLe.of_exact r1s).thenDo (GuardedRunsLe.of_exact r2s)).thenDo
        (GuardedRunsLe.of_exact r3s)).thenDo (GuardedRunsLe.of_exact r4s)).thenDo
        (GuardedRunsLe.of_exact r5s)).thenDo (GuardedRunsLe.of_exact r6s)).thenDo
        (GuardedRunsLe.of_exact r7s)).thenDo (GuardedRunsLe.of_exact r8s)).mono (by omega) (by omega)
    refine ⟨sf, (r_iter.thenDo rf).mono (by omega) (by omega), hpcf, hregsf, ?_, ?_⟩
    · exact (hmem_step.mono fun a ha => by
        unfold InRange; rcases ha with rfl | rfl
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩).trans
        (hmemf.mono fun a ha => by
          unfold InRange at ha ⊢; rcases ha with h | h
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inr ⟨by omega, by omega⟩)
    · intro t ht
      cases t with
      | zero =>
        simp only [Nat.add_zero]
        have hdisj1 : ¬ (InRange (lay.bBase + r1 * lay.bStride + 8 * j)
            (lay.bBase + r1 * lay.bStride + 8 * (j + 1)) (lay.bBase + r1 * lay.bStride + lay.bStride) ∨
            InRange (lay.bBase + r1 * lay.bStride + 8 * j)
            (lay.bBase + r2 * lay.bStride + 8 * (j + 1)) (lay.bBase + r2 * lay.bStride + lay.bStride)) := by
          unfold InRange; rintro (h | h)
          · omega
          · rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : r1 * lay.bStride + lay.bStride ≤ r2 * lay.bStride := by
                rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
              omega
            · have : r2 * lay.bStride + lay.bStride ≤ r1 * lay.bStride := by
                rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hgt
              omega
        have hdisj2 : ¬ (InRange (lay.bBase + r2 * lay.bStride + 8 * j)
            (lay.bBase + r1 * lay.bStride + 8 * (j + 1)) (lay.bBase + r1 * lay.bStride + lay.bStride) ∨
            InRange (lay.bBase + r2 * lay.bStride + 8 * j)
            (lay.bBase + r2 * lay.bStride + 8 * (j + 1)) (lay.bBase + r2 * lay.bStride + lay.bStride)) := by
          unfold InRange; rintro (h | h)
          · rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : r1 * lay.bStride + lay.bStride ≤ r2 * lay.bStride := by
                rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
              omega
            · have : r2 * lay.bStride + lay.bStride ≤ r1 * lay.bStride := by
                rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hgt
              omega
          · omega
        exact ⟨(hmemf _ (by omega) hdisj1).trans hw_j1, (hmemf _ (by omega) hdisj2).trans hw_j2⟩
      | succ t' =>
        have hstep := hswapf t' (by omega)
        have heq_idx : j + (t' + 1) = j + 1 + t' := by omega
        rw [heq_idx]
        have hne1 : ¬ (lay.bBase + r1 * lay.bStride + 8 * (j + 1 + t') = lay.bBase + r1 * lay.bStride + 8 * j ∨
            lay.bBase + r1 * lay.bStride + 8 * (j + 1 + t') = lay.bBase + r2 * lay.bStride + 8 * j) := by
          rintro (h | h)
          · omega
          · rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : r1 * lay.bStride + lay.bStride ≤ r2 * lay.bStride := by
                rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
              omega
            · have : r2 * lay.bStride + lay.bStride ≤ r1 * lay.bStride := by
                rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hgt
              omega
        have hne2 : ¬ (lay.bBase + r2 * lay.bStride + 8 * (j + 1 + t') = lay.bBase + r1 * lay.bStride + 8 * j ∨
            lay.bBase + r2 * lay.bStride + 8 * (j + 1 + t') = lay.bBase + r2 * lay.bStride + 8 * j) := by
          rintro (h | h)
          · rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : r1 * lay.bStride + lay.bStride ≤ r2 * lay.bStride := by
                rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
              omega
            · have : r2 * lay.bStride + lay.bStride ≤ r1 * lay.bStride := by
                rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hgt
              omega
          · omega
        exact ⟨hstep.1.trans (hmem_step _ (by omega) hne2), hstep.2.trans (hmem_step _ (by omega) hne1)⟩

/-- Verified `db_row_swap` (`1822..1835`): swaps rows `r1 ≠ r2` in `B`, touching ONLY those two rows. -/
theorem run_db_row_swap {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (B : Nat → Nat → Int) {r1 r2 ret : Nat} {s : State}
    (hr1 : r1 < k) (hr2 : r2 < k) (hne : r1 ≠ r2)
    (hb_lt63 : lay.bBase + k * lay.bStride < 2 ^ 63)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_row_swap))
    (hregs : FPRegs lay s)
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 r1)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 r2)
    (hB : ∀ r < k, ∀ c < k, getS s (lay.bAddr r c) FP_L_B = B r c) :
    ∃ sf : State,
      GuardedRunsLe regions s sf (cyDbRowSwap k) (cyDbRowSwap k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs lay sf ∧
      MemExcept s sf (fun a =>
        InRange a (lay.bBase + r1 * lay.bStride) (lay.bBase + r1 * lay.bStride + lay.bStride) ∨
        InRange a (lay.bBase + r2 * lay.bStride) (lay.bBase + r2 * lay.bStride + lay.bStride)) ∧
      (∀ r < k, ∀ c < k, getS sf (lay.bAddr r c) FP_L_B = swapRow B r1 r2 r c) := by
  obtain ⟨s1, r1s, hpc1, hm1, hx5_1, hr1s⟩ := step_mul_nat_ex (idx := 1822) (by omega) hpc dec_1822
    hx10 hregs.hx27 (by decide)
  obtain ⟨s2, r2s, hpc2, hm2, hx5_2, hr2s⟩ := step_add_nat_ex (idx := 1823) (by omega) hpc1 dec_1823
    ((hr1s .x19 (by decide)).trans hregs.hx19) hx5_1 (by decide)
  obtain ⟨s3, r3s, hpc3, hm3, hx6_3, hr3s⟩ := step_mul_nat_ex (idx := 1824) (by omega) hpc2 dec_1824
    ((hr2s .x11 (by decide)).trans ((hr1s .x11 (by decide)).trans hx11))
    ((hr2s .x27 (by decide)).trans ((hr1s .x27 (by decide)).trans hregs.hx27)) (by decide)
  obtain ⟨s4, r4s, hpc4, hm4, hx6_4, hr4s⟩ := step_add_nat_ex (idx := 1825) (by omega) hpc3 dec_1825
    ((hr3s .x19 (by decide)).trans ((hr2s .x19 (by decide)).trans ((hr1s .x19 (by decide)).trans hregs.hx19)))
    hx6_3 (by decide)
  obtain ⟨s5, r5s, hpc5, hm5, hx7_5, hr5s⟩ := step_add_nat_ex (idx := 1826) (by omega) hpc4 dec_1826
    ((hr4s .x5 (by decide)).trans ((hr3s .x5 (by decide)).trans hx5_2))
    ((hr4s .x27 (by decide)).trans ((hr3s .x27 (by decide)).trans
      ((hr2s .x27 (by decide)).trans ((hr1s .x27 (by decide)).trans hregs.hx27)))) (by decide)
  have hregs5 : FPRegs lay s5 := FPRegs.of_sregs (fun r hr => by
    have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h6 : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h7 : r ≠ .x7 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr5s r h7).trans ((hr4s r h6).trans ((hr3s r h6).trans ((hr2s r h5).trans (hr1s r h5))))) hregs
  have hm5s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  obtain ⟨sf, rf, hpcf, hregsf, hmemf, hswapf⟩ := dbrs_loop lay hr1 hr2 hne hb_lt63 hret (k * FP_L_B) 0 s5 (by omega)
    hpc5 hregs5
    (by rw [hr5s .x1 (by decide), hr4s .x1 (by decide), hr3s .x1 (by decide),
            hr2s .x1 (by decide), hr1s .x1 (by decide), hra])
    (by rw [hr5s .x5 (by decide), hr4s .x5 (by decide), hr3s .x5 (by decide), hx5_2]; simp)
    (by rw [hr5s .x6 (by decide), hx6_4]; simp) hx7_5
  have r_pre : GuardedRunsLe regions s s5 7 7 :=
    (((((GuardedRunsLe.of_exact r1s).thenDo (GuardedRunsLe.of_exact r2s)).thenDo
      (GuardedRunsLe.of_exact r3s)).thenDo (GuardedRunsLe.of_exact r4s)).thenDo
      (GuardedRunsLe.of_exact r5s)).mono (by omega) (by omega)
  have hmem_all : MemExcept s sf (fun a =>
      InRange a (lay.bBase + r1 * lay.bStride) (lay.bBase + r1 * lay.bStride + lay.bStride) ∨
      InRange a (lay.bBase + r2 * lay.bStride) (lay.bBase + r2 * lay.bStride + lay.bStride)) := by
    refine (MemExcept.of_mem_eq hm5s _).trans ?_
    simpa only [Nat.mul_zero, Nat.add_zero] using hmemf
  refine ⟨sf, (r_pre.thenDo rf).mono (by unfold cyDbRowSwap; omega) (by unfold cyDbRowSwap; omega),
    hpcf, hregsf, hmem_all, fun r hr c hc => ?_⟩
  unfold swapRow
  have hcol_lt : ∀ j < FP_L_B, c * FP_L_B + j < k * FP_L_B := fun j hj => by
    have : c * FP_L_B + FP_L_B ≤ k * FP_L_B := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
    omega
  by_cases hrr1 : r = r1
  · subst hrr1
    rw [if_pos rfl, ← hB r2 hr2 c hc]
    unfold getS getU
    have hU : ∑ j ∈ Finset.range FP_L_B, (rdW sf (lay.bAddr r c + 8 * j)).toNat * 2 ^ (64 * j) =
        ∑ j ∈ Finset.range FP_L_B, (rdW s (lay.bAddr r2 c + 8 * j)).toNat * 2 ^ (64 * j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < FP_L_B := Finset.mem_range.mp hj
      have hsw := (hswapf (c * FP_L_B + j) (hcol_lt j hj')).1
      have hlw : rdW sf (lay.bAddr r c + 8 * j) = rdW s (lay.bAddr r2 c + 8 * j) := by
        rw [show lay.bAddr r c + 8 * j = lay.bBase + r * lay.bStride + 8 * (0 + (c * FP_L_B + j)) by
          simp [FPLayout.bAddr]; ring]
        rw [hsw, rdW_of_mem_eq hm5s]
        congr 1; simp [FPLayout.bAddr]; ring
      rw [hlw]
    rw [hU]
  · rw [if_neg hrr1]
    by_cases hrr2 : r = r2
    · subst hrr2
      rw [if_pos rfl, ← hB r1 hr1 c hc]
      unfold getS getU
      have hU : ∑ j ∈ Finset.range FP_L_B, (rdW sf (lay.bAddr r c + 8 * j)).toNat * 2 ^ (64 * j) =
          ∑ j ∈ Finset.range FP_L_B, (rdW s (lay.bAddr r1 c + 8 * j)).toNat * 2 ^ (64 * j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j < FP_L_B := Finset.mem_range.mp hj
        have hsw := (hswapf (c * FP_L_B + j) (hcol_lt j hj')).2
        have hlw : rdW sf (lay.bAddr r c + 8 * j) = rdW s (lay.bAddr r1 c + 8 * j) := by
          rw [show lay.bAddr r c + 8 * j = lay.bBase + r * lay.bStride + 8 * (0 + (c * FP_L_B + j)) by
            simp [FPLayout.bAddr]; ring]
          rw [hsw, rdW_of_mem_eq hm5s]
          congr 1; simp [FPLayout.bAddr]; ring
        rw [hlw]
      rw [hU]
    · rw [if_neg hrr2, ← hB r hr c hc]
      refine getS_congr fun j hj => ?_
      have hbok := (lay.bAddr_ok hr hc).word hj
      have hlt64 : lay.bAddr r c + 8 * j < 2 ^ 64 := by
        have := hbok.1; unfold MEMORY_BYTES at this; omega
      have hstr : 8 * (k * FP_L_B) = lay.bStride := by simp [FPLayout.bStride]; ring
      have hoff_lt : c * (8 * FP_L_B) + 8 * j < lay.bStride := by
        have := hcol_lt j hj
        have hmul : c * (8 * FP_L_B) + 8 * j = 8 * (c * FP_L_B + j) := by ring
        omega
      refine hmem_all _ hlt64 ?_
      unfold InRange; simp only [FPLayout.bAddr]
      rintro (h | h)
      · rcases lt_or_gt_of_ne hrr1 with hlt | hgt
        · have : r * lay.bStride + lay.bStride ≤ r1 * lay.bStride := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
          omega
        · have : r1 * lay.bStride + lay.bStride ≤ r * lay.bStride := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hgt
          omega
      · rcases lt_or_gt_of_ne hrr2 with hlt | hgt
        · have : r * lay.bStride + lay.bStride ≤ r2 * lay.bStride := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
          omega
        · have : r2 * lay.bStride + lay.bStride ≤ r * lay.bStride := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hgt
          omega

/-- Memory modified by `db_row_addmul`: header slots `sb+8`, `sb+64..96`, `T_SE (slot 14)`, and `B[dst]`. -/
def AddmulMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (dst : Nat) (a : Nat) : Prop :=
  a = lay.sb + 8 ∨
  InRange a (lay.sb + 64) (lay.sb + 96) ∨
  InRange a (lay.slot 14) (lay.slot 14 + 8 * FP_L_B) ∨
  InRange a (lay.bBase + dst * lay.bStride) (lay.bBase + dst * lay.bStride + lay.bStride)

private theorem dbra_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (B : Nat → Nat → Int) {dst src ret : Nat} {qv : Int}
    (hdst : dst < k) (hsrc : src < k) (hne : dst ≠ src)
    (hLB_pos : 0 < FP_L_B) (hLB_le_W : FP_L_B ≤ FP_L_W) (hLB_lt : 8 * FP_L_B < 2048)
    (hq_lo : -(2 ^ 63 : Int) < qv) (hq_hi : qv < 2 ^ 63)
    (hfit_mul : ∀ c < k, |B src c| * |qv| < 2 ^ (64 * FP_L_B - 1))
    (hfit_add : ∀ c < k, |B dst c + qv * B src c| < 2 ^ (64 * FP_L_B - 1))
    (hret : 4096 + 4 * ret < 2 ^ 64) :
    ∀ (rem c : Nat) (s : State),
      c + rem = k →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_dbra_lp) →
      FPRegs lay s →
      rdW s (lay.sb + 8) = BitVec.ofNat 64 (4096 + 4 * ret) →
      rdW s (lay.sb + 64) = BitVec.ofNat 64 dst →
      rdW s (lay.sb + 72) = BitVec.ofNat 64 src →
      rdW s (lay.sb + 80) = BitVec.ofInt 64 qv →
      rdW s (lay.sb + 88) = BitVec.ofNat 64 c →
      (∀ r < k, ∀ col < k,
        getS s (lay.bAddr r col) FP_L_B =
          if r = dst ∧ col < c then B dst col + qv * B src col else B r col) →
      ∃ sf : State,
        GuardedRunsLe regions s sf
          (4 + rem * (58 + (3 + 8 * FP_L_B) + (4 + 15 * FP_L_B) + (4 + 15 * FP_L_B)))
          (4 + rem * (58 + (3 + 8 * FP_L_B) + (4 + 15 * FP_L_B) + (4 + 15 * FP_L_B))) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        FPRegs lay sf ∧
        MemExcept s sf (AddmulMod lay dst) ∧
        (∀ r < k, ∀ col < k, getS sf (lay.bAddr r col) FP_L_B = addmulRow B dst src qv r col) := by
  have hN_lt : FP_N < 2 ^ 20 := by decide
  have hkN := lay.hkN
  have hsb_lt := lay.sb_lt_pow64
  have hs1 := lay.hdr_ok.word (show 1 < 32 by decide)
  have hs8 := lay.hdr_ok.word (show 8 < 32 by decide)
  have hs9 := lay.hdr_ok.word (show 9 < 32 by decide)
  have hs10 := lay.hdr_ok.word (show 10 < 32 by decide)
  have hs11 := lay.hdr_ok.word (show 11 < 32 by decide)
  have htse_ok : BufOk regions (lay.slot 14) FP_L_B true := by
    have h := (lay.slot_ok (idx := 14) (w := 1) (by omega)).sub (off := 0) (n := FP_L_B) (by omega)
    simpa using h
  have hse_lt_b : lay.slot 14 + 8 * FP_L_B ≤ lay.bBase := by
    simp only [FPLayout.slot, FPLayout.bBase]; omega
  intro rem
  induction rem with
  | zero =>
    intro c s hc hpc hregs hra hdst_w hsrc_w hq_w hc_w hB
    have hck : c = k := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (idx := 1841) (addr := lay.sb + 88)
      (by omega) hpc dec_1841
      (by rw [hregs.hx21, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
      hs11.1 hs11.2.1 (lay.hdr_ok.toRead.word (show 11 < 32 by decide)).2.2 (by decide)
    have hge : ¬ BitVec.slt (s1.getReg .x5) (s1.getReg .x8) := by
      rw [hx5_1, hc_w, hr1 .x8 (by decide), hregs.hx8, bv64_slt_of_nat_lt63_ep (by omega) (by omega)]; omega
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_bge_ex (idx := 1842) (target := lbl_dbra_done)
      (by omega) hpc1 dec_1842 (Or.inl ⟨hge, pc_branch_fwd (off := 252) (by decide) (by simp [lbl_dbra_done])⟩)
    obtain ⟨s3, r3, hpc3, hm3, hx1_3, hr3⟩ := step_ld_ex (idx := 1905) (addr := lay.sb + 8)
      (by omega) hpc2 dec_1905
      (by rw [hr2 .x21, hr1 .x21 (by decide), hregs.hx21,
              show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
      hs1.1 hs1.2.1 (lay.hdr_ok.toRead.word (show 1 < 32 by decide)).2.2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_ret_ex (idx := 1906) (target := ret)
      (by omega) hpc3 dec_1906 (by rw [hx1_3, rdW_of_mem_eq (hm2.trans hm1), hra]) hret
    have hm4s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    refine ⟨s4, (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
      ((GuardedRunsLe.of_exact r3).thenDo (GuardedRunsLe.of_exact r4))).mono (by omega) (by omega),
      hpc4, FPRegs.of_sregs (fun r hr => by
        have h1 : r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr4 r).trans ((hr3 r h1).trans ((hr2 r).trans (hr1 r h5)))) hregs,
      MemExcept.of_mem_eq hm4s _, fun r hr col hcol => ?_⟩
    rw [getS_of_mem_eq hm4s, hB r hr col hcol]; unfold addmulRow
    by_cases hrd : r = dst
    · simp [hrd, show col < c by omega]
    · simp [hrd]
  | succ rem' ih =>
    intro c s hc hpc hregs hra hdst_w hsrc_w hq_w hc_w hB
    have hck : c < k := by omega
    have hstr : 8 * (k * FP_L_B) = lay.bStride := by simp [FPLayout.bStride]; ring
    have hcol_end : c * (8 * FP_L_B) + 8 * FP_L_B ≤ lay.bStride := by
      have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hck
      linarith
    have hbsrc_ok := lay.bAddr_ok hsrc hck
    have hbdst_ok := lay.bAddr_ok hdst hck
    -- 1841..1853: check c < k, compute &B[src][c], copy to slot 14 (T_SE)
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (idx := 1841) (addr := lay.sb + 88)
      (by omega) hpc dec_1841
      (by rw [hregs.hx21, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
      hs11.1 hs11.2.1 (lay.hdr_ok.toRead.word (show 11 < 32 by decide)).2.2 (by decide)
    have hlt_c : BitVec.slt (s1.getReg .x5) (s1.getReg .x8) = true := by
      rw [hx5_1, hc_w, hr1 .x8 (by decide), hregs.hx8, bv64_slt_of_nat_lt63_ep (by omega) (by omega)]; omega
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_bge_ex (idx := 1842) (target := 1843)
      (by omega) hpc1 dec_1842 (Or.inr ⟨hlt_c, rfl⟩)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (idx := 1843) (addr := lay.sb + 72)
      (by omega) hpc2 dec_1843
      (by rw [hr2 .x21, hr1 .x21 (by decide), hregs.hx21,
              show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs9.1 hs9.2.1 (lay.hdr_ok.toRead.word (show 9 < 32 by decide)).2.2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_mul_nat_ex (idx := 1844) (by omega) hpc3 dec_1844
      (by rw [hx6_3, rdW_of_mem_eq (hm2.trans hm1), hsrc_w])
      (by rw [hr3 .x27 (by decide), hr2 .x27, hr1 .x27 (by decide), hregs.hx27]) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_li_nat_ex (idx := 1845) (rd_nat := 8 * FP_L_B)
      (by omega) hpc4 dec_1845 (by decide) (by decide) hLB_lt
    obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_mul_nat_ex (idx := 1846) (by omega) hpc5 dec_1846
      (by rw [hr5 .x5 (by decide), hr4 .x5 (by decide), hr3 .x5 (by decide), hr2 .x5, hx5_1, hc_w])
      hx7_5 (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_add_nat_ex (idx := 1847) (by omega) hpc6 dec_1847
      (by rw [hr6 .x19 (by decide), hr5 .x19 (by decide), hr4 .x19 (by decide), hr3 .x19 (by decide),
              hr2 .x19, hr1 .x19 (by decide), hregs.hx19])
      (by rw [hr6 .x6 (by decide), hr5 .x6 (by decide), hx6_4]) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx11_8, hr8⟩ := step_add_nat_ex (idx := 1848) (by omega) hpc7 dec_1848
      hx11_7 (by rw [hr7 .x7 (by decide), hx7_6]) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx10_9, hr9⟩ := step_taddr_ex (lay := lay) (idx := 1849) (slot := 14)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc8
      (by rw [hr8 .x18 (by decide), hr7 .x18 (by decide), hr6 .x18 (by decide), hr5 .x18 (by decide),
              hr4 .x18 (by decide), hr3 .x18 (by decide), hr2 .x18, hr1 .x18 (by decide), hregs.hx18])
      (by rw [hr8 .x22 (by decide), hr7 .x22 (by decide), hr6 .x22 (by decide), hr5 .x22 (by decide),
              hr4 .x22 (by decide), hr3 .x22 (by decide), hr2 .x22, hr1 .x22 (by decide), hregs.hx22])
      dec_1849 dec_1850 dec_1851
    obtain ⟨s10, r10, hpc10, hm10, hx12_10, hr10⟩ := step_li_nat_ex (idx := 1852) (rd_nat := FP_L_B)
      (by omega) hpc9 dec_1852 (by decide) (by decide) (by omega)
    obtain ⟨s11, r11, hpc11, hm11, hx1_11, hr11⟩ := step_jal_ex (idx := 1853) (target := lbl_bi_copy)
      (by omega) hpc10 dec_1853 (pc_jal_bwd (off := 2090136) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
    have hm11s : s11.mem = s.mem :=
      hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans
        (hm4.trans (hm3.trans (hm2.trans hm1)))))))))
    have hregs11 : FPRegs lay s11 := FPRegs.of_sregs (fun r hr => by
      have hne_all : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr11 r hne_all.1).trans ((hr10 r hne_all.2.2.2.2.2.2).trans ((hr9 r hne_all.2.2.2.2.1).trans
        ((hr8 r hne_all.2.2.2.2.2.1).trans ((hr7 r hne_all.2.2.2.2.2.1).trans ((hr6 r hne_all.2.2.2.1).trans
          ((hr5 r hne_all.2.2.2.1).trans ((hr4 r hne_all.2.2.1).trans ((hr3 r hne_all.2.2.1).trans
            ((hr2 r).trans (hr1 r hne_all.2.1))))))))))) hregs
    obtain ⟨s12, r12, hpc12, hreg12, hmem12, _, hcp12⟩ := run_bi_copy (ret := 1854)
      htse_ok hbsrc_ok.toRead
      (Or.inr (Or.inl (by simp only [FPLayout.bAddr]; omega)))
      (by omega) (by omega) hpc11 hx1_11
      (by rw [hr11 .x10 (by decide), hr10 .x10 (by decide), hx10_9])
      (by rw [hr11 .x11 (by decide), hr10 .x11 (by decide), hr9 .x11 (by decide), hx11_8]; rfl)
      (by rw [hr11 .x12 (by decide), hx12_10])
    have hregs12 : FPRegs lay s12 := FPRegs.of_leaf hreg12 hregs11
    have hse12 : getS s12 (lay.slot 14) FP_L_B = B src c := by
      rw [hcp12, getS_of_mem_eq hm11s, hB src hsrc c hck]; simp [hne.symm]
    have hmem12_e : MemExcept s s12 (fun a => InRange a (lay.slot 14) (lay.slot 14 + 8 * FP_L_B)) :=
      (MemExcept.of_mem_eq hm11s _).trans (MemExcept.of_memOnlyIn_range hmem12)
    have hdisj_hdr_se : ∀ off < 128, ¬ InRange (lay.sb + off) (lay.slot 14) (lay.slot 14 + 8 * FP_L_B) :=
      fun off hoff h => by unfold InRange at h; simp only [FPLayout.slot, FPLayout.tb] at h; omega
    -- 1854..1855: load q and branch on q < 0
    obtain ⟨s13, r13, hpc13, hm13, hx28_13, hr13⟩ := step_ld_ex (idx := 1854) (addr := lay.sb + 80)
      (by omega) hpc12 dec_1854
      (by rw [hregs12.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs10.1 hs10.2.1 (lay.hdr_ok.toRead.word (show 10 < 32 by decide)).2.2 (by decide)
    have hq13 : s13.getReg .x28 = BitVec.ofInt 64 qv := by
      rw [hx28_13, hmem12_e _ (by omega) (hdisj_hdr_se 80 (by omega)), hq_w]
    have hregs13 : FPRegs lay s13 := FPRegs.of_sregs (fun r hr =>
      hr13 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs12
    have hslt_q : BitVec.slt (s13.getReg .x28) (s13.getReg .x0) = true ↔ qv < 0 := by
      rw [hq13, getReg_x0, BitVec.slt_iff_toInt_lt, BitVec.toInt_zero, bv64_toInt_ofInt (by omega) hq_hi]
    -- Join state at dbra_next (1901) for both q >= 0 and q < 0!
    have hbranch : ∃ s_next : State,
        GuardedRunsLe regions s13 s_next (35 + (4 + 15 * FP_L_B) + (4 + 15 * FP_L_B))
          (35 + (4 + 15 * FP_L_B) + (4 + 15 * FP_L_B)) ∧
        s_next.pc = BitVec.ofNat 64 (4096 + 4 * lbl_dbra_next) ∧
        FPRegs lay s_next ∧
        MemExcept s13 s_next (fun a =>
          InRange a (lay.slot 14) (lay.slot 14 + 8 * FP_L_B) ∨
          InRange a (lay.bAddr dst c) (lay.bAddr dst c + 8 * FP_L_B)) ∧
        getS s_next (lay.bAddr dst c) FP_L_B = B dst c + qv * B src c := by
      have hse13 : getS s13 (lay.slot 14) FP_L_B = B src c := by rw [getS_of_mem_eq hm13, hse12]
      have hdst13 : getS s13 (lay.bAddr dst c) FP_L_B = B dst c := by
        rw [getS_of_mem_eq hm13]
        have hdisj_dc : ∀ j < FP_L_B, ¬ InRange (lay.bAddr dst c + 8 * j) (lay.slot 14) (lay.slot 14 + 8 * FP_L_B) :=
          fun j _ h => by unfold InRange at h; simp only [FPLayout.bAddr] at h; omega
        rw [getS_congr fun j hj => hmem12_e _ (by
          have := (hbdst_ok.word hj).1; unfold MEMORY_BYTES at this; omega) (hdisj_dc j hj)]
        rw [hB dst hdst c hck]; simp
      have hc13 : rdW s13 (lay.sb + 88) = BitVec.ofNat 64 c := by
        rw [rdW_of_mem_eq hm13, hmem12_e _ (by omega) (hdisj_hdr_se 88 (by omega)), hc_w]
      have hdst13_w : rdW s13 (lay.sb + 64) = BitVec.ofNat 64 dst := by
        rw [rdW_of_mem_eq hm13, hmem12_e _ (by omega) (hdisj_hdr_se 64 (by omega)), hdst_w]
      by_cases hqn : qv < 0
      · -- Negative q branch: 1855 -> 1879..1900 -> 1901
        obtain ⟨sb1, rb1, hpcb1, hmb1, hrb1⟩ := step_blt_ex (idx := 1855) (target := lbl_dbra_neg)
          (by omega) hpc13 dec_1855 (Or.inl ⟨hslt_q.mpr hqn, pc_branch_fwd (off := 96) (by decide) (by simp [lbl_dbra_neg])⟩)
        obtain ⟨sb2, rb2, hpcb2, hmb2, hx12_b2, hrb2⟩ := step_neg_int_ex (idx := 1879) (x := qv)
          (by omega) hpcb1 dec_1879 ((hrb1 .x28).trans hq13) (by decide)
        obtain ⟨sb3, rb3, hpcb3, hmb3, hx10_b3, hrb3⟩ := step_taddr_ex (lay := lay) (idx := 1880) (slot := 14)
          (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpcb2
          (by rw [hrb2 .x18 (by decide), hrb1 .x18, hregs13.hx18])
          (by rw [hrb2 .x22 (by decide), hrb1 .x22, hregs13.hx22]) dec_1880 dec_1881 dec_1882
        obtain ⟨sb4, rb4, hpcb4, hmb4, hx11_b4, hrb4⟩ := step_taddr_ex (lay := lay) (idx := 1883) (slot := 14)
          (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpcb3
          (by rw [hrb3 .x18 (by decide), hrb2 .x18 (by decide), hrb1 .x18, hregs13.hx18])
          (by rw [hrb3 .x22 (by decide), hrb2 .x22 (by decide), hrb1 .x22, hregs13.hx22]) dec_1883 dec_1884 dec_1885
        obtain ⟨sb5, rb5, hpcb5, hmb5, hx13_b5, hrb5⟩ := step_li_nat_ex (idx := 1886) (rd_nat := FP_L_B)
          (by omega) hpcb4 dec_1886 (by decide) (by decide) (by omega)
        obtain ⟨sb6, rb6, hpcb6, hmb6, hx1_b6, hrb6⟩ := step_jal_ex (idx := 1887) (target := lbl_bi_mul_small)
          (by omega) hpcb5 dec_1887 (pc_jal_bwd (off := 2092632) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_small])) (by decide)
        have hmb6 : sb6.mem = s13.mem := hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1))))
        have hregsb6 : FPRegs lay sb6 := FPRegs.of_sregs (fun r hr => by
          have hne_r : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrb6 r hne_r.1).trans ((hrb5 r hne_r.2.2.2.2).trans ((hrb4 r hne_r.2.2.1).trans
            ((hrb3 r hne_r.2.1).trans ((hrb2 r hne_r.2.2.2.1).trans (hrb1 r)))))) hregs13
        have hmq_tn : (BitVec.ofInt 64 (-qv)).toNat = qv.natAbs := by
          have h1 : (-qv : Int) = (qv.natAbs : Int) := by omega
          rw [h1, bv64_ofInt_natCast, bv64_toNat_eq (by omega)]
        obtain ⟨sb7, rb7, hpcb7, hregb7, hmemb7, hmul7⟩ := run_bi_mul_small (ret := 1888)
          (m := BitVec.ofInt 64 (-qv)) htse_ok htse_ok.toRead (Or.inl rfl) (by omega) (by omega)
          hpcb6 hx1_b6
          (by rw [hrb6 .x10 (by decide), hrb5 .x10 (by decide), hrb4 .x10 (by decide), hx10_b3])
          (by rw [hrb6 .x11 (by decide), hrb5 .x11 (by decide), hx11_b4])
          (by rw [hrb6 .x12 (by decide), hrb5 .x12 (by decide), hrb4 .x12 (by decide), hrb3 .x12 (by decide), hx12_b2])
          (by rw [hrb6 .x13 (by decide), hx13_b5])
        have hregsb7 : FPRegs lay sb7 := FPRegs.of_leaf hregb7 hregsb6
        have hse7 : getS sb7 (lay.slot 14) FP_L_B = B src c * (-qv) := by
          have hfm := hfit_mul c hck
          have habs_mul : |B src c * (-qv)| < 2 ^ (64 * FP_L_B - 1) := by
            rw [abs_mul, abs_neg]; exact hfm
          have hse_b6 : getS sb6 (lay.slot 14) FP_L_B = B src c := by rw [getS_of_mem_eq hmb6, hse13]
          have h1 := getS_mul_small_eq (s := sb6) (s' := sb7) (dst := lay.slot 14) (pa := lay.slot 14)
            (L := FP_L_B) (m := BitVec.ofInt 64 (-qv)) hLB_pos hmul7
            (by rw [hse_b6, hmq_tn, show (qv.natAbs : Int) = -qv by omega]; exact (abs_lt.mp habs_mul).1.le)
            (by rw [hse_b6, hmq_tn, show (qv.natAbs : Int) = -qv by omega]; exact (abs_lt.mp habs_mul).2)
          rw [hse_b6, hmq_tn, show (qv.natAbs : Int) = -qv by omega] at h1; exact h1
        have hmemb7_e : MemExcept s13 sb7 (fun a => InRange a (lay.slot 14) (lay.slot 14 + 8 * FP_L_B)) :=
          (MemExcept.of_mem_eq hmb6 _).trans (MemExcept.of_memOnlyIn_range hmemb7)
        -- 1888..1900: compute &B[dst][c], bi_sub
        obtain ⟨sb8, rb8, hpcb8, hmb8, hx5_b8, hrb8⟩ := step_ld_ex (idx := 1888) (addr := lay.sb + 88)
          (by omega) hpcb7 dec_1888
          (by rw [hregsb7.hx21, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
          hs11.1 hs11.2.1 (lay.hdr_ok.toRead.word (show 11 < 32 by decide)).2.2 (by decide)
        obtain ⟨sb9, rb9, hpcb9, hmb9, hx6_b9, hrb9⟩ := step_ld_ex (idx := 1889) (addr := lay.sb + 64)
          (by omega) hpcb8 dec_1889
          (by rw [hrb8 .x21 (by decide), hregsb7.hx21,
                  show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
          hs8.1 hs8.2.1 (lay.hdr_ok.toRead.word (show 8 < 32 by decide)).2.2 (by decide)
        obtain ⟨sb10, rb10, hpcb10, hmb10, hx6_b10, hrb10⟩ := step_mul_nat_ex (idx := 1890) (by omega) hpcb9 dec_1890
          (by rw [hx6_b9, rdW_of_mem_eq hmb8, hmemb7_e _ (by omega) (hdisj_hdr_se 64 (by omega)), hdst13_w])
          (by rw [hrb9 .x27 (by decide), hrb8 .x27 (by decide), hregsb7.hx27]) (by decide)
        obtain ⟨sb11, rb11, hpcb11, hmb11, hx7_b11, hrb11⟩ := step_li_nat_ex (idx := 1891) (rd_nat := 8 * FP_L_B)
          (by omega) hpcb10 dec_1891 (by decide) (by decide) hLB_lt
        obtain ⟨sb12, rb12, hpcb12, hmb12, hx7_b12, hrb12⟩ := step_mul_nat_ex (idx := 1892) (by omega) hpcb11 dec_1892
          (by rw [hrb11 .x5 (by decide), hrb10 .x5 (by decide), hrb9 .x5 (by decide), hx5_b8,
                  hmemb7_e _ (by omega) (hdisj_hdr_se 88 (by omega)), hc13]) hx7_b11 (by decide)
        obtain ⟨sb13, rb13, hpcb13, hmb13, hx10_b13, hrb13⟩ := step_add_nat_ex (idx := 1893) (by omega) hpcb12 dec_1893
          (by rw [hrb12 .x19 (by decide), hrb11 .x19 (by decide), hrb10 .x19 (by decide), hrb9 .x19 (by decide),
                  hrb8 .x19 (by decide), hregsb7.hx19])
          (by rw [hrb12 .x6 (by decide), hrb11 .x6 (by decide), hx6_b10]) (by decide)
        obtain ⟨sb14, rb14, hpcb14, hmb14, hx10_b14, hrb14⟩ := step_add_nat_ex (idx := 1894) (by omega) hpcb13 dec_1894
          hx10_b13 (by rw [hrb13 .x7 (by decide), hx7_b12]) (by decide)
        obtain ⟨sb15, rb15, hpcb15, hmb15, hx11_b15, hrb15⟩ := step_mv_bv_ex (idx := 1895) (by omega) hpcb14 dec_1895
          hx10_b14 (by decide)
        obtain ⟨sb16, rb16, hpcb16, hmb16, hx12_b16, hrb16⟩ := step_taddr_ex (lay := lay) (idx := 1896) (slot := 14)
          (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpcb15
          (by rw [hrb15 .x18 (by decide), hrb14 .x18 (by decide), hrb13 .x18 (by decide), hrb12 .x18 (by decide),
                  hrb11 .x18 (by decide), hrb10 .x18 (by decide), hrb9 .x18 (by decide), hrb8 .x18 (by decide), hregsb7.hx18])
          (by rw [hrb15 .x22 (by decide), hrb14 .x22 (by decide), hrb13 .x22 (by decide), hrb12 .x22 (by decide),
                  hrb11 .x22 (by decide), hrb10 .x22 (by decide), hrb9 .x22 (by decide), hrb8 .x22 (by decide), hregsb7.hx22])
          dec_1896 dec_1897 dec_1898
        obtain ⟨sb17, rb17, hpcb17, hmb17, hx13_b17, hrb17⟩ := step_li_nat_ex (idx := 1899) (rd_nat := FP_L_B)
          (by omega) hpcb16 dec_1899 (by decide) (by decide) (by omega)
        obtain ⟨sb18, rb18, hpcb18, hmb18, hx1_b18, hrb18⟩ := step_jal_ex (idx := 1900) (target := lbl_bi_sub)
          (by omega) hpcb17 dec_1900 (pc_jal_bwd (off := 2090156) (by decide) (by decide) (by omega) (by simp [lbl_bi_sub])) (by decide)
        have hmb18 : sb18.mem = sb7.mem :=
          hmb18.trans (hmb17.trans (hmb16.trans (hmb15.trans (hmb14.trans (hmb13.trans
            (hmb12.trans (hmb11.trans (hmb10.trans (hmb9.trans hmb8)))))))))
        have hregsb18 : FPRegs lay sb18 := FPRegs.of_sregs (fun r hr => by
          have hne_r : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrb18 r hne_r.1).trans ((hrb17 r hne_r.2.2.2.2.2.2.2).trans ((hrb16 r hne_r.2.2.2.2.2.2.1).trans
            ((hrb15 r hne_r.2.2.2.2.2.1).trans ((hrb14 r hne_r.2.2.2.2.1).trans ((hrb13 r hne_r.2.2.2.2.1).trans
              ((hrb12 r hne_r.2.2.2.1).trans ((hrb11 r hne_r.2.2.2.1).trans ((hrb10 r hne_r.2.2.1).trans
                ((hrb9 r hne_r.2.2.1).trans (hrb8 r hne_r.2.1))))))))))) hregsb7
        obtain ⟨sb19, rb19, hpcb19, hregb19, hmemb19, hsub19⟩ := run_bi_sub (ret := lbl_dbra_next)
          hbdst_ok hbdst_ok.toRead htse_ok.toRead (Or.inl rfl)
          (Or.inr (Or.inr (by simp only [FPLayout.bAddr]; omega)))
          (by omega) (by simp [lbl_dbra_next]) hpcb18 hx1_b18
          (by rw [hrb18 .x10 (by decide), hrb17 .x10 (by decide), hrb16 .x10 (by decide),
                  hrb15 .x10 (by decide), hx10_b14]; rfl)
          (by rw [hrb18 .x11 (by decide), hrb17 .x11 (by decide), hrb16 .x11 (by decide), hx11_b15]; rfl)
          (by rw [hrb18 .x12 (by decide), hrb17 .x12 (by decide), hx12_b16])
          (by rw [hrb18 .x13 (by decide), hx13_b17])
        have hdst_b18 : getS sb18 (lay.bAddr dst c) FP_L_B = B dst c := by
          rw [getS_of_mem_eq hmb18]
          refine (getS_congr fun j hj => hmemb7_e _ (by
            have := (hbdst_ok.word hj).1; unfold MEMORY_BYTES at this; omega) (fun h => by
              unfold InRange at h; simp only [FPLayout.bAddr] at h; omega)).trans hdst13
        have hse_b18 : getS sb18 (lay.slot 14) FP_L_B = B src c * (-qv) := by rw [getS_of_mem_eq hmb18, hse7]
        have hres19 : getS sb19 (lay.bAddr dst c) FP_L_B = B dst c + qv * B src c := by
          have hfa := hfit_add c hck
          have hdiff : B dst c - B src c * (-qv) = B dst c + qv * B src c := by ring
          have h1 := getS_sub_of_mod hLB_pos hsub19
            (by rw [hdst_b18, hse_b18, hdiff]; exact (abs_lt.mp hfa).1.le)
            (by rw [hdst_b18, hse_b18, hdiff]; exact (abs_lt.mp hfa).2)
          rw [hdst_b18, hse_b18, hdiff] at h1; exact h1
        have r_part1 : GuardedRunsLe regions s13 sb7 (16 + (4 + 15 * FP_L_B)) (16 + (4 + 15 * FP_L_B)) :=
          ((((((GuardedRunsLe.of_exact rb1).thenDo (GuardedRunsLe.of_exact rb2)).thenDo rb3).thenDo rb4).thenDo
            ((GuardedRunsLe.of_exact rb5).thenDo (GuardedRunsLe.of_exact rb6))).thenDo rb7).mono (by omega) (by omega)
        have r_part2 : GuardedRunsLe regions sb7 sb19 (18 + (4 + 15 * FP_L_B)) (18 + (4 + 15 * FP_L_B)) :=
          (((((((((((GuardedRunsLe.of_exact rb8).thenDo (GuardedRunsLe.of_exact rb9)).thenDo
            (GuardedRunsLe.of_exact rb10)).thenDo (GuardedRunsLe.of_exact rb11)).thenDo
            (GuardedRunsLe.of_exact rb12)).thenDo (GuardedRunsLe.of_exact rb13)).thenDo
            (GuardedRunsLe.of_exact rb14)).thenDo (GuardedRunsLe.of_exact rb15)).thenDo rb16).thenDo
            ((GuardedRunsLe.of_exact rb17).thenDo (GuardedRunsLe.of_exact rb18))).thenDo rb19).mono (by omega) (by omega)
        have hmem_all : MemExcept s13 sb19 (fun a =>
            InRange a (lay.slot 14) (lay.slot 14 + 8 * FP_L_B) ∨
            InRange a (lay.bAddr dst c) (lay.bAddr dst c + 8 * FP_L_B)) :=
          (hmemb7_e.mono fun _ h => Or.inl h).trans
            (((MemExcept.of_mem_eq hmb18 _).trans (MemExcept.of_memOnlyIn_range hmemb19)).mono fun _ h => Or.inr h)
        exact ⟨sb19, (r_part1.thenDo r_part2).mono (by omega) (by omega), hpcb19,
          FPRegs.of_leaf hregb19 hregsb18, hmem_all, hres19⟩
      · -- Non-negative q branch: 1855 -> 1856..1878 -> 1901
        have hqnn : 0 ≤ qv := by omega
        obtain ⟨sb1, rb1, hpcb1, hmb1, hrb1⟩ := step_blt_ex (idx := 1855) (target := 1856)
          (by omega) hpc13 dec_1855 (Or.inr ⟨fun h => hqn (hslt_q.mp h), rfl⟩)
        obtain ⟨sb2, rb2, hpcb2, hmb2, hx10_b2, hrb2⟩ := step_taddr_ex (lay := lay) (idx := 1856) (slot := 14)
          (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpcb1
          (by rw [hrb1 .x18, hregs13.hx18]) (by rw [hrb1 .x22, hregs13.hx22]) dec_1856 dec_1857 dec_1858
        obtain ⟨sb3, rb3, hpcb3, hmb3, hx11_b3, hrb3⟩ := step_taddr_ex (lay := lay) (idx := 1859) (slot := 14)
          (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpcb2
          (by rw [hrb2 .x18 (by decide), hrb1 .x18, hregs13.hx18])
          (by rw [hrb2 .x22 (by decide), hrb1 .x22, hregs13.hx22]) dec_1859 dec_1860 dec_1861
        obtain ⟨sb4, rb4, hpcb4, hmb4, hx12_b4, hrb4⟩ := step_mv_bv_ex (idx := 1862) (by omega) hpcb3 dec_1862
          (by rw [hrb3 .x28 (by decide), hrb2 .x28 (by decide), hrb1 .x28, hq13]) (by decide)
        obtain ⟨sb5, rb5, hpcb5, hmb5, hx13_b5, hrb5⟩ := step_li_nat_ex (idx := 1863) (rd_nat := FP_L_B)
          (by omega) hpcb4 dec_1863 (by decide) (by decide) (by omega)
        obtain ⟨sb6, rb6, hpcb6, hmb6, hx1_b6, hrb6⟩ := step_jal_ex (idx := 1864) (target := lbl_bi_mul_small)
          (by omega) hpcb5 dec_1864 (pc_jal_bwd (off := 2092724) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_small])) (by decide)
        have hmb6 : sb6.mem = s13.mem := hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1))))
        have hregsb6 : FPRegs lay sb6 := FPRegs.of_sregs (fun r hr => by
          have hne_r : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrb6 r hne_r.1).trans ((hrb5 r hne_r.2.2.2.2).trans ((hrb4 r hne_r.2.2.2.1).trans
            ((hrb3 r hne_r.2.2.1).trans ((hrb2 r hne_r.2.1).trans (hrb1 r)))))) hregs13
        have hmq_tn : (BitVec.ofInt 64 qv).toNat = qv.natAbs := by
          have h1 : qv = (qv.natAbs : Int) := by omega
          conv_lhs => rw [h1]
          rw [bv64_ofInt_natCast, bv64_toNat_eq (by omega)]
        obtain ⟨sb7, rb7, hpcb7, hregb7, hmemb7, hmul7⟩ := run_bi_mul_small (ret := 1865)
          (m := BitVec.ofInt 64 qv) htse_ok htse_ok.toRead (Or.inl rfl) (by omega) (by omega)
          hpcb6 hx1_b6
          (by rw [hrb6 .x10 (by decide), hrb5 .x10 (by decide), hrb4 .x10 (by decide), hrb3 .x10 (by decide), hx10_b2])
          (by rw [hrb6 .x11 (by decide), hrb5 .x11 (by decide), hrb4 .x11 (by decide), hx11_b3])
          (by rw [hrb6 .x12 (by decide), hrb5 .x12 (by decide), hx12_b4])
          (by rw [hrb6 .x13 (by decide), hx13_b5])
        have hregsb7 : FPRegs lay sb7 := FPRegs.of_leaf hregb7 hregsb6
        have hse7 : getS sb7 (lay.slot 14) FP_L_B = B src c * qv := by
          have hfm := hfit_mul c hck
          have habs_mul : |B src c * qv| < 2 ^ (64 * FP_L_B - 1) := by rw [abs_mul]; exact hfm
          have hse_b6 : getS sb6 (lay.slot 14) FP_L_B = B src c := by rw [getS_of_mem_eq hmb6, hse13]
          have h1 := getS_mul_small_eq (s := sb6) (s' := sb7) (dst := lay.slot 14) (pa := lay.slot 14)
            (L := FP_L_B) (m := BitVec.ofInt 64 qv) hLB_pos hmul7
            (by rw [hse_b6, hmq_tn, show (qv.natAbs : Int) = qv by omega]; exact (abs_lt.mp habs_mul).1.le)
            (by rw [hse_b6, hmq_tn, show (qv.natAbs : Int) = qv by omega]; exact (abs_lt.mp habs_mul).2)
          rw [hse_b6, hmq_tn, show (qv.natAbs : Int) = qv by omega] at h1; exact h1
        have hmemb7_e : MemExcept s13 sb7 (fun a => InRange a (lay.slot 14) (lay.slot 14 + 8 * FP_L_B)) :=
          (MemExcept.of_mem_eq hmb6 _).trans (MemExcept.of_memOnlyIn_range hmemb7)
        -- 1865..1878: compute &B[dst][c], bi_add, J dbra_next
        obtain ⟨sb8, rb8, hpcb8, hmb8, hx5_b8, hrb8⟩ := step_ld_ex (idx := 1865) (addr := lay.sb + 88)
          (by omega) hpcb7 dec_1865
          (by rw [hregsb7.hx21, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
          hs11.1 hs11.2.1 (lay.hdr_ok.toRead.word (show 11 < 32 by decide)).2.2 (by decide)
        obtain ⟨sb9, rb9, hpcb9, hmb9, hx6_b9, hrb9⟩ := step_ld_ex (idx := 1866) (addr := lay.sb + 64)
          (by omega) hpcb8 dec_1866
          (by rw [hrb8 .x21 (by decide), hregsb7.hx21,
                  show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
          hs8.1 hs8.2.1 (lay.hdr_ok.toRead.word (show 8 < 32 by decide)).2.2 (by decide)
        obtain ⟨sb10, rb10, hpcb10, hmb10, hx6_b10, hrb10⟩ := step_mul_nat_ex (idx := 1867) (by omega) hpcb9 dec_1867
          (by rw [hx6_b9, rdW_of_mem_eq hmb8, hmemb7_e _ (by omega) (hdisj_hdr_se 64 (by omega)), hdst13_w])
          (by rw [hrb9 .x27 (by decide), hrb8 .x27 (by decide), hregsb7.hx27]) (by decide)
        obtain ⟨sb11, rb11, hpcb11, hmb11, hx7_b11, hrb11⟩ := step_li_nat_ex (idx := 1868) (rd_nat := 8 * FP_L_B)
          (by omega) hpcb10 dec_1868 (by decide) (by decide) hLB_lt
        obtain ⟨sb12, rb12, hpcb12, hmb12, hx7_b12, hrb12⟩ := step_mul_nat_ex (idx := 1869) (by omega) hpcb11 dec_1869
          (by rw [hrb11 .x5 (by decide), hrb10 .x5 (by decide), hrb9 .x5 (by decide), hx5_b8,
                  hmemb7_e _ (by omega) (hdisj_hdr_se 88 (by omega)), hc13]) hx7_b11 (by decide)
        obtain ⟨sb13, rb13, hpcb13, hmb13, hx10_b13, hrb13⟩ := step_add_nat_ex (idx := 1870) (by omega) hpcb12 dec_1870
          (by rw [hrb12 .x19 (by decide), hrb11 .x19 (by decide), hrb10 .x19 (by decide), hrb9 .x19 (by decide),
                  hrb8 .x19 (by decide), hregsb7.hx19])
          (by rw [hrb12 .x6 (by decide), hrb11 .x6 (by decide), hx6_b10]) (by decide)
        obtain ⟨sb14, rb14, hpcb14, hmb14, hx10_b14, hrb14⟩ := step_add_nat_ex (idx := 1871) (by omega) hpcb13 dec_1871
          hx10_b13 (by rw [hrb13 .x7 (by decide), hx7_b12]) (by decide)
        obtain ⟨sb15, rb15, hpcb15, hmb15, hx11_b15, hrb15⟩ := step_mv_bv_ex (idx := 1872) (by omega) hpcb14 dec_1872
          hx10_b14 (by decide)
        obtain ⟨sb16, rb16, hpcb16, hmb16, hx12_b16, hrb16⟩ := step_taddr_ex (lay := lay) (idx := 1873) (slot := 14)
          (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpcb15
          (by rw [hrb15 .x18 (by decide), hrb14 .x18 (by decide), hrb13 .x18 (by decide), hrb12 .x18 (by decide),
                  hrb11 .x18 (by decide), hrb10 .x18 (by decide), hrb9 .x18 (by decide), hrb8 .x18 (by decide), hregsb7.hx18])
          (by rw [hrb15 .x22 (by decide), hrb14 .x22 (by decide), hrb13 .x22 (by decide), hrb12 .x22 (by decide),
                  hrb11 .x22 (by decide), hrb10 .x22 (by decide), hrb9 .x22 (by decide), hrb8 .x22 (by decide), hregsb7.hx22])
          dec_1873 dec_1874 dec_1875
        obtain ⟨sb17, rb17, hpcb17, hmb17, hx13_b17, hrb17⟩ := step_li_nat_ex (idx := 1876) (rd_nat := FP_L_B)
          (by omega) hpcb16 dec_1876 (by decide) (by decide) (by omega)
        obtain ⟨sb18, rb18, hpcb18, hmb18, hx1_b18, hrb18⟩ := step_jal_ex (idx := 1877) (target := lbl_bi_add)
          (by omega) hpcb17 dec_1877 (pc_jal_bwd (off := 2090176) (by decide) (by decide) (by omega) (by simp [lbl_bi_add])) (by decide)
        have hmb18 : sb18.mem = sb7.mem :=
          hmb18.trans (hmb17.trans (hmb16.trans (hmb15.trans (hmb14.trans (hmb13.trans
            (hmb12.trans (hmb11.trans (hmb10.trans (hmb9.trans hmb8)))))))))
        have hregsb18 : FPRegs lay sb18 := FPRegs.of_sregs (fun r hr => by
          have hne_r : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrb18 r hne_r.1).trans ((hrb17 r hne_r.2.2.2.2.2.2.2).trans ((hrb16 r hne_r.2.2.2.2.2.2.1).trans
            ((hrb15 r hne_r.2.2.2.2.2.1).trans ((hrb14 r hne_r.2.2.2.2.1).trans ((hrb13 r hne_r.2.2.2.2.1).trans
              ((hrb12 r hne_r.2.2.2.1).trans ((hrb11 r hne_r.2.2.2.1).trans ((hrb10 r hne_r.2.2.1).trans
                ((hrb9 r hne_r.2.2.1).trans (hrb8 r hne_r.2.1))))))))))) hregsb7
        obtain ⟨sb19, rb19, hpcb19, hregb19, hmemb19, hadd19⟩ := run_bi_add (ret := 1878)
          hbdst_ok hbdst_ok.toRead htse_ok.toRead (Or.inl rfl)
          (Or.inr (Or.inr (by simp only [FPLayout.bAddr]; omega)))
          (by omega) (by omega) hpcb18 hx1_b18
          (by rw [hrb18 .x10 (by decide), hrb17 .x10 (by decide), hrb16 .x10 (by decide),
                  hrb15 .x10 (by decide), hx10_b14]; rfl)
          (by rw [hrb18 .x11 (by decide), hrb17 .x11 (by decide), hrb16 .x11 (by decide), hx11_b15]; rfl)
          (by rw [hrb18 .x12 (by decide), hrb17 .x12 (by decide), hx12_b16])
          (by rw [hrb18 .x13 (by decide), hx13_b17])
        obtain ⟨sb20, rb20, hpcb20, hmb20, hrb20⟩ := step_j_ex (idx := 1878) (target := lbl_dbra_next)
          (by omega) hpcb19 dec_1878 (pc_jal_fwd (off := 92) (by decide) (by simp [lbl_dbra_next]))
        have hdst_b18 : getS sb18 (lay.bAddr dst c) FP_L_B = B dst c := by
          rw [getS_of_mem_eq hmb18]
          refine (getS_congr fun j hj => hmemb7_e _ (by
            have := (hbdst_ok.word hj).1; unfold MEMORY_BYTES at this; omega) (fun h => by
              unfold InRange at h; simp only [FPLayout.bAddr] at h; omega)).trans hdst13
        have hse_b18 : getS sb18 (lay.slot 14) FP_L_B = B src c * qv := by rw [getS_of_mem_eq hmb18, hse7]
        have hres20 : getS sb20 (lay.bAddr dst c) FP_L_B = B dst c + qv * B src c := by
          rw [getS_of_mem_eq hmb20]
          have hfa := hfit_add c hck
          have hsum : B dst c + B src c * qv = B dst c + qv * B src c := by ring
          have h1 := getS_add_of_bi_add hLB_pos hadd19
            (by rw [hdst_b18, hse_b18, hsum]; exact (abs_lt.mp hfa).1.le)
            (by rw [hdst_b18, hse_b18, hsum]; exact (abs_lt.mp hfa).2)
          rw [hdst_b18, hse_b18, hsum] at h1; exact h1
        have r_part1 : GuardedRunsLe regions s13 sb7 (16 + (4 + 15 * FP_L_B)) (16 + (4 + 15 * FP_L_B)) :=
          ((((((GuardedRunsLe.of_exact rb1).thenDo rb2).thenDo rb3).thenDo
            ((GuardedRunsLe.of_exact rb4).thenDo (GuardedRunsLe.of_exact rb5))).thenDo
            (GuardedRunsLe.of_exact rb6)).thenDo rb7).mono (by omega) (by omega)
        have r_part2 : GuardedRunsLe regions sb7 sb20 (19 + (4 + 15 * FP_L_B)) (19 + (4 + 15 * FP_L_B)) :=
          ((((((((((((GuardedRunsLe.of_exact rb8).thenDo (GuardedRunsLe.of_exact rb9)).thenDo
            (GuardedRunsLe.of_exact rb10)).thenDo (GuardedRunsLe.of_exact rb11)).thenDo
            (GuardedRunsLe.of_exact rb12)).thenDo (GuardedRunsLe.of_exact rb13)).thenDo
            (GuardedRunsLe.of_exact rb14)).thenDo (GuardedRunsLe.of_exact rb15)).thenDo rb16).thenDo
            ((GuardedRunsLe.of_exact rb17).thenDo (GuardedRunsLe.of_exact rb18))).thenDo rb19).thenDo
            (GuardedRunsLe.of_exact rb20)).mono (by omega) (by omega)
        have hmem_all : MemExcept s13 sb20 (fun a =>
            InRange a (lay.slot 14) (lay.slot 14 + 8 * FP_L_B) ∨
            InRange a (lay.bAddr dst c) (lay.bAddr dst c + 8 * FP_L_B)) :=
          (hmemb7_e.mono fun _ h => Or.inl h).trans
            ((((MemExcept.of_mem_eq hmb18 _).trans (MemExcept.of_memOnlyIn_range hmemb19)).trans
              (MemExcept.of_mem_eq hmb20 _)).mono fun _ h => Or.inr h)
        exact ⟨sb20, (r_part1.thenDo r_part2).mono (by omega) (by omega), hpcb20,
          FPRegs.of_sregs (fun r _ => hrb20 r) (FPRegs.of_leaf hregb19 hregsb18), hmem_all, hres20⟩
    obtain ⟨s14, r14, hpc14, hregs14, hmem14, hres14⟩ := hbranch
    -- 1901..1904: c := c + 1; J dbra_lp
    have hdisj_hdr_br : ∀ off < 128, ¬ (InRange (lay.sb + off) (lay.slot 14) (lay.slot 14 + 8 * FP_L_B) ∨
        InRange (lay.sb + off) (lay.bAddr dst c) (lay.bAddr dst c + 8 * FP_L_B)) := fun off hoff h => by
      unfold InRange at h; simp only [FPLayout.slot, FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h
      rcases h with h | h <;> omega
    have hmem_s_14 : MemExcept s s14 (fun a =>
        InRange a (lay.slot 14) (lay.slot 14 + 8 * FP_L_B) ∨
        InRange a (lay.bAddr dst c) (lay.bAddr dst c + 8 * FP_L_B)) :=
      ((hmem12_e.trans (MemExcept.of_mem_eq hm13 _)).mono fun _ h => Or.inl h).trans hmem14
    obtain ⟨s15, r15, hpc15, hm15, hx5_15, hr15⟩ := step_ld_ex (idx := 1901) (addr := lay.sb + 88)
      (by omega) hpc14 dec_1901
      (by rw [hregs14.hx21, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
      hs11.1 hs11.2.1 (lay.hdr_ok.toRead.word (show 11 < 32 by decide)).2.2 (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx5_16, hr16⟩ := step_addi_nat_ex (idx := 1902) (off := 1)
      (by omega) hpc15 dec_1902 (by rw [hx5_15, hmem_s_14 _ (by omega) (hdisj_hdr_br 88 (by omega)), hc_w])
      (by decide) rfl (by decide)
    obtain ⟨s17, r17, hpc17, hsd17_eq, hsd17_ne, hr17⟩ := step_sd_ex (idx := 1903) (addr := lay.sb + 88)
      (by omega) hpc16 dec_1903
      (by rw [hr16 .x21 (by decide), hr15 .x21 (by decide), hregs14.hx21,
              show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
      hs11.1 hs11.2.1 hs11.2.2
    obtain ⟨s18, r18, hpc18, hm18, hr18⟩ := step_j_ex (idx := 1904) (target := lbl_dbra_lp)
      (by omega) hpc17 dec_1904 (pc_jal_bwd (off := 2096900) (by decide) (by decide) (by omega) (by simp [lbl_dbra_lp]))
    have hregs18 : FPRegs lay s18 := FPRegs.of_sregs (fun r hr => by
      have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr18 r).trans ((hr17 r).trans ((hr16 r h5).trans (hr15 r h5)))) hregs14
    have hmem_14_18 : MemExcept s14 s18 (fun a => a = lay.sb + 88) := fun a ha hne_a => by
      rw [rdW_of_mem_eq hm18, hsd17_ne a ha hne_a, rdW_of_mem_eq (hm16.trans hm15)]
    have hmem_s_18 : MemExcept s s18 (AddmulMod lay dst) := by
      refine (hmem_s_14.mono fun a ha => ?_).trans (hmem_14_18.mono fun a ha => ?_)
      · unfold AddmulMod InRange at *; rcases ha with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · simp only [FPLayout.bAddr] at h
          exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
      · unfold AddmulMod InRange; exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hBf⟩ := ih (c + 1) s18 (by omega) hpc18 hregs18
      (by rw [hmem_14_18 _ (by omega) (by omega), hmem_s_14 _ (by omega) (hdisj_hdr_br 8 (by omega)), hra])
      (by rw [hmem_14_18 _ (by omega) (by omega), hmem_s_14 _ (by omega) (hdisj_hdr_br 64 (by omega)), hdst_w])
      (by rw [hmem_14_18 _ (by omega) (by omega), hmem_s_14 _ (by omega) (hdisj_hdr_br 72 (by omega)), hsrc_w])
      (by rw [hmem_14_18 _ (by omega) (by omega), hmem_s_14 _ (by omega) (hdisj_hdr_br 80 (by omega)), hq_w])
      (by rw [rdW_of_mem_eq hm18, hsd17_eq, hx5_16])
      (fun r hr col hcol => by
        by_cases hrc : r = dst ∧ col = c
        · rcases hrc with ⟨rfl, rfl⟩
          rw [if_pos ⟨rfl, by omega⟩]
          refine (getS_congr fun j hj => hmem_14_18 _ (by
            have := (hbdst_ok.word hj).1; unfold MEMORY_BYTES at this; omega) (by
              simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)).trans hres14
        · have hdisj_b : ∀ j < FP_L_B, ¬ (InRange (lay.bAddr r col + 8 * j) (lay.slot 14) (lay.slot 14 + 8 * FP_L_B) ∨
              InRange (lay.bAddr r col + 8 * j) (lay.bAddr dst c) (lay.bAddr dst c + 8 * FP_L_B)) := fun j hj hm => by
            unfold InRange at hm; simp only [FPLayout.bAddr] at hm
            rcases hm with h | h
            · omega
            · by_cases hrd : r = dst
              · subst hrd
                have hne_c : col ≠ c := fun hc_eq => hrc ⟨rfl, hc_eq⟩
                rcases lt_or_gt_of_ne hne_c with hlt | hgt
                · have hle1 : (col + 1) * (8 * FP_L_B) ≤ c * (8 * FP_L_B) := Nat.mul_le_mul_right _ hlt
                  have hring : (col + 1) * (8 * FP_L_B) = col * (8 * FP_L_B) + 8 * FP_L_B := by ring
                  omega
                · have hle2 : (c + 1) * (8 * FP_L_B) ≤ col * (8 * FP_L_B) := Nat.mul_le_mul_right _ hgt
                  have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
                  omega
              · have hoff1 : col * (8 * FP_L_B) + 8 * j < lay.bStride := by
                  have : (col + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hcol; linarith
                rcases lt_or_gt_of_ne hrd with hlt | hgt
                · have : r * lay.bStride + lay.bStride ≤ dst * lay.bStride := by
                    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
                  omega
                · have : dst * lay.bStride + lay.bStride ≤ r * lay.bStride := by
                    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hgt
                  omega
          have heq := getS_congr fun j hj =>
            (hmem_14_18 _ (by have := ((lay.bAddr_ok hr hcol).word hj).1; unfold MEMORY_BYTES at this; omega)
              (by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)).trans
              (hmem_s_14 _ (by have := ((lay.bAddr_ok hr hcol).word hj).1; unfold MEMORY_BYTES at this; omega)
                (hdisj_b j hj))
          rw [heq, hB r hr col hcol]
          by_cases hrd : r = dst
          · subst hrd
            have hne_c : col ≠ c := fun hc_eq => hrc ⟨rfl, hc_eq⟩
            by_cases hlt : col < c
            · simp [hlt, show col < c + 1 by omega]
            · simp [hlt, show ¬ (col < c + 1) by omega]
          · simp [hrd])
    have r_pre13 : GuardedRunsLe regions s s13 (19 + (3 + 8 * FP_L_B)) (19 + (3 + 8 * FP_L_B)) :=
      ((((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
        (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
        (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
        (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo r9).thenDo
        ((GuardedRunsLe.of_exact r10).thenDo (GuardedRunsLe.of_exact r11))).thenDo r12).thenDo
        (GuardedRunsLe.of_exact r13)).mono (by omega) (by omega)
    have r_post : GuardedRunsLe regions s14 s18 4 4 :=
      ((((GuardedRunsLe.of_exact r15).thenDo (GuardedRunsLe.of_exact r16)).thenDo
        (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).mono (by omega) (by omega)
    have hstep_cy : (rem' + 1) * (58 + (3 + 8 * FP_L_B) + (4 + 15 * FP_L_B) + (4 + 15 * FP_L_B)) =
        rem' * (58 + (3 + 8 * FP_L_B) + (4 + 15 * FP_L_B) + (4 + 15 * FP_L_B)) +
          (58 + (3 + 8 * FP_L_B) + (4 + 15 * FP_L_B) + (4 + 15 * FP_L_B)) :=
      Nat.succ_mul _ _
    exact ⟨sf, ((r_pre13.thenDo r14).thenDo (r_post.thenDo rf)).mono (by omega) (by omega),
      hpcf, hregsf, hmem_s_18.trans hmemf, hBf⟩

/-- Verified `db_row_addmul` (`1836..1906`): computes `B[dst][c] += qv * B[src][c]` (`c = 0..k-1`),
touching ONLY `AddmulMod lay dst`. -/
theorem run_db_row_addmul {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (B : Nat → Nat → Int) {dst src ret : Nat} {qv : Int} {s : State}
    (hdst : dst < k) (hsrc : src < k) (hne : dst ≠ src)
    (hLB_pos : 0 < FP_L_B) (hLB_le_W : FP_L_B ≤ FP_L_W) (hLB_lt : 8 * FP_L_B < 2048)
    (hq_lo : -(2 ^ 63 : Int) < qv) (hq_hi : qv < 2 ^ 63)
    (hfit_mul : ∀ c < k, |B src c| * |qv| < 2 ^ (64 * FP_L_B - 1))
    (hfit_add : ∀ c < k, |B dst c + qv * B src c| < 2 ^ (64 * FP_L_B - 1))
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_row_addmul))
    (hregs : FPRegs lay s)
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 src)
    (hx12 : s.getReg .x12 = BitVec.ofInt 64 qv)
    (hB : ∀ r < k, ∀ c < k, getS s (lay.bAddr r c) FP_L_B = B r c) :
    ∃ sf : State,
      GuardedRunsLe regions s sf (cyDbRowAddmul k) (cyDbRowAddmul k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs lay sf ∧
      MemExcept s sf (AddmulMod lay dst) ∧
      (∀ r < k, ∀ c < k, getS sf (lay.bAddr r c) FP_L_B = addmulRow B dst src qv r c) := by
  have hsb_lt := lay.sb_lt_pow64
  have hs1 := lay.hdr_ok.word (show 1 < 32 by decide)
  have hs8 := lay.hdr_ok.word (show 8 < 32 by decide)
  have hs9 := lay.hdr_ok.word (show 9 < 32 by decide)
  have hs10 := lay.hdr_ok.word (show 10 < 32 by decide)
  have hs11 := lay.hdr_ok.word (show 11 < 32 by decide)
  obtain ⟨s1, r1, hpc1, hsd1_eq, hsd1_ne, hr1⟩ := step_sd_ex (idx := 1836) (addr := lay.sb + 8)
    (by omega) hpc dec_1836
    (by rw [hregs.hx21, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
    hs1.1 hs1.2.1 hs1.2.2
  obtain ⟨s2, r2, hpc2, hsd2_eq, hsd2_ne, hr2⟩ := step_sd_ex (idx := 1837) (addr := lay.sb + 64)
    (by omega) hpc1 dec_1837
    (by rw [hr1 .x21, hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs8.1 hs8.2.1 hs8.2.2
  obtain ⟨s3, r3, hpc3, hsd3_eq, hsd3_ne, hr3⟩ := step_sd_ex (idx := 1838) (addr := lay.sb + 72)
    (by omega) hpc2 dec_1838
    (by rw [hr2 .x21, hr1 .x21, hregs.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
    hs9.1 hs9.2.1 hs9.2.2
  obtain ⟨s4, r4, hpc4, hsd4_eq, hsd4_ne, hr4⟩ := step_sd_ex (idx := 1839) (addr := lay.sb + 80)
    (by omega) hpc3 dec_1839
    (by rw [hr3 .x21, hr2 .x21, hr1 .x21, hregs.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
    hs10.1 hs10.2.1 hs10.2.2
  obtain ⟨s5, r5, hpc5, hsd5_eq, hsd5_ne, hr5⟩ := step_sd_ex (idx := 1840) (addr := lay.sb + 88)
    (by omega) hpc4 dec_1840
    (by rw [hr4 .x21, hr3 .x21, hr2 .x21, hr1 .x21, hregs.hx21, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
    hs11.1 hs11.2.1 hs11.2.2
  have hregs5 : FPRegs lay s5 := FPRegs.of_sregs (fun r _ =>
    (hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r))))) hregs
  have hmem5 : MemExcept s s5 (AddmulMod lay dst) := fun a ha hdisj => by
    have h1 : a ≠ lay.sb + 8 := fun h => hdisj (Or.inl h)
    have h2 : a ≠ lay.sb + 64 := fun h => hdisj (Or.inr (Or.inl ⟨by omega, by omega⟩))
    have h3 : a ≠ lay.sb + 72 := fun h => hdisj (Or.inr (Or.inl ⟨by omega, by omega⟩))
    have h4 : a ≠ lay.sb + 80 := fun h => hdisj (Or.inr (Or.inl ⟨by omega, by omega⟩))
    have h5 : a ≠ lay.sb + 88 := fun h => hdisj (Or.inr (Or.inl ⟨by omega, by omega⟩))
    rw [hsd5_ne a ha h5, hsd4_ne a ha h4, hsd3_ne a ha h3, hsd2_ne a ha h2, hsd1_ne a ha h1]
  obtain ⟨sf, rf, hpcf, hregsf, hmemf, hBf⟩ := dbra_loop lay B hdst hsrc hne hLB_pos hLB_le_W hLB_lt
    hq_lo hq_hi hfit_mul hfit_add hret k 0 s5 (by omega) hpc5 hregs5
    (by rw [hsd5_ne _ (by omega) (by omega), hsd4_ne _ (by omega) (by omega),
            hsd3_ne _ (by omega) (by omega), hsd2_ne _ (by omega) (by omega), hsd1_eq, hra])
    (by rw [hsd5_ne _ (by omega) (by omega), hsd4_ne _ (by omega) (by omega),
            hsd3_ne _ (by omega) (by omega), hsd2_eq, hr1 .x10, hx10])
    (by rw [hsd5_ne _ (by omega) (by omega), hsd4_ne _ (by omega) (by omega), hsd3_eq, hr2 .x11, hr1 .x11, hx11])
    (by rw [hsd5_ne _ (by omega) (by omega), hsd4_eq, hr3 .x12, hr2 .x12, hr1 .x12, hx12])
    (by rw [hsd5_eq, getReg_x0])
    (fun r hr col hcol => by
      simp only [Nat.not_lt_zero, and_false, ↓reduceIte]
      refine (getS_congr fun j hj => ?_).trans (hB r hr col hcol)
      have hlt64 : lay.bAddr r col + 8 * j < 2 ^ 64 := by
        have := ((lay.bAddr_ok hr hcol).word hj).1; unfold MEMORY_BYTES at this; omega
      have hge_b : lay.sb + 256 ≤ lay.bAddr r col + 8 * j := by
        simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega
      rw [hsd5_ne _ hlt64 (by omega), hsd4_ne _ hlt64 (by omega), hsd3_ne _ hlt64 (by omega),
          hsd2_ne _ hlt64 (by omega), hsd1_ne _ hlt64 (by omega)])
  have r_pre : GuardedRunsLe regions s s5 5 5 :=
    (((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
      (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
      (GuardedRunsLe.of_exact r5)).mono (by omega) (by omega)
  exact ⟨sf, (r_pre.thenDo rf).mono (by unfold cyDbRowAddmul; omega) (by unfold cyDbRowAddmul; omega),
    hpcf, hregsf, hmem5.trans hmemf, hBf⟩

end HermiteSVP.Gen

end _mod_Submission_GenFPEuclidPrimal

section _mod_Submission_GenFPEuclidPrimalLoop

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
    (hx : x.natAbs < 2 ^ Bu) (hBu : 2 ^ Bu < 2 ^ 62) :
    -(2 ^ 63 : Int) < x ∧ x < 2 ^ 63 := by omega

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
    (dlay : DBKZLayout regions k inL outL) (a q : Nat) (addr : Nat) : Prop :=
  addr = dlay.sb + 8 ∨
  InRange addr (dlay.sb + 64) (dlay.sb + 96) ∨
  InRange addr (dlay.slot 14) (dlay.slot 14 + 8 * FP_L_B) ∨
  InRange addr (dlay.bBase + a * dlay.bStride) (dlay.bBase + (a + q) * dlay.bStride) ∨
  InRange addr dlay.uBase (dlay.uBase + 8 * DBKZ_K)

/-- Memory modified by `fp_euclid_primal`: `PrimalWMod` plus `db + 0` and `db + 24..64` (preserving `DB_TOURS` at `db + 8` and `DB_IDX` at `db + 16`). -/
def PrimalEuclidMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) (a q : Nat) (addr : Nat) : Prop :=
  PrimalWMod dlay a q addr ∨ addr = dlay.db ∨ InRange addr (dlay.db + 24) (dlay.db + 64)

theorem primalEuclidMod_to_dbkzLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) {a q addr : Nat} (haq : a + q ≤ k)
    (h : PrimalEuclidMod dlay a q addr) : DBKZLoopMod dlay addr := by
  have hord : dlay.sb + 128 ≤ dlay.slot 14 ∧ dlay.slot 14 + 8 * FP_L_W ≤ dlay.slot 20 ∧
      dlay.bBase + k * dlay.bStride ≤ dlay.db ∧ dlay.dualSb ≤ dlay.dualSlot 20 ∧
      dlay.uBase + 8 * DBKZ_K ≤ dlay.dualSlot 20 := by
    refine ⟨by simp only [FPLayout.slot, FPLayout.tb]; omega,
            by simp only [FPLayout.slot]; omega, ?_, ?_, ?_⟩
    · have h2 := dlay.enumEnd_eq; have h3 := dlay.sbEnd_eq
      simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase,
        FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bStride, DBKZLayout.db] at h2 h3 ⊢
      omega
    · simp only [DBKZLayout.dualSlot, DBKZLayout.dualTb]; omega
    · simp only [DBKZLayout.dualSlot, DBKZLayout.dualTb, DBKZLayout.dualSb, DBKZLayout.dualMuEnd,
        DBKZLayout.dualMuBase, DBKZLayout.uBase]; omega
  have haq_str : (a + q) * dlay.bStride ≤ k * dlay.bStride := Nat.mul_le_mul_right _ haq
  have hLBW : FP_L_B ≤ FP_L_W := by decide
  unfold PrimalEuclidMod PrimalWMod InRange at h
  unfold DBKZLoopMod InRange
  rcases h with (h|h|h|h|h)|h|h
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))

-- =====================================================================
-- 2. Cycle Budgets & Verified `ep_cp`, `ep_w_lp`, `ep_r_lp`, `fp_euclid_primal`
-- =====================================================================

def cyEuclidPrimalStep (k : Nat) : Nat :=
  47 + max (cyDbRowAddmul k) (cyDbRowSwap k)

def cyEuclidPrimal (k q Bu : Nat) : Nat :=
  60 + 9 * q + q * (54 + (4 * Bu + 5) * cyEuclidPrimalStep k)

private theorem ep_cp_loop {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) {q : Nat} (bestX : Nat → Int)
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
    have := dlay.hKN
    have : FP_N < 2 ^ 20 := by decide
    omega
  have hbx_lt_u : dlay.bestXBase + 8 * DBKZ_K ≤ dlay.uBase := by
    have h1 := dlay.enumEnd_eq
    have hkeq := dlay.hK_eq
    simp only [DBKZLayout.uBase, DBKZLayout.db, EnumLayout.enumEnd, EnumLayout.sjBase,
      EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase,
      EnumLayout.hiBase, EnumLayout.bestXBase] at h1 ⊢; omega
  have hu_lt64 : dlay.uBase + 8 * DBKZ_K < 2 ^ 64 := by
    have := dlay.hdbkz_lt; unfold dbkzExtraWords at this; simp only [DBKZLayout.uBase, DBKZLayout.db]; omega
  intro rem
  induction rem with
  | zero =>
    intro j s hj hpc hregs hx5 hx6 hx7 hx11 hx28 hbx hu
    have hge : ¬ BitVec.slt (s.getReg .x28) (s.getReg .x11) := by
      rw [hx28, hx11, bv64_slt_of_nat_lt63 (by omega) (by omega)]; omega
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_bge_ex (idx := 1924) (target := lbl_ep_r_init)
      (by omega) hpc dec_1924 (Or.inl ⟨hge, pc_branch_fwd (off := 32) (by decide) (by simp [lbl_ep_r_init])⟩)
    exact ⟨s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpc1,
      FPRegs.of_sregs (fun r _ => hr1 r) hregs, (hr1 .x5).trans hx5, (hr1 .x11).trans hx11,
      MemExcept.of_mem_eq hm1 _, fun t ht => by rw [rdW_of_mem_eq hm1]; exact hu t (by omega)⟩
  | succ rem' ih =>
    intro j s hj hpc hregs hx5 hx6 hx7 hx11 hx28 hbx hu
    have hjq : j < q := by omega
    have hjK : j < DBKZ_K := by omega
    have hlt_j : BitVec.slt (s.getReg .x28) (s.getReg .x11) = true := by
      rw [hx28, hx11, bv64_slt_of_nat_lt63 (by omega) (by omega)]; omega
    have hbx_w := dlay.bestXArr_ok.toRead.word (by rw [dlay.hK_eq]; exact hjK)
    have hu_w := dlay.uArr_ok.word hjK
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_bge_ex (idx := 1924) (target := 1925)
      (by omega) hpc dec_1924 (Or.inr ⟨hlt_j, rfl⟩)
    obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_slli3_nat_ex (idx := 1925) (by omega) hpc1 dec_1925
      ((hr1 .x28).trans hx28) (by omega) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx30_3, hr3⟩ := step_add_nat_ex (idx := 1926) (by omega) hpc2 dec_1926
      ((hr2 .x6 (by decide)).trans ((hr1 .x6).trans hx6)) hx29_2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx31_4, hr4⟩ := step_ld_ex (idx := 1927) (addr := dlay.bestXAddr j)
      (by omega) hpc3 dec_1927
      (by rw [hx30_3, sext12_zero, BitVec.add_zero]; rfl) hbx_w.1 hbx_w.2.1 hbx_w.2.2 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx30_5, hr5⟩ := step_add_nat_ex (idx := 1928) (by omega) hpc4 dec_1928
      ((hr4 .x7 (by decide)).trans ((hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7))))
      ((hr4 .x29 (by decide)).trans ((hr3 .x29 (by decide)).trans hx29_2)) (by decide)
    obtain ⟨s6, r6, hpc6, hsd6_eq, hsd6_ne, hr6⟩ := step_sd_ex (idx := 1929) (addr := dlay.uAddr j)
      (by omega) hpc5 dec_1929
      (by rw [hx30_5, sext12_zero, BitVec.add_zero]; rfl) hu_w.1 hu_w.2.1 hu_w.2.2
    obtain ⟨s7, r7, hpc7, hm7, hx28_7, hr7⟩ := step_addi_nat_ex (idx := 1930) (off := 1) (by omega) hpc6 dec_1930
      ((hr6 .x28).trans ((hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans
        ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28))))))
      (by decide) rfl (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_j_ex (idx := 1931) (target := lbl_ep_cp)
      (by omega) hpc7 dec_1931 (pc_jal_bwd (off := 2097124) (by decide) (by decide) (by omega) (by simp [lbl_ep_cp]))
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
        have := (dlay.bestXArr_ok.word (i := t) (by rw [dlay.hK_eq]; omega)).1
        unfold MEMORY_BYTES at this; simp only [EnumLayout.bestXAddr]; omega
      have hne : dlay.bestXAddr t ≠ dlay.uAddr j := by
        simp only [EnumLayout.bestXAddr, DBKZLayout.uAddr]; omega
      exact (hmem_s_8 _ hlt64 hne).trans (hbx t ht)
    have hu8 : ∀ t < j + 1, rdW s8 (dlay.uAddr t) = BitVec.ofInt 64 (bestX t) := fun t ht => by
      by_cases htj : t = j
      · rw [htj, rdW_of_mem_eq (hm8.trans hm7), hsd6_eq, hr5 .x31 (by decide), hx31_4,
            rdW_of_mem_eq (hm3.trans (hm2.trans hm1)), hbx j hjq]
      · exact (hmem_s_8 _ (by simp only [DBKZLayout.uAddr]; omega)
          (by simp only [DBKZLayout.uAddr]; omega)).trans (hu t (by omega))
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
      (hmem_s_8.mono fun a ha => by subst ha; unfold InRange; simp only [DBKZLayout.uAddr]; omega).trans hmemf,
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
    (dlay : DBKZLayout regions k inL outL) {a q r Phi0 Bu ret : Nat}
    (haq : a + q ≤ k) (hq : q ≤ DBKZ_K) (hr1 : 1 ≤ r) (hrq : r < q)
    (hLB_pos : 0 < FP_L_B) (hLB_le_W : FP_L_B ≤ FP_L_W) (hLB_lt : 8 * FP_L_B < 2048)
    (hLmu_lt : 8 * FP_L_MU < 2048) (hMult_lt : 2 * DBKZ_K + 3 < 2048) (hConst_lt : 8 * (16 + 4 * DBKZ_K) < 2048)
    (hBu_lt : 2 ^ Bu < 2 ^ 62)
    (hPhi_fit : (Phi0 : Int) < 2 ^ (64 * FP_L_B - 1))
    (hret : 4096 + 4 * ret < 2 ^ 64) :
    ∀ (fuel : Nat) (u : Nat → Int) (B : Nat → Nat → Int) (s : State),
      euclidMeasure (u (r - 1)) (u r) ≤ fuel →
      (∀ t < q, (u t).natAbs < 2 ^ Bu) →
      primalPhi k a q u B ≤ Phi0 →
      (∀ t < q, rowMax k B (a + t) ≤ Phi0) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ep_w_lp) →
      FPRegs dlay.toFPLayout s →
      DBKZPtrs dlay s →
      rdW s (dlay.db + 0) = BitVec.ofNat 64 (4096 + 4 * ret) →
      rdW s (dlay.db + 24) = BitVec.ofNat 64 a →
      rdW s (dlay.db + 40) = BitVec.ofNat 64 r →
      (∀ t < q, rdW s (dlay.uAddr t) = BitVec.ofInt 64 (u t)) →
      (∀ row < k, ∀ c < k, getS s (dlay.bAddr row c) FP_L_B = B row c) →
      ∃ (sf : State) (u' : Nat → Int) (B' : Nat → Nat → Int),
        GuardedRunsLe regions s sf
          (22 + fuel * cyEuclidPrimalStep k) (22 + fuel * cyEuclidPrimalStep k) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ep_r_next) ∧
        FPRegs dlay.toFPLayout sf ∧
        MemExcept s sf (PrimalWMod dlay a q) ∧
        SameRowBlock a q (toFinRow k B) (toFinRow k B') ∧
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
    have := dlay.hdbkz_lt; unfold dbkzExtraWords at this; simp only [DBKZLayout.uBase, DBKZLayout.db]; omega
  have hdb3 := dlay.dbHdr_ok.toRead.word (show 3 < 24 by decide)
  have hdb5 := dlay.dbHdr_ok.toRead.word (show 5 < 24 by decide)
  have hdb8 := dlay.dbHdr_ok.toRead.word (show 8 < 24 by decide)
  have hur_ok := dlay.uArr_ok.word (by omega : r < DBKZ_K)
  have hum_ok := dlay.uArr_ok.word (by omega : r - 1 < DBKZ_K)
  have hur_rd := dlay.uArr_ok.toRead.word (by omega : r < DBKZ_K)
  have hum_rd := dlay.uArr_ok.toRead.word (by omega : r - 1 < DBKZ_K)
  have haddr_prev : dlay.uAddr r - 8 = dlay.uAddr (r - 1) := by
    simp only [DBKZLayout.uAddr]; omega
  have hdisj_db_u : ∀ off < 192, ∀ t < DBKZ_K, dlay.db + off ≠ dlay.uAddr t := fun off hoff t _ => by
    simp only [DBKZLayout.uAddr, DBKZLayout.uBase]; omega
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
      DBKZLayout.db, DBKZLayout.uAddr, DBKZLayout.uBase] at h1 h2 ⊢
    omega
  intro fuel
  induction fuel with
  | zero =>
    intro u B s hmeas hu_b hphi hrmax hpc hregs hptrs hra_w ha_w hr_w hu_w hB
    have hur0 : u r = 0 := by
      by_contra hne
      unfold euclidMeasure at hmeas; rw [if_neg hne] at hmeas
      split_ifs at hmeas <;> omega
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_calc_db_ex (dlay := dlay) (idx := 1946)
      (by omega) hN_lt hLmu_lt hMult_lt hConst_lt (by decide) (by decide) (by decide) hpc hregs
      dec_1946 dec_1947 dec_1948 dec_1949 dec_1950 dec_1951 dec_1952 dec_1953 dec_1954 dec_1955
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 1956) (addr := dlay.db + 40)
      (by omega) hpc1 dec_1956
      (by rw [hx5_1, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5.1 hdb5.2.1 hdb5.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (idx := 1957) (addr := dlay.db + 64)
      (by omega) hpc2 dec_1957
      (by rw [hr2 .x5 (by decide), hx5_1, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hdb8.1 hdb8.2.1 hdb8.2.2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx29_4, hr4⟩ := step_slli3_nat_ex (idx := 1958) (by omega) hpc3 dec_1958
      (by rw [hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, hr_w]) (by omega) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx30_5, hr5⟩ := step_add_nat_ex (idx := 1959) (by omega) hpc4 dec_1959
      (by rw [hr4 .x7 (by decide), hx7_3, rdW_of_mem_eq (hm2.trans hm1), hptrs.hpu]) hx29_4 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx31_6, hr6⟩ := step_ld_ex (idx := 1960) (addr := dlay.uAddr r)
      (by omega) hpc5 dec_1960
      (by rw [hx30_5, sext12_zero, BitVec.add_zero]; rfl) hur_rd.1 hur_rd.2.1 hur_rd.2.2 (by decide)
    have hm6s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
    have hx31_zero : s6.getReg .x31 = s6.getReg .x0 := by
      rw [hx31_6, rdW_of_mem_eq (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))), hu_w r hrq, hur0, getReg_x0]; rfl
    obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_beq_ex (idx := 1961) (target := lbl_ep_r_next)
      (by omega) hpc6 dec_1961 (Or.inl ⟨hx31_zero, pc_branch_fwd (off := 116) (by decide) (by simp [lbl_ep_r_next])⟩)
    have hm7s : s7.mem = s.mem := hm7.trans hm6s
    have hregs7 : FPRegs dlay.toFPLayout s7 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 ∧ reg ≠ .x29 ∧ reg ≠ .x30 ∧ reg ≠ .x31 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr7 reg).trans ((hr6 reg hne_r.2.2.2.2.2.2).trans ((hr5 reg hne_r.2.2.2.2.2.1).trans
        ((hr4 reg hne_r.2.2.2.2.1).trans ((hr3 reg hne_r.2.2.1).trans ((hr2 reg hne_r.2.2.2.1).trans
          (hr1 reg hne_r.1 hne_r.2.1))))))) hregs
    have r_all : GuardedRunsLe regions s s7 22 22 :=
      ((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
        (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).mono (by omega) (by omega)
    exact ⟨s7, u, B, r_all.mono (by omega) (by omega), hpc7, hregs7, MemExcept.of_mem_eq hm7s _,
      sameRowBlock_refl _, fun _ _ => rfl, hur0, fun _ _ _ _ => rfl, fun h => ⟨h, hur0⟩, hu_b, hphi, hrmax,
      fun t ht => (rdW_of_mem_eq hm7s _).trans (hu_w t ht),
      fun row hrow c hc => (getS_of_mem_eq hm7s _ _).trans (hB row hrow c hc)⟩
  | succ fuel' ih =>
    intro u B s hmeas hu_b hphi hrmax hpc hregs hptrs hra_w ha_w hr_w hu_w hB
    -- Step 1946..1960: calc_db, load r, uBase, ur = u[r]
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_calc_db_ex (dlay := dlay) (idx := 1946)
      (by omega) hN_lt hLmu_lt hMult_lt hConst_lt (by decide) (by decide) (by decide) hpc hregs
      dec_1946 dec_1947 dec_1948 dec_1949 dec_1950 dec_1951 dec_1952 dec_1953 dec_1954 dec_1955
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 1956) (addr := dlay.db + 40)
      (by omega) hpc1 dec_1956
      (by rw [hx5_1, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5.1 hdb5.2.1 hdb5.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (idx := 1957) (addr := dlay.db + 64)
      (by omega) hpc2 dec_1957
      (by rw [hr2 .x5 (by decide), hx5_1, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hdb8.1 hdb8.2.1 hdb8.2.2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx29_4, hr4⟩ := step_slli3_nat_ex (idx := 1958) (by omega) hpc3 dec_1958
      (by rw [hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, hr_w]) (by omega) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx30_5, hr5⟩ := step_add_nat_ex (idx := 1959) (by omega) hpc4 dec_1959
      (by rw [hr4 .x7 (by decide), hx7_3, rdW_of_mem_eq (hm2.trans hm1), hptrs.hpu]) hx29_4 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx31_6, hr6⟩ := step_ld_ex (idx := 1960) (addr := dlay.uAddr r)
      (by omega) hpc5 dec_1960
      (by rw [hx30_5, sext12_zero, BitVec.add_zero]; rfl) hur_rd.1 hur_rd.2.1 hur_rd.2.2 (by decide)
    have hm6s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
    have hregs6 : FPRegs dlay.toFPLayout s6 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 ∧ reg ≠ .x29 ∧ reg ≠ .x30 ∧ reg ≠ .x31 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr6 reg hne_r.2.2.2.2.2.2).trans ((hr5 reg hne_r.2.2.2.2.2.1).trans
        ((hr4 reg hne_r.2.2.2.2.1).trans ((hr3 reg hne_r.2.2.1).trans ((hr2 reg hne_r.2.2.2.1).trans
          (hr1 reg hne_r.1 hne_r.2.1)))))) hregs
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
    have r_pre6 : GuardedRunsLe regions s s6 19 19 :=
      (((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
        (GuardedRunsLe.of_exact r6)).mono (by omega) (by omega)
    by_cases hur0 : u r = 0
    · -- Exit immediately via 1961 -> ep_r_next
      have hx31_z : s6.getReg .x31 = s6.getReg .x0 := by rw [hx31_6_eq, hur0, getReg_x0]; rfl
      obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_beq_ex (idx := 1961) (target := lbl_ep_r_next)
        (by omega) hpc6 dec_1961 (Or.inl ⟨hx31_z, pc_branch_fwd (off := 116) (by decide) (by simp [lbl_ep_r_next])⟩)
      exact ⟨s7, u, B, (r_pre6.thenDo (GuardedRunsLe.of_exact r7)).mono (by omega) (by omega),
        hpc7, FPRegs.of_sregs (fun reg _ => hr7 reg) hregs6, MemExcept.of_mem_eq (hm7.trans hm6s) _,
        sameRowBlock_refl _, fun _ _ => rfl, hur0, fun _ _ _ _ => rfl, fun h => ⟨h, hur0⟩, hu_b, hphi, hrmax,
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
      obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_beq_ex (idx := 1961) (target := 1962)
        (by omega) hpc6 dec_1961 (Or.inr ⟨hx31_nz, rfl⟩)
      obtain ⟨s8, r8, hpc8, hm8, hx29_8, hr8⟩ := step_ld_ex (idx := 1962) (addr := dlay.uAddr (r - 1))
        (by omega) hpc7 dec_1962
        (by rw [hr7 .x30, hx30_6, show (4088 : BitVec 12) = BitVec.ofNat 12 (4096 - 8) from rfl,
                bv64_add_sext12_neg_nat (by decide) (by decide) (by simp [DBKZLayout.uAddr]; omega)
                  (by simp [DBKZLayout.uAddr]; omega), haddr_prev])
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
            SameRowBlock a q (toFinRow k B) (toFinRow k B1) ∧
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
        obtain ⟨sw1, rw1, hpcw1, hsdw1_eq, hsdw1_ne, hrw1⟩ := step_sd_ex (idx := 1983) (addr := dlay.uAddr (r - 1))
          (by omega) hpc_sw dec_1983
          (by rw [hx30sw, show (4088 : BitVec 12) = BitVec.ofNat 12 (4096 - 8) from rfl,
                  bv64_add_sext12_neg_nat (by decide) (by decide) (by simp [DBKZLayout.uAddr]; omega)
                    (by simp [DBKZLayout.uAddr]; omega), haddr_prev])
          hum_ok.1 hum_ok.2.1 hum_ok.2.2
        obtain ⟨sw2, rw2, hpcw2, hsdw2_eq, hsdw2_ne, hrw2⟩ := step_sd_ex (idx := 1984) (addr := dlay.uAddr r)
          (by omega) hpcw1 dec_1984
          (by rw [hrw1 .x30, hx30sw, sext12_zero, BitVec.add_zero])
          hur_ok.1 hur_ok.2.1 hur_ok.2.2
        obtain ⟨sw3, rw3, hpcw3, hmw3, hx6w3, hrw3⟩ := step_ld_ex (idx := 1985) (addr := dlay.db + 24)
          (by omega) hpcw2 dec_1985
          (by rw [hrw2 .x5, hrw1 .x5, hx5sw, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl,
                  bv64_add_sext12_nat (by decide)])
          hdb3.1 hdb3.2.1 hdb3.2.2 (by decide)
        obtain ⟨sw4, rw4, hpcw4, hmw4, hx11w4, hrw4⟩ := step_add_nat_ex (idx := 1986) (by omega) hpcw3 dec_1986
          (by rw [hx6w3, hsdw2_ne _ (by omega) (hdisj_db_u 24 (by omega) r (by omega)),
                  hsdw1_ne _ (by omega) (hdisj_db_u 24 (by omega) (r - 1) (by omega)),
                  rdW_of_mem_eq hmsw, ha_w])
          (by rw [hrw3 .x28 (by decide), hrw2 .x28, hrw1 .x28, hx28sw]) (by decide)
        obtain ⟨sw5, rw5, hpcw5, hmw5, hx10w5, hrw5⟩ := step_addi_neg1_ex (idx := 1987) (by omega) hpcw4 dec_1987
          hx11w4 (by omega) (by omega) (by decide)
        obtain ⟨sw6, rw6, hpcw6, hmw6, hx1w6, hrw6⟩ := step_jal_ex (idx := 1988) (target := lbl_db_row_swap)
          (by omega) hpcw5 dec_1988 (pc_jal_bwd (off := 2096488) (by decide) (by decide) (by omega) (by simp [lbl_db_row_swap])) (by decide)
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
          (r1 := a + r - 1) (r2 := a + r) (ret := 1989) (by omega) (by omega) (by omega) dlay.bBase_end_lt63 (by omega)
          hpcw6 hregsw6 hx1w6 (by rw [hrw6 .x10 (by decide), hx10w5])
          (by rw [hrw6 .x11 (by decide), hrw5 .x11 (by decide), hx11w4]) hBsw6
        obtain ⟨sw8, rw8, hpcw8, hmw8, hrw8⟩ := step_j_ex (idx := 1989) (target := lbl_ep_w_lp)
          (by omega) hpcw7 dec_1989 (pc_jal_bwd (off := 2096980) (by decide) (by decide) (by omega) (by simp [lbl_ep_w_lp]))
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
              exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp only [DBKZLayout.uAddr]; omega,
                by simp only [DBKZLayout.uAddr]; omega⟩)))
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
            simp only [DBKZLayout.uAddr, DBKZLayout.uBase, DBKZLayout.db, EnumLayout.eb,
              FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
              FPLayout.dBase, FPLayout.btmpBase] at h1 h2 ⊢
            rintro (h | h) <;> omega
          rw [rdW_of_mem_eq hmw8, hmemw7 _ (by simp only [DBKZLayout.uAddr]; omega) hdisj_u_row,
              rdW_of_mem_eq (hmw6.trans (hmw5.trans (hmw4.trans hmw3)))]
          simp only [u1]
          by_cases htm : t = r - 1
          · rw [htm, if_pos rfl, hsdw2_ne _ (by simp only [DBKZLayout.uAddr]; omega)
              (by simp only [DBKZLayout.uAddr]; omega), hsdw1_eq, hx31sw]
          · rw [if_neg htm]
            by_cases htr : t = r
            · rw [htr, if_pos rfl, hsdw2_eq, hrw1 .x29, hx29sw]
            · rw [if_neg htr, hsdw2_ne _ (by simp only [DBKZLayout.uAddr]; omega) (by simp only [DBKZLayout.uAddr]; omega),
                  hsdw1_ne _ (by simp only [DBKZLayout.uAddr]; omega) (by simp only [DBKZLayout.uAddr]; omega),
                  rdW_of_mem_eq hmsw, hu_w t ht]
        exact ⟨sw8, u1, B1, r_sw_all, hpcw8, FPRegs.of_sregs (fun reg _ => hrw8 reg) hregsw7,
          hmem_all, sameRowBlock_swap (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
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
          SameRowBlock a q (toFinRow k B) (toFinRow k B1) →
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
              (22 + (fuel' + 1) * cyEuclidPrimalStep k) (22 + (fuel' + 1) * cyEuclidPrimalStep k) ∧
            sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ep_r_next) ∧
            FPRegs dlay.toFPLayout sf ∧
            MemExcept s sf (PrimalWMod dlay a q) ∧
            SameRowBlock a q (toFinRow k B) (toFinRow k B') ∧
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
          simp only [DBKZLayout.uBase, DBKZLayout.db, EnumLayout.eb, FPLayout.sbEnd,
            FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase,
            FPLayout.slot, FPLayout.tb] at he hs hm
          rcases hm with h|h|h|h|h <;> omega
        have hptrs_n : DBKZPtrs dlay snext := {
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
          hmem_n.trans hmemf, sameRowBlock_trans hblk1 hblk2,
          fun c hc => (hsum2 c hc).trans (hsum1 c hc), hur'0,
          fun t ht h1 h2 => (hoth2 t ht h1 h2).trans (hoth1 t ht h1 h2),
          fun h0 => let ⟨h1, h2⟩ := hnz2 h0; hnz1 h1 h2, hub2, hphi2, hrm2, hu'w, hBf⟩
      -- Dispatch on um = 0 vs um != 0 at PC 1963
      have r_pre8 : GuardedRunsLe regions s s8 21 21 :=
        ((r_pre6.thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).mono (by omega) (by omega)
      by_cases hum0 : u (r - 1) = 0
      · have hx29_z : s8.getReg .x29 = s8.getReg .x0 := by rw [hx29_8_eq, hum0, getReg_x0]; rfl
        obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_beq_ex (idx := 1963) (target := lbl_ep_swap)
          (by omega) hpc8 dec_1963 (Or.inl ⟨hx29_z, pc_branch_fwd (off := 80) (by decide) (by simp [lbl_ep_swap])⟩)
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
        obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_beq_ex (idx := 1963) (target := 1964)
          (by omega) hpc8 dec_1963 (Or.inr ⟨hx29_nz, rfl⟩)
        obtain ⟨s10, r10, hpc10, hm10, hx13_10, hr10⟩ := step_mv_bv_ex (idx := 1964) (by omega) hpc9 dec_1964
          ((hr9 .x29).trans hx29_8_eq) (by decide)
        -- 1965..1966 -> 1967: x13 := BitVec.ofNat 64 (u (r - 1)).natAbs
        have habs_m : ∃ s11 : State, GuardedRunsLe regions s10 s11 2 2 ∧
            s11.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ep_abs1) ∧ s11.mem = s10.mem ∧
            s11.getReg .x13 = BitVec.ofNat 64 (u (r - 1)).natAbs ∧
            (∀ reg, reg ≠ .x13 → s11.getReg reg = s10.getReg reg) := by
          have hslt_m : BitVec.slt (s10.getReg .x13) (s10.getReg .x0) = true ↔ u (r - 1) < 0 := by
            rw [hx13_10, getReg_x0, BitVec.slt_iff_toInt_lt, BitVec.toInt_zero, bv64_toInt_ofInt (by omega) (by omega)]
          by_cases hm_neg : u (r - 1) < 0
          · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 1965) (target := 1966)
              (by omega) hpc10 dec_1965 (Or.inr ⟨hslt_m.mpr hm_neg, rfl⟩)
            obtain ⟨sb, rb, hpcb, hmb, hx13b, hrb⟩ := step_neg_int_ex (idx := 1966) (x := u (r - 1))
              (by omega) hpca dec_1966 ((hra .x13).trans hx13_10) (by decide)
            have hnat : BitVec.ofInt 64 (-u (r - 1)) = BitVec.ofNat 64 (u (r - 1)).natAbs := by
              rw [show (-u (r - 1)) = ((u (r - 1)).natAbs : Int) by omega, bv64_ofInt_natCast]
            exact ⟨sb, ((GuardedRunsLe.of_exact ra).thenDo (GuardedRunsLe.of_exact rb)).mono (by omega) (by omega),
              hpcb, hmb.trans hma, hx13b.trans hnat, fun reg hne => (hrb reg hne).trans (hra reg)⟩
          · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 1965) (target := lbl_ep_abs1)
              (by omega) hpc10 dec_1965 (Or.inl ⟨fun h => hm_neg (hslt_m.mp h), pc_branch_fwd (off := 8) (by decide) (by simp [lbl_ep_abs1])⟩)
            have hnat : BitVec.ofInt 64 (u (r - 1)) = BitVec.ofNat 64 (u (r - 1)).natAbs := by
              conv_lhs => rw [show u (r - 1) = ((u (r - 1)).natAbs : Int) by omega]
              rw [bv64_ofInt_natCast]
            exact ⟨sa, (GuardedRunsLe.of_exact ra).mono (by omega) (by omega), hpca, hma,
              (hra .x13).trans (hx13_10.trans hnat), fun reg _ => hra reg⟩
        obtain ⟨s11, r11, hpc11, hm11, hx13_11, hr11⟩ := habs_m
        obtain ⟨s12, r12, hpc12, hm12, hx14_12, hr12⟩ := step_mv_bv_ex (idx := 1967) (by omega) hpc11 dec_1967
          ((hr11 .x31 (by decide)).trans ((hr10 .x31 (by decide)).trans ((hr9 .x31).trans hx31_8))) (by decide)
        -- 1968..1969 -> 1970: x14 := BitVec.ofNat 64 (u r).natAbs
        have habs_r : ∃ s13 : State, GuardedRunsLe regions s12 s13 2 2 ∧
            s13.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ep_abs2) ∧ s13.mem = s12.mem ∧
            s13.getReg .x14 = BitVec.ofNat 64 (u r).natAbs ∧
            (∀ reg, reg ≠ .x14 → s13.getReg reg = s12.getReg reg) := by
          have hslt_r : BitVec.slt (s12.getReg .x14) (s12.getReg .x0) = true ↔ u r < 0 := by
            rw [hx14_12, getReg_x0, BitVec.slt_iff_toInt_lt, BitVec.toInt_zero, bv64_toInt_ofInt (by omega) (by omega)]
          by_cases hr_neg : u r < 0
          · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 1968) (target := 1969)
              (by omega) hpc12 dec_1968 (Or.inr ⟨hslt_r.mpr hr_neg, rfl⟩)
            obtain ⟨sb, rb, hpcb, hmb, hx14b, hrb⟩ := step_neg_int_ex (idx := 1969) (x := u r)
              (by omega) hpca dec_1969 ((hra .x14).trans hx14_12) (by decide)
            have hnat : BitVec.ofInt 64 (-u r) = BitVec.ofNat 64 (u r).natAbs := by
              rw [show (-u r) = ((u r).natAbs : Int) by omega, bv64_ofInt_natCast]
            exact ⟨sb, ((GuardedRunsLe.of_exact ra).thenDo (GuardedRunsLe.of_exact rb)).mono (by omega) (by omega),
              hpcb, hmb.trans hma, hx14b.trans hnat, fun reg hne => (hrb reg hne).trans (hra reg)⟩
          · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 1968) (target := lbl_ep_abs2)
              (by omega) hpc12 dec_1968 (Or.inl ⟨fun h => hr_neg (hslt_r.mp h), pc_branch_fwd (off := 8) (by decide) (by simp [lbl_ep_abs2])⟩)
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
        have r_pre13 : GuardedRunsLe regions s s13 28 28 :=
          ((((((r_pre8.thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo r11).thenDo
            (GuardedRunsLe.of_exact r12)).thenDo r13)).mono (by omega) (by omega)
        have hslt_abs : BitVec.slt (s13.getReg .x14) (s13.getReg .x13) = true ↔ (u r).natAbs < (u (r - 1)).natAbs := by
          rw [hx14_13, hx13_13, bv64_slt_of_nat_lt63 (by omega) (by omega)]
        by_cases hlt_abs : (u r).natAbs < (u (r - 1)).natAbs
        · -- Swap branch via 1970 -> ep_swap
          obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_blt_ex (idx := 1970) (target := lbl_ep_swap)
            (by omega) hpc13 dec_1970 (Or.inl ⟨hslt_abs.mpr hlt_abs, pc_branch_fwd (off := 52) (by decide) (by simp [lbl_ep_swap])⟩)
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
          obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_blt_ex (idx := 1970) (target := 1971)
            (by omega) hpc13 dec_1970 (Or.inr ⟨fun h => hlt_abs (hslt_abs.mp h), rfl⟩)
          obtain ⟨s15, r15, hpc15, hm15, hx12_15, hr15⟩ := step_divu_nat_ex (idx := 1971) (by omega) hpc14 dec_1971
            ((hr14 .x14).trans hx14_13) ((hr14 .x13).trans hx13_13)
            (by omega) (Int.natAbs_pos.mpr hum0) (by omega) (by decide)
          obtain ⟨s16, r16, hpc16, hm16, hx15_16, hr16⟩ := step_xor_ex (idx := 1972) (by omega) hpc15 dec_1972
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
            · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 1973) (target := 1974)
                (by omega) hpc16 dec_1973 (Or.inr ⟨hslt_xor.mpr hneg_s, rfl⟩)
              obtain ⟨sb, rb, hpcb, hmb, hx12b, hrb⟩ := step_neg_int_ex (idx := 1974)
                (x := ((u r).natAbs / (u (r - 1)).natAbs : Nat))
                (by omega) hpca dec_1974 ((hra .x12).trans hx12_16) (by decide)
              have hqv_eq : qv = -(((u r).natAbs / (u (r - 1)).natAbs : Nat) : Int) := by
                simp only [qv, truncQ, if_pos hneg_s]
              exact ⟨sb, ((GuardedRunsLe.of_exact ra).thenDo (GuardedRunsLe.of_exact rb)).mono (by omega) (by omega),
                hpcb, hmb.trans hma, hx12b.trans (by rw [hqv_eq]), fun reg hne => (hrb reg hne).trans (hra reg)⟩
            · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 1973) (target := lbl_ep_q_pos)
                (by omega) hpc16 dec_1973 (Or.inl ⟨fun h => hneg_s (hslt_xor.mp h), pc_branch_fwd (off := 8) (by decide) (by simp [lbl_ep_q_pos])⟩)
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
          obtain ⟨s18, r18, hpc18, hm18, hx15_18, hr18⟩ := step_mul_int_ex (idx := 1975) (by omega) hpc17 dec_1975
            hx12_17 ((hkeep17 .x29 (by decide) (by decide) (by decide) (by decide)).trans hx29_8_eq) (by decide)
          obtain ⟨s19, r19, hpc19, hm19, hx31_19, hr19⟩ := step_sub_int_ex (idx := 1976) (by omega) hpc18 dec_1976
            ((hr18 .x31 (by decide)).trans ((hkeep17 .x31 (by decide) (by decide) (by decide) (by decide)).trans hx31_8))
            hx15_18 (by decide)
          obtain ⟨s20, r20, hpc20, hsd20_eq, hsd20_ne, hr20⟩ := step_sd_ex (idx := 1977) (addr := dlay.uAddr r)
            (by omega) hpc19 dec_1977
            (by rw [hr19 .x30 (by decide), hr18 .x30 (by decide),
                    hkeep17 .x30 (by decide) (by decide) (by decide) (by decide), hx30_8, sext12_zero, BitVec.add_zero])
            hur_ok.1 hur_ok.2.1 hur_ok.2.2
          obtain ⟨s21, r21, hpc21, hm21, hx6_21, hr21⟩ := step_ld_ex (idx := 1978) (addr := dlay.db + 24)
            (by omega) hpc20 dec_1978
            (by rw [hr20 .x5, hr19 .x5 (by decide), hr18 .x5 (by decide),
                    hkeep17 .x5 (by decide) (by decide) (by decide) (by decide), hx5_8,
                    show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
            hdb3.1 hdb3.2.1 hdb3.2.2 (by decide)
          have hm19s : s19.mem = s.mem :=
            hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans hm13s)))))
          obtain ⟨s22, r22, hpc22, hm22, hx11_22, hr22⟩ := step_add_nat_ex (idx := 1979) (by omega) hpc21 dec_1979
            (by rw [hx6_21, hsd20_ne _ (by omega) (hdisj_db_u 24 (by omega) r (by omega)),
                    rdW_of_mem_eq hm19s, ha_w])
            (by rw [hr21 .x28 (by decide), hr20 .x28, hr19 .x28 (by decide), hr18 .x28 (by decide),
                    hkeep17 .x28 (by decide) (by decide) (by decide) (by decide), hx28_8]) (by decide)
          obtain ⟨s23, r23, hpc23, hm23, hx10_23, hr23⟩ := step_addi_neg1_ex (idx := 1980) (by omega) hpc22 dec_1980
            hx11_22 (by omega) (by omega) (by decide)
          obtain ⟨s24, r24, hpc24, hm24, hx1_24, hr24⟩ := step_jal_ex (idx := 1981) (target := lbl_db_row_addmul)
            (by omega) hpc23 dec_1981 (pc_jal_bwd (off := 2096572) (by decide) (by decide) (by omega) (by simp [lbl_db_row_addmul])) (by decide)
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
            (dst := a + r - 1) (src := a + r) (ret := 1982) (qv := qv)
            (by omega) (by omega) (by omega) hLB_pos hLB_le_W hLB_lt
            hqv_i63.1 hqv_i63.2 hfit_mul hfit_add (by omega) hpc24 hregs24 hx1_24
            (by rw [hr24 .x10 (by decide), hx10_23])
            (by rw [hr24 .x11 (by decide), hr23 .x11 (by decide), hx11_22])
            (by rw [hr24 .x12 (by decide), hr23 .x12 (by decide), hr22 .x12 (by decide), hr21 .x12 (by decide),
                    hr20 .x12, hr19 .x12 (by decide), hr18 .x12 (by decide), hx12_17]) hB24
          obtain ⟨s26, r26, hpc26, hm26, hr26⟩ := step_j_ex (idx := 1982) (target := lbl_ep_w_lp)
            (by omega) hpc25 dec_1982 (pc_jal_bwd (off := 2097008) (by decide) (by decide) (by omega) (by simp [lbl_ep_w_lp]))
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
              exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp only [DBKZLayout.uAddr]; omega,
                by simp only [DBKZLayout.uAddr]; omega⟩)))).trans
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
              simp only [DBKZLayout.uAddr, DBKZLayout.uBase, DBKZLayout.db, EnumLayout.eb,
                FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
                FPLayout.dBase, FPLayout.btmpBase, FPLayout.slot, FPLayout.tb] at he hs ⊢
              rintro (h|h|h|h) <;> omega
            rw [rdW_of_mem_eq hm26, hmem25 _ (by simp only [DBKZLayout.uAddr]; omega) hdisj_add,
                rdW_of_mem_eq (hm24.trans (hm23.trans (hm22.trans hm21)))]
            simp only [u1]
            by_cases htr : t = r
            · rw [htr, if_pos rfl, hsd20_eq, hx31_19]
            · rw [if_neg htr, hsd20_ne _ (by simp only [DBKZLayout.uAddr]; omega) (by simp only [DBKZLayout.uAddr]; omega),
                  rdW_of_mem_eq hm19s, hu_w t ht]
          exact hfinish s26 u1 B1 r_div_step hpc26
            (FPRegs.of_sregs (fun reg _ => hr26 reg) hregs25) hmem_all
            (sameRowBlock_addmul (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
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
    (dlay : DBKZLayout regions k inL outL) {a q Phi0 Bu ret : Nat}
    (haq : a + q ≤ k) (hq : q ≤ DBKZ_K)
    (hLB_pos : 0 < FP_L_B) (hLB_le_W : FP_L_B ≤ FP_L_W) (hLB_lt : 8 * FP_L_B < 2048)
    (hLmu_lt : 8 * FP_L_MU < 2048) (hMult_lt : 2 * DBKZ_K + 3 < 2048) (hConst_lt : 8 * (16 + 4 * DBKZ_K) < 2048)
    (hBu_lt : 2 ^ Bu < 2 ^ 62)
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
      DBKZPtrs dlay s →
      rdW s (dlay.db + 0) = BitVec.ofNat 64 (4096 + 4 * ret) →
      rdW s (dlay.db + 24) = BitVec.ofNat 64 a →
      rdW s (dlay.db + 40) = BitVec.ofNat 64 r →
      (∀ t < q, rdW s (dlay.uAddr t) = BitVec.ofInt 64 (u t)) →
      (∀ row < k, ∀ c < k, getS s (dlay.bAddr row c) FP_L_B = B row c) →
      ∃ (sf : State) (g : Int) (B' : Nat → Nat → Int),
        GuardedRunsLe regions s sf
          (30 + r * (54 + (4 * Bu + 5) * cyEuclidPrimalStep k))
          (30 + r * (54 + (4 * Bu + 5) * cyEuclidPrimalStep k)) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        FPRegs dlay.toFPLayout sf ∧
        MemExcept s sf (PrimalEuclidMod dlay a q) ∧
        SameRowBlock a q (toFinRow k B) (toFinRow k B') ∧
        g ≠ 0 ∧
        (∀ c < k, g * B' a c = ∑ t ∈ Finset.range q, u t * B (a + t) c) ∧
        (∀ t < q, rowMax k B' (a + t) ≤ Phi0) ∧
        (∀ row < k, ∀ c < k, getS sf (dlay.bAddr row c) FP_L_B = B' row c) := by
  have hN_lt : FP_N < 2 ^ 20 := by decide
  have hkN := dlay.hkN
  have hdb_lt := dlay.db_lt_pow64
  have hdb0 := dlay.dbHdr_ok.toRead.word (show 0 < 24 by decide)
  have hdb5 := dlay.dbHdr_ok.word (show 5 < 24 by decide)
  have hdb5_rd := dlay.dbHdr_ok.toRead.word (show 5 < 24 by decide)
  intro r
  induction r with
  | zero =>
    intro u B s h0 hzero hnz hu_b hphi hrmax hpc hregs hptrs hra_w ha_w hr_w hu_w hB
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_calc_db_ex (dlay := dlay) (idx := 1934)
      (by omega) hN_lt hLmu_lt hMult_lt hConst_lt (by decide) (by decide) (by decide) hpc hregs
      dec_1934 dec_1935 dec_1936 dec_1937 dec_1938 dec_1939 dec_1940 dec_1941 dec_1942 dec_1943
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 1944) (addr := dlay.db + 40)
      (by omega) hpc1 dec_1944
      (by rw [hx5_1, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5_rd.1 hdb5_rd.2.1 hdb5_rd.2.2 (by decide)
    have hge0 : ¬ BitVec.slt (s2.getReg .x0) (s2.getReg .x28) := by
      rw [getReg_x0, hx28_2, rdW_of_mem_eq hm1, hr_w]; decide
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bge_ex (idx := 1945) (target := lbl_ep_done)
      (by omega) hpc2 dec_1945 (Or.inl ⟨hge0, pc_branch_fwd (off := 236) (by decide) (by simp [lbl_ep_done])⟩)
    have hregs3 : FPRegs dlay.toFPLayout s3 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x28 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr3 reg).trans ((hr2 reg hne_r.2.2).trans (hr1 reg hne_r.1 hne_r.2.1))) hregs
    obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ := step_calc_db_ex (dlay := dlay) (idx := 2004)
      (by omega) hN_lt hLmu_lt hMult_lt hConst_lt (by decide) (by decide) (by decide) hpc3 hregs3
      dec_2004 dec_2005 dec_2006 dec_2007 dec_2008 dec_2009 dec_2010 dec_2011 dec_2012 dec_2013
    obtain ⟨s5, r5, hpc5, hm5, hx1_5, hr5⟩ := step_ld_ex (idx := 2014) (addr := dlay.db + 0)
      (by omega) hpc4 dec_2014
      (by rw [hx5_4, sext12_zero, BitVec.add_zero]; simp) hdb0.1 hdb0.2.1 hdb0.2.2 (by decide)
    have hm5s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_ret_ex (idx := 2015) (target := ret)
      (by omega) hpc5 dec_2015 (by rw [hx1_5, rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1))), hra_w]) hret
    have hu0_nz : u 0 ≠ 0 := by
      obtain ⟨t, ht, htnz⟩ := hnz
      have ht0 : t = 0 := by omega
      subst ht0; exact htnz
    have hsum0 : ∀ c < k, u 0 * B a c = ∑ t ∈ Finset.range q, u t * B (a + t) c := fun c _ => by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro t ht hne; rw [hzero t (by omega) (Finset.mem_range.mp ht), zero_mul]
      · intro hc; exact absurd (Finset.mem_range.mpr h0) hc
    have r_all : GuardedRunsLe regions s s6 30 30 :=
      (((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo r4).thenDo
        (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).mono (by omega) (by omega)
    exact ⟨s6, u 0, B, r_all.mono (by omega) (by omega), hpc6,
      FPRegs.of_sregs (fun reg hreg => by
        have hne_r : reg ≠ .x1 ∧ reg ≠ .x5 ∧ reg ≠ .x6 := by
          rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr6 reg).trans ((hr5 reg hne_r.1).trans (hr4 reg hne_r.2.1 hne_r.2.2))) hregs3,
      MemExcept.of_mem_eq (hm6.trans hm5s) _, sameRowBlock_refl _, hu0_nz, hsum0, hrmax,
      fun row hrow c hc => (getS_of_mem_eq (hm6.trans hm5s) _ _).trans (hB row hrow c hc)⟩
  | succ r' ih =>
    intro u B s hrq hzero hnz hu_b hphi hrmax hpc hregs hptrs hra_w ha_w hr_w hu_w hB
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_calc_db_ex (dlay := dlay) (idx := 1934)
      (by omega) hN_lt hLmu_lt hMult_lt hConst_lt (by decide) (by decide) (by decide) hpc hregs
      dec_1934 dec_1935 dec_1936 dec_1937 dec_1938 dec_1939 dec_1940 dec_1941 dec_1942 dec_1943
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 1944) (addr := dlay.db + 40)
      (by omega) hpc1 dec_1944
      (by rw [hx5_1, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5_rd.1 hdb5_rd.2.1 hdb5_rd.2.2 (by decide)
    have hlt0 : BitVec.slt (s2.getReg .x0) (s2.getReg .x28) = true := by
      rw [getReg_x0, hx28_2, rdW_of_mem_eq hm1, hr_w,
          show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, bv64_slt_of_nat_lt63 (by omega) (by omega)]
      omega
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bge_ex (idx := 1945) (target := lbl_ep_w_lp)
      (by omega) hpc2 dec_1945 (Or.inr ⟨hlt0, rfl⟩)
    have hm3s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hregs3 : FPRegs dlay.toFPLayout s3 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x28 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr3 reg).trans ((hr2 reg hne_r.2.2).trans (hr1 reg hne_r.1 hne_r.2.1))) hregs
    have hptrs3 : DBKZPtrs dlay s3 := {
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
      simp only [DBKZLayout.uBase, DBKZLayout.db, EnumLayout.eb, FPLayout.sbEnd,
        FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase,
        FPLayout.slot, FPLayout.tb] at he hs hm
      rcases hm with h|h|h|h|h <;> omega
    -- 1990..2003: r := r - 1; J ep_r_lp
    obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_calc_db_ex (dlay := dlay) (idx := 1990)
      (by omega) hN_lt hLmu_lt hMult_lt hConst_lt (by decide) (by decide) (by decide) hpc4 hregs4
      dec_1990 dec_1991 dec_1992 dec_1993 dec_1994 dec_1995 dec_1996 dec_1997 dec_1998 dec_1999
    obtain ⟨s6, r6, hpc6, hm6, hx28_6, hr6⟩ := step_ld_ex (idx := 2000) (addr := dlay.db + 40)
      (by omega) hpc5 dec_2000
      (by rw [hx5_5, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5_rd.1 hdb5_rd.2.1 hdb5_rd.2.2 (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx28_7, hr7⟩ := step_addi_neg1_ex (idx := 2001) (by omega) hpc6 dec_2001
      (by rw [hx28_6, rdW_of_mem_eq hm5, hmem4 _ (by omega) (hdisj_db_w 40 (by omega)),
              rdW_of_mem_eq hm3s, hr_w]) (by omega) (by omega) (by decide)
    obtain ⟨s8, r8, hpc8, hsd8_eq, hsd8_ne, hr8⟩ := step_sd_ex (idx := 2002) (addr := dlay.db + 40)
      (by omega) hpc7 dec_2002
      (by rw [hr7 .x5 (by decide), hr6 .x5 (by decide), hx5_5,
              show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5.1 hdb5.2.1 hdb5.2.2
    obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_j_ex (idx := 2003) (target := lbl_ep_r_lp)
      (by omega) hpc8 dec_2003 (pc_jal_bwd (off := 2096876) (by decide) (by decide) (by omega) (by simp [lbl_ep_r_lp]))
    have hregs9 : FPRegs dlay.toFPLayout s9 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x28 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr9 reg).trans ((hr8 reg).trans ((hr7 reg hne_r.2.2).trans ((hr6 reg hne_r.2.2).trans
        (hr5 reg hne_r.1 hne_r.2.1))))) hregs4
    have hmem_4_9 : MemExcept s4 s9 (fun addr => addr = dlay.db + 40) := fun addr ha hne => by
      rw [rdW_of_mem_eq hm9, hsd8_ne addr ha hne, rdW_of_mem_eq (hm7.trans (hm6.trans hm5))]
    have hmem_s_9 : MemExcept s s9 (PrimalEuclidMod dlay a q) :=
      ((MemExcept.of_mem_eq hm3s _).trans hmem4 |>.mono fun _ h => Or.inl h).trans
        (hmem_4_9.mono fun addr ha => by subst ha; exact Or.inr (Or.inr ⟨by omega, by omega⟩))
    have hptrs9 : DBKZPtrs dlay s9 := {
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
        have := dlay.hdbkz_lt; unfold dbkzExtraWords at this; simp only [DBKZLayout.uAddr, DBKZLayout.uBase, DBKZLayout.db]; omega
      have hne : dlay.uAddr t ≠ dlay.db + 40 := by simp only [DBKZLayout.uAddr, DBKZLayout.uBase]; omega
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
            FPLayout.muRowBase, FPLayout.muBase, FPLayout.sbEnd, EnumLayout.eb, DBKZLayout.db] at he hs ⊢
          omega)).trans (hB4 row hrow c hc)
    obtain ⟨sf, g, B', rf, hpcf, hregsf, hmemf, hblkf, hgnz, hsumf, hrmf, hBf⟩ :=
      ih u1 B1 s9 (by omega) hzero_next hnz_next hub4 hphi4 hrm4 hpc9 hregs9 hptrs9
        ((hmem_4_9 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (hdisj_db_w 0 (by omega))).trans ((rdW_of_mem_eq hm3s _).trans hra_w)))
        ((hmem_4_9 _ (by omega) (by omega)).trans ((hmem4 _ (by omega) (hdisj_db_w 24 (by omega))).trans ((rdW_of_mem_eq hm3s _).trans ha_w)))
        (by rw [rdW_of_mem_eq hm9, hsd8_eq, hx28_7]; simp) hhu9 hB9
    have r_pre : GuardedRunsLe regions s s3 15 15 :=
      ((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).mono (by omega) (by omega)
    have r_post : GuardedRunsLe regions s4 s9 17 17 :=
      ((((r5.thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo
        (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).mono (by omega) (by omega)
    have hcy_r : (r' + 1) * (54 + (4 * Bu + 5) * cyEuclidPrimalStep k) =
        r' * (54 + (4 * Bu + 5) * cyEuclidPrimalStep k) + (54 + (4 * Bu + 5) * cyEuclidPrimalStep k) := by ring
    exact ⟨sf, g, B', (((r_pre.thenDo r4).thenDo r_post).thenDo rf).mono (by omega) (by omega),
      hpcf, hregsf, hmem_s_9.trans hmemf, sameRowBlock_trans hblk4 hblkf, hgnz,
      fun c hc => (hsumf c hc).trans (hsum4 c hc), hrmf, hBf⟩

/-- **Complete Verified `fp_euclid_primal` Theorem (`1907..2015`):**
Performs unimodular block insertion on `[a, a + q)` using `bestX[0..q-1]`, placing a nonzero
integer divisor `g * B'[a] = ∑ bestX[t] * B[a+t]` at row `a` while preserving `SameRowBlock a q`
and bounding all block entries by `Phi0`. -/
theorem run_fp_euclid_primal {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) (B : Nat → Nat → Int) (bestX : Nat → Int)
    {a q Phi0 Bu ret : Nat} {s : State}
    (hq1 : 1 ≤ q) (haq : a + q ≤ k) (hqK : q ≤ DBKZ_K)
    (hLB_pos : 0 < FP_L_B) (hLB_le_W : FP_L_B ≤ FP_L_W) (hLB_lt : 8 * FP_L_B < 2048)
    (hLmu_lt : 8 * FP_L_MU < 2048) (hMult_lt : 2 * DBKZ_K + 3 < 2048) (hConst_lt : 8 * (16 + 4 * DBKZ_K) < 2048)
    (hBu_lt : 2 ^ Bu < 2 ^ 62)
    (hPhi_fit : (Phi0 : Int) < 2 ^ (64 * FP_L_B - 1))
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hnz : ∃ t < q, bestX t ≠ 0)
    (hbx_b : ∀ t < q, (bestX t).natAbs < 2 ^ Bu)
    (hphi : primalPhi k a q bestX B ≤ Phi0)
    (hrmax : ∀ t < q, rowMax k B (a + t) ≤ Phi0)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_euclid_primal))
    (hregs : FPRegs dlay.toFPLayout s)
    (hptrs : DBKZPtrs dlay s)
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
      SameRowBlock a q (toFinRow k B) (toFinRow k B') ∧
      g ≠ 0 ∧
      (∀ c < k, g * B' a c = ∑ t ∈ Finset.range q, bestX t * B (a + t) c) ∧
      (∀ t < q, rowMax k B' (a + t) ≤ Phi0) ∧
      (∀ row < k, ∀ c < k, getS sf (dlay.bAddr row c) FP_L_B = B' row c) := by
  have hN_lt : FP_N < 2 ^ 20 := by decide
  have hkN := dlay.hkN
  have hdb_lt := dlay.db_lt_pow64
  have hdb0 := dlay.dbHdr_ok.word (show 0 < 24 by decide)
  have hdb3 := dlay.dbHdr_ok.word (show 3 < 24 by decide)
  have hdb4 := dlay.dbHdr_ok.word (show 4 < 24 by decide)
  have hdb5 := dlay.dbHdr_ok.word (show 5 < 24 by decide)
  have hdb8 := dlay.dbHdr_ok.toRead.word (show 8 < 24 by decide)
  have hdb13 := dlay.dbHdr_ok.toRead.word (show 13 < 24 by decide)
  have heb9 := dlay.ehdr_ok.toRead.word (show 9 < 16 by decide)
  -- 1907..1923: calc_db, save ra/a/q, load bestXBase & uBase, j=0
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_calc_db_ex (dlay := dlay) (idx := 1907)
    (by omega) hN_lt hLmu_lt hMult_lt hConst_lt (by decide) (by decide) (by decide) hpc hregs
    dec_1907 dec_1908 dec_1909 dec_1910 dec_1911 dec_1912 dec_1913 dec_1914 dec_1915 dec_1916
  obtain ⟨s2, r2, hpc2, hsd2_eq, hsd2_ne, hr2⟩ := step_sd_ex (idx := 1917) (addr := dlay.db + 0)
    (by omega) hpc1 dec_1917 (by rw [hx5_1, sext12_zero, BitVec.add_zero]; simp) hdb0.1 hdb0.2.1 hdb0.2.2
  obtain ⟨s3, r3, hpc3, hsd3_eq, hsd3_ne, hr3⟩ := step_sd_ex (idx := 1918) (addr := dlay.db + 24)
    (by omega) hpc2 dec_1918
    (by rw [hr2 .x5, hx5_1, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    hdb3.1 hdb3.2.1 hdb3.2.2
  obtain ⟨s4, r4, hpc4, hsd4_eq, hsd4_ne, hr4⟩ := step_sd_ex (idx := 1919) (addr := dlay.db + 32)
    (by omega) hpc3 dec_1919
    (by rw [hr3 .x5, hr2 .x5, hx5_1, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
    hdb4.1 hdb4.2.1 hdb4.2.2
  obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_ld_ex (idx := 1920) (addr := dlay.db + 104)
    (by omega) hpc4 dec_1920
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
    have := dlay.enumEnd_lt_pow64; have := dlay.enumEnd_eq; unfold fpEnumWords at this; omega
  have hdisj_eb : ¬ (dlay.eb + 72 = dlay.db ∨ InRange (dlay.eb + 72) (dlay.db + 24) (dlay.db + 64)) := by
    have := dlay.enumEnd_eq; unfold InRange fpEnumWords at *; simp only [DBKZLayout.db] at *; omega
  obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ := step_ld_ex (idx := 1921) (addr := dlay.eb + 72)
    (by omega) hpc5 dec_1921
    (by rw [hx6_5_eq, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
    heb9.1 heb9.2.1 heb9.2.2 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ := step_ld_ex (idx := 1922) (addr := dlay.db + 64)
    (by omega) hpc6 dec_1922
    (by rw [hr6 .x5 (by decide), hr5 .x5 (by decide), hr4 .x5, hr3 .x5, hr2 .x5, hx5_1,
            show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hdb8.1 hdb8.2.1 hdb8.2.2 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx28_8, hr8⟩ := step_li_nat_ex (idx := 1923) (rd_nat := 0)
    (by omega) hpc7 dec_1923 (by decide) rfl (by decide)
  have hm84 : s8.mem = s4.mem := hm8.trans (hm7.trans (hm6.trans hm5))
  have hregs8 : FPRegs dlay.toFPLayout s8 := FPRegs.of_sregs (fun reg hreg => by
    have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 := by
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr8 reg hne_r.2.2.2).trans ((hr7 reg hne_r.2.2.1).trans ((hr6 reg hne_r.2.1).trans
      ((hr5 reg hne_r.2.1).trans ((hr4 reg).trans ((hr3 reg).trans ((hr2 reg).trans
        (hr1 reg hne_r.1 hne_r.2.1)))))))) hregs
  have hbx_disj_db : ∀ t < q, ¬ (dlay.bestXAddr t = dlay.db ∨ InRange (dlay.bestXAddr t) (dlay.db + 24) (dlay.db + 64)) := fun t ht h => by
    have h1 := dlay.enumEnd_eq
    unfold InRange at h; simp only [DBKZLayout.db, EnumLayout.bestXAddr, EnumLayout.enumEnd,
      EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase,
      EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase] at h h1
    rw [dlay.hK_eq] at h; rcases h with h | h <;> omega
  obtain ⟨s9, r9, hpc9, hregs9, hx5_9, hx11_9, hmem9, hu9⟩ := ep_cp_loop dlay bestX hqK q 0 s8 (by omega)
    hpc8 hregs8
    (by rw [hr8 .x5 (by decide), hr7 .x5 (by decide), hr6 .x5 (by decide), hr5 .x5 (by decide),
            hr4 .x5, hr3 .x5, hr2 .x5, hx5_1])
    (by rw [hr8 .x6 (by decide), hr7 .x6 (by decide), hx6_6, rdW_of_mem_eq hm5, hmem_s_4 _ heb_lt64 hdisj_eb, hbx_ptr])
    (by rw [hr8 .x7 (by decide), hx7_7, rdW_of_mem_eq (hm6.trans hm5), hmem_s_4 _ (by omega) (by unfold InRange; omega), hptrs.hpu])
    (by rw [hr8 .x11 (by decide), hr7 .x11 (by decide), hr6 .x11 (by decide), hr5 .x11 (by decide),
            hr4 .x11, hr3 .x11, hr2 .x11, hr1 .x11 (by decide) (by decide), hx11])
    hx28_8
    (fun t ht => by
      have hlt64 : dlay.bestXAddr t < 2 ^ 64 := by
        have := (dlay.bestXArr_ok.word (i := t) (by rw [dlay.hK_eq]; omega)).1
        unfold MEMORY_BYTES at this; simp only [EnumLayout.bestXAddr]; omega
      rw [rdW_of_mem_eq hm84, hmem_s_4 _ hlt64 (hbx_disj_db t ht), hbx_w t ht])
    (fun t ht => by omega)
  -- 1932..1933: r := q - 1; SD r, 40(db)
  obtain ⟨s10, r10, hpc10, hm10, hx28_10, hr10⟩ := step_addi_neg1_ex (idx := 1932) (by omega) hpc9 dec_1932
    hx11_9 (by omega) (by omega) (by decide)
  obtain ⟨s11, r11, hpc11, hsd11_eq, hsd11_ne, hr11⟩ := step_sd_ex (idx := 1933) (addr := dlay.db + 40)
    (by omega) hpc10 dec_1933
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
    fun off hoff h => by unfold InRange at h; simp only [DBKZLayout.uBase] at h; omega
  have hptrs11 : DBKZPtrs dlay s11 := {
    hpu := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hpu,
    hpdsb := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hpdsb,
    hpdd := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hpdd,
    hpdmu := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hpdmu,
    hpdeb := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hpdeb,
    hpeb0 := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hpeb0,
    hs0 := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hs0,
    hs3 := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hs3,
    hs4 := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hs4,
    hs5 := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hs5,
    hs6 := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hs6,
    hs7 := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hs7,
    hs8 := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hs8,
    hs9 := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hs9,
    hs10 := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hs10,
    hs11 := (hmem_s_11 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hs11
  }
  have hra11 : rdW s11 (dlay.db + 0) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hsd11_ne _ (by omega) (by omega), rdW_of_mem_eq hm10, hmem9 _ (by omega) (hdisj_db_u9 0 (by omega)),
        rdW_of_mem_eq hm84, hsd4_ne _ (by omega) (by omega), hsd3_ne _ (by omega) (by omega), hsd2_eq,
        hr1 .x1 (by decide) (by decide), hra]
  have ha11 : rdW s11 (dlay.db + 24) = BitVec.ofNat 64 a := by
    rw [hsd11_ne _ (by omega) (by omega), rdW_of_mem_eq hm10, hmem9 _ (by omega) (hdisj_db_u9 24 (by omega)),
        rdW_of_mem_eq hm84, hsd4_ne _ (by omega) (by omega), hsd3_eq, hr2 .x10,
        hr1 .x10 (by decide) (by decide), hx10]
  have hu11 : ∀ t < q, rdW s11 (dlay.uAddr t) = BitVec.ofInt 64 (bestX t) := fun t ht => by
    have hlt64 : dlay.uAddr t < 2 ^ 64 := by
      have := dlay.hdbkz_lt; unfold dbkzExtraWords at this; simp only [DBKZLayout.uAddr, DBKZLayout.uBase, DBKZLayout.db]; omega
    rw [hsd11_ne _ hlt64 (by simp only [DBKZLayout.uAddr, DBKZLayout.uBase]; omega), rdW_of_mem_eq hm10, hu9 t ht]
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
          DBKZLayout.db, DBKZLayout.uBase] at he hs ⊢
        rintro ((h | h) | h) <;> omega)).trans (hB row hrow c hc)
  obtain ⟨sf, g, B', rf, hpcf, hregsf, hmemf, hblkf, hgnz, hsumf, hrmf, hBf⟩ :=
    ep_r_loop dlay haq hqK hLB_pos hLB_le_W hLB_lt hLmu_lt hMult_lt hConst_lt hBu_lt hPhi_fit hret
      (q - 1) bestX B s11 (by omega) (fun t h1 h2 => by omega)
      (by obtain ⟨t, ht, htnz⟩ := hnz; exact ⟨t, by omega, htnz⟩)
      hbx_b hphi hrmax hpc11 hregs11 hptrs11 hra11 ha11 (by rw [hsd11_eq, hx28_10]) hu11 hB11
  have r_pre : GuardedRunsLe regions s s11 (23 + 8 * q) (23 + 8 * q) :=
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
  have hcy_le : (23 + 8 * q) + (30 + (q - 1) * (54 + (4 * Bu + 5) * cyEuclidPrimalStep k)) ≤
      cyEuclidPrimal k q Bu := by
    unfold cyEuclidPrimal
    have : (q - 1) * (54 + (4 * Bu + 5) * cyEuclidPrimalStep k) ≤
        q * (54 + (4 * Bu + 5) * cyEuclidPrimalStep k) := Nat.mul_le_mul_right _ (by omega)
    omega
  exact ⟨sf, g, B', (r_pre.thenDo rf).mono hcy_le hcy_le, hpcf, hregsf, hmem_all, hblkf, hgnz, hsumf, hrmf, hBf⟩

end HermiteSVP.Gen

end _mod_Submission_GenFPEuclidPrimalLoop
