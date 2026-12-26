import Submission.GenFPLLL
import Submission.AnthropicLattice.FPDBKZBridge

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
-- 0. Additional RV64IM Steppers (`DIVU`, `XOR`, `mv_bv`)
-- =====================================================================

/-- Existential step for `DIVU rd, rs1, rs2` (4 cycles) on positive divisor `0 < b < 2^64`. -/
theorem step_divu_nat_ex {regions : MemoryRegions} {s : State} {idx a b : Nat} {rd rs1 rs2 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.DIVU rd rs1 rs2)))
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 a) (hrs2 : s.getReg rs2 = BitVec.ofNat 64 b)
    (ha : a < 2 ^ 64) (hb0 : 0 < b) (hb : b < 2 ^ 64) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 4 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (a / b) ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have hdiv : rv64_divu (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a / b) := by
    unfold rv64_divu
    have hne : (BitVec.ofNat 64 b == 0#64) = false := by
      simp only [beq_eq_false_iff_ne]
      intro hc
      have htn := congrArg BitVec.toNat hc
      rw [bv64_toNat_eq hb] at htn
      simp at htn; omega
    simp only [hne, Bool.false_eq_true, ite_false]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, bv64_toNat_eq ha, bv64_toNat_eq hb,
        bv64_toNat_eq (lt_of_le_of_lt (Nat.div_le_self a b) ha)]
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := BitVec.ofNat 64 (a / b))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, hrs2, hdiv]) hrd
  simpa only [instructionCycles] using h

/-- Existential step for `XOR rd, rs1, rs2` (1 cycle). -/
theorem step_xor_ex {regions : MemoryRegions} {s : State} {idx : Nat} {v1 v2 : BitVec 64}
    {rd rs1 rs2 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.XOR rd rs1 rs2)))
    (hrs1 : s.getReg rs1 = v1) (hrs2 : s.getReg rs2 = v2) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = v1 ^^^ v2 ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd) (val := v1 ^^^ v2)
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, hrs2]) hrd
  simpa only [instructionCycles] using h

/-- Existential step for signed `ADDI rd, rs1, 0` (`mv` on arbitrary `BitVec 64`). -/
theorem step_mv_bv_ex {regions : MemoryRegions} {s : State} {idx : Nat} {v : BitVec 64}
    {rd rs1 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd rs1 (0 : BitVec 12))))
    (hrs1 : s.getReg rs1 = v) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = v ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd) (val := v)
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, sext12_zero, BitVec.add_zero]) hrd
  simpa only [instructionCycles] using h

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

private theorem bv64_slt_of_nat_lt63 {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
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
    have h := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + r1 * (k * FP_L_B)) (n := k * FP_L_B) (by dsimp only [fpLayoutWords]; omega)
    rwa [show lay.sb + 8 * (32 + 21 * FP_L_W + r1 * (k * FP_L_B)) = lay.bBase + r1 * lay.bStride by
      simp [FPLayout.bBase, FPLayout.bStride, FPLayout.tb]; ring] at h
  have hrow2_ok : BufOk regions (lay.bBase + r2 * lay.bStride) (k * FP_L_B) true := by
    have hmul : r2 * (k * FP_L_B) + k * FP_L_B ≤ k * k * FP_L_B := by
      have : r2 * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr2
      have h1 : (r2 * k + k) * FP_L_B ≤ (k * k) * FP_L_B := Nat.mul_le_mul_right FP_L_B this
      linarith
    have h := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + r2 * (k * FP_L_B)) (n := k * FP_L_B) (by dsimp only [fpLayoutWords]; omega)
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
      rw [hx5, hx7, bv64_slt_of_nat_lt63 (by omega) hlt63_1]; omega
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
      rw [hx5, hx7, bv64_slt_of_nat_lt63 (by omega) hlt63_1]; omega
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
      rw [hx5_1, hc_w, hr1 .x8 (by decide), hregs.hx8, bv64_slt_of_nat_lt63 (by omega) (by omega)]; omega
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
      rw [hx5_1, hc_w, hr1 .x8 (by decide), hregs.hx8, bv64_slt_of_nat_lt63 (by omega) (by omega)]; omega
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


-- =====================================================================
-- 4. `PrefixSpanEqB` & `bD` Invariance for Row Ops Outside `[a, a + q)`
-- =====================================================================

/-- Swapping two rows inside `[a, a + q)` preserves `PrefixSpanEqB` at every boundary `m ≤ a ∨ a + q ≤ m`. -/
theorem prefixSpanEqB_of_swapRow_outside {k a q r1 r2 m : Nat} {B : Nat → Nat → Int}
    (ha1 : a ≤ r1) (hr1 : r1 < a + q) (hr1k : r1 < k)
    (ha2 : a ≤ r2) (hr2 : r2 < a + q) (hr2k : r2 < k)
    (hm : m ≤ k) (hout : m ≤ a ∨ a + q ≤ m) :
    PrefixSpanEqB (toFinRow k B) (toFinRow k (swapRow B r1 r2)) m hm := by
  have hdir : ∀ (B1 : Nat → Nat → Int) (v : Fin k → Int),
      memPrefixSpanB (toFinRow k B1) m hm v →
      memPrefixSpanB (toFinRow k (swapRow B1 r1 r2)) m hm v := by
    intro B1 v ⟨c, hc⟩
    rcases hout with hma | haqm
    · refine ⟨c, fun col => ?_⟩
      rw [hc col]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [toFinRow, swapRow, show t.val ≠ r1 by omega, show t.val ≠ r2 by omega, ite_false]
    · let perm : Fin m → Fin m := fun t =>
        if t.val = r1 then ⟨r2, by omega⟩ else if t.val = r2 then ⟨r1, by omega⟩ else t
      have hinv : ∀ t : Fin m, perm (perm t) = t := fun t => by
        dsimp only [perm]
        by_cases h1 : t.val = r1
        · simp only [h1, ite_true]
          by_cases h21 : r2 = r1
          · simp only [h21, ite_true]; exact Fin.ext (by dsimp only; omega)
          · simp only [h21, ite_false, ite_true]; exact Fin.ext (by dsimp only; omega)
        · simp only [h1, ite_false]
          by_cases h2 : t.val = r2
          · simp only [h2, ite_true]; exact Fin.ext (by dsimp only; omega)
          · simp only [h2, ite_false, h1]
      refine ⟨fun t => c (perm t), fun col => ?_⟩
      rw [hc col]
      refine Finset.sum_nbij perm (fun _ _ => Finset.mem_univ _)
        (fun t1 _ t2 _ h => by have := congrArg perm h; rwa [hinv, hinv] at this)
        (fun t _ => ⟨perm t, Finset.mem_univ _, hinv t⟩) (fun t _ => ?_)
      dsimp only
      rw [hinv t]
      simp only [toFinRow, swapRow, perm]
      by_cases h1 : t.val = r1
      · simp only [h1, ite_true]
        by_cases h21 : r2 = r1
        · simp only [h21, ite_true]
        · simp only [h21, ite_false, ite_true]
      · simp only [h1, ite_false]
        by_cases h2 : t.val = r2
        · simp only [h2, ite_true]
        · simp only [h2, ite_false, h1]
  have hsw_inv : swapRow (swapRow B r1 r2) r1 r2 = B := by
    funext r c; unfold swapRow
    by_cases h1 : r = r1
    · subst h1; by_cases h2 : r2 = r <;> simp [h2]
    · by_cases h2 : r = r2
      · subst h2; simp [h1]
      · simp [h1, h2]
  intro v
  refine ⟨hdir B v, fun hv => ?_⟩
  have h := hdir (swapRow B r1 r2) v hv
  rwa [hsw_inv] at h

/-- Adding `qv * B[src]` into `B[dst]` inside `[a, a + q)` preserves `PrefixSpanEqB` at every boundary `m ≤ a ∨ a + q ≤ m`. -/
theorem prefixSpanEqB_of_addmulRow_outside {k a q dst src m : Nat} {qv : Int} {B : Nat → Nat → Int}
    (hd1 : a ≤ dst) (hd2 : dst < a + q) (hdk : dst < k)
    (hs1 : a ≤ src) (hs2 : src < a + q) (hsk : src < k) (hne : dst ≠ src)
    (hm : m ≤ k) (hout : m ≤ a ∨ a + q ≤ m) :
    PrefixSpanEqB (toFinRow k B) (toFinRow k (addmulRow B dst src qv)) m hm := by
  have hdir : ∀ (B1 : Nat → Nat → Int) (q1 : Int) (v : Fin k → Int),
      memPrefixSpanB (toFinRow k B1) m hm v →
      memPrefixSpanB (toFinRow k (addmulRow B1 dst src q1)) m hm v := by
    intro B1 q1 v ⟨c, hc⟩
    rcases hout with hma | haqm
    · refine ⟨c, fun col => ?_⟩
      rw [hc col]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [toFinRow, addmulRow, show t.val ≠ dst by omega, ite_false]
    · let dF : Fin m := ⟨dst, by omega⟩
      let sF : Fin m := ⟨src, by omega⟩
      have hds_ne : dF ≠ sF := fun h => hne (congrArg Fin.val h)
      refine ⟨fun t => if t = sF then c sF - q1 * c dF else c t, fun col => ?_⟩
      rw [hc col]
      have hsplit1 : ∑ t : Fin m, c t * toFinRow k B1 ⟨t.val, by omega⟩ col =
          c dF * B1 dst col + c sF * B1 src col +
          ∑ t ∈ (Finset.univ.erase dF).erase sF, c t * B1 t.val col := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ dF),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hds_ne.symm, Finset.mem_univ sF⟩)]
        simp only [toFinRow, dF, sF]; ring
      have hsplit2 : ∑ t : Fin m, (if t = sF then c sF - q1 * c dF else c t) *
            toFinRow k (addmulRow B1 dst src q1) ⟨t.val, by omega⟩ col =
          c dF * (B1 dst col + q1 * B1 src col) + (c sF - q1 * c dF) * B1 src col +
          ∑ t ∈ (Finset.univ.erase dF).erase sF, c t * B1 t.val col := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ dF),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hds_ne.symm, Finset.mem_univ sF⟩)]
        have hrest : ∑ t ∈ (Finset.univ.erase dF).erase sF,
            (if t = sF then c sF - q1 * c dF else c t) *
              toFinRow k (addmulRow B1 dst src q1) ⟨t.val, by omega⟩ col =
            ∑ t ∈ (Finset.univ.erase dF).erase sF, c t * B1 t.val col := by
          refine Finset.sum_congr rfl fun t ht => ?_
          have h1 := (Finset.mem_erase.mp ht).1
          have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          have htd : t.val ≠ dst := fun h => h2 (Fin.ext h)
          simp only [h1, ite_false, toFinRow, addmulRow, htd]
        rw [hrest]
        simp only [hds_ne, ite_false, ite_true, toFinRow, addmulRow, dF, sF, hne.symm]
        ring
      rw [hsplit1, hsplit2]; ring
  have hinv : addmulRow (addmulRow B dst src qv) dst src (-qv) = B := by
    funext r c; unfold addmulRow
    by_cases h : r = dst
    · subst h; simp only [ite_true, hne.symm, ite_false]; ring
    · simp only [h, ite_false]
  intro v
  refine ⟨hdir B qv v, fun hv => ?_⟩
  have h := hdir (addmulRow B dst src qv) (-qv) v hv
  rwa [hinv] at h

/-- Any two row bases with equal integer `m`-prefix spans have identical leading `m × m` Gram determinant `bD`! -/
theorem bD_eq_of_prefixSpanEqB {k m : Nat} {B0 B1 : Fin k → Fin k → Int}
    (hdet0 : (Matrix.of B0).det ≠ 0) (hm : m ≤ k) (hspan : PrefixSpanEqB B0 B1 m hm) :
    bD (gramMat B1) m = bD (gramMat B0) m := by
  have hrow1 : ∀ i : Fin m, ∃ c : Fin m → Int, ∀ col : Fin k,
      B1 ⟨i.val, by omega⟩ col = ∑ t : Fin m, c t * B0 ⟨t.val, by omega⟩ col := fun i =>
    (hspan (B1 ⟨i.val, by omega⟩)).mpr ⟨fun t => if t = i then 1 else 0, fun col => by simp⟩
  have hrow0 : ∀ i : Fin m, ∃ c : Fin m → Int, ∀ col : Fin k,
      B0 ⟨i.val, by omega⟩ col = ∑ t : Fin m, c t * B1 ⟨t.val, by omega⟩ col := fun i =>
    (hspan (B0 ⟨i.val, by omega⟩)).mp ⟨fun t => if t = i then 1 else 0, fun col => by simp⟩
  choose U hU using hrow1
  choose V hV using hrow0
  let MU : Matrix (Fin m) (Fin m) Int := Matrix.of U
  let MV : Matrix (Fin m) (Fin m) Int := Matrix.of V
  let G0 : Matrix (Fin m) (Fin m) Int := Matrix.of fun a b => gramMat B0 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
  let G1 : Matrix (Fin m) (Fin m) Int := Matrix.of fun a b => gramMat B1 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
  have hG1 : G1 = MU * G0 * MU.transpose := by
    ext i j
    simp only [G1, G0, gramMat, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, MU]
    have h1 : ∀ col : Fin k, B1 ⟨i.val, by omega⟩ col * B1 ⟨j.val, by omega⟩ col =
        ∑ t : Fin m, ∑ s : Fin m, U i t * (B0 ⟨t.val, by omega⟩ col * B0 ⟨s.val, by omega⟩ col) * U j s := fun col => by
      rw [hU i col, hU j col, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
    simp_rw [h1]
    calc ∑ col : Fin k, ∑ t : Fin m, ∑ s : Fin m, U i t * (B0 ⟨t.val, by omega⟩ col * B0 ⟨s.val, by omega⟩ col) * U j s
        = ∑ t : Fin m, ∑ col : Fin k, ∑ s : Fin m, U i t * (B0 ⟨t.val, by omega⟩ col * B0 ⟨s.val, by omega⟩ col) * U j s :=
          Finset.sum_comm
      _ = ∑ t : Fin m, ∑ s : Fin m, ∑ col : Fin k, U i t * (B0 ⟨t.val, by omega⟩ col * B0 ⟨s.val, by omega⟩ col) * U j s :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ s : Fin m, ∑ t : Fin m, ∑ col : Fin k, U i t * (B0 ⟨t.val, by omega⟩ col * B0 ⟨s.val, by omega⟩ col) * U j s :=
          Finset.sum_comm
      _ = ∑ s : Fin m, (∑ t : Fin m, U i t * ∑ col : Fin k, B0 ⟨t.val, by omega⟩ col * B0 ⟨s.val, by omega⟩ col) * U j s := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
  have hG0 : G0 = MV * G1 * MV.transpose := by
    ext i j
    simp only [G1, G0, gramMat, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, MV]
    have h1 : ∀ col : Fin k, B0 ⟨i.val, by omega⟩ col * B0 ⟨j.val, by omega⟩ col =
        ∑ t : Fin m, ∑ s : Fin m, V i t * (B1 ⟨t.val, by omega⟩ col * B1 ⟨s.val, by omega⟩ col) * V j s := fun col => by
      rw [hV i col, hV j col, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
    simp_rw [h1]
    calc ∑ col : Fin k, ∑ t : Fin m, ∑ s : Fin m, V i t * (B1 ⟨t.val, by omega⟩ col * B1 ⟨s.val, by omega⟩ col) * V j s
        = ∑ t : Fin m, ∑ col : Fin k, ∑ s : Fin m, V i t * (B1 ⟨t.val, by omega⟩ col * B1 ⟨s.val, by omega⟩ col) * V j s :=
          Finset.sum_comm
      _ = ∑ t : Fin m, ∑ s : Fin m, ∑ col : Fin k, V i t * (B1 ⟨t.val, by omega⟩ col * B1 ⟨s.val, by omega⟩ col) * V j s :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ s : Fin m, ∑ t : Fin m, ∑ col : Fin k, V i t * (B1 ⟨t.val, by omega⟩ col * B1 ⟨s.val, by omega⟩ col) * V j s :=
          Finset.sum_comm
      _ = ∑ s : Fin m, (∑ t : Fin m, V i t * ∑ col : Fin k, B1 ⟨t.val, by omega⟩ col * B1 ⟨s.val, by omega⟩ col) * V j s := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
  have hd1 : bD (gramMat B1) m = MU.det ^ 2 * bD (gramMat B0) m := by
    unfold bD; rw [dite_eq_left hm, dite_eq_left hm]
    change G1.det = MU.det ^ 2 * G0.det
    rw [hG1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have hd0 : bD (gramMat B0) m = MV.det ^ 2 * bD (gramMat B1) m := by
    unfold bD; rw [dite_eq_left hm, dite_eq_left hm]
    change G0.det = MV.det ^ 2 * G1.det
    rw [hG0, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have hpos0 : 0 < bD (gramMat B0) m := bD_gram_pos B0 hdet0 hm
  have hprod : MU.det ^ 2 * MV.det ^ 2 = 1 := by
    have h1 : bD (gramMat B0) m * (MU.det ^ 2 * MV.det ^ 2) = bD (gramMat B0) m * 1 := by
      calc bD (gramMat B0) m * (MU.det ^ 2 * MV.det ^ 2)
          = MV.det ^ 2 * (MU.det ^ 2 * bD (gramMat B0) m) := by ring
        _ = MV.det ^ 2 * bD (gramMat B1) m := by rw [hd1]
        _ = bD (gramMat B0) m := hd0.symm
        _ = bD (gramMat B0) m * 1 := (mul_one _).symm
    exact mul_left_cancel₀ hpos0.ne' h1
  have hu_nn : 0 ≤ MU.det ^ 2 := sq_nonneg _
  have hu1 : MU.det ^ 2 = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hprod with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · omega
  rw [hd1, hu1, one_mul]

end HermiteSVP.Gen
