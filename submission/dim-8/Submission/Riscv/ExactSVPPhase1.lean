import Submission.Riscv.LLL
import Submission.Math.SVPBox

/-!
# Exact SVP Phase 1 Verification: In-Place Fixed-Point `μ̂` Precomputation (`PC 593..631`)

Provides:
1. Signed 64-bit `BitVec` arithmetic and comparison helpers for Exact SVP.
2. Exact SVP scratchpad address definitions (`xAddr`, `candAddr`, `radAddr`, `frameAddr`,
   `topSaveAddr`, `muHatAddr := mSlot`) and disjointness/access lemmas.
3. Full verification of Phase 1 (`PC 593..631`): precomputing
   `muHat[i, j] = roundDiv (2^24 * bareissFinal B i j) (gramDet B (j+1))`
   for `0 ≤ j < i < k` and storing it **in-place** in limb 0 of `mSlot sb i j`,
   in `≤ 3_500_000` cycles!
-/

namespace HermiteSVP.LLL.ExactSVP

open HermiteSVP HermiteSVP.Riscv RiscvZkvm.Rv64 HermiteSVP.LLL.Code HermiteSVP.LLL.RiscvCore
open HermiteSVP.LLL.Math HermiteSVP.LLL.BigInt HermiteSVP.LLL.Bareiss HermiteSVP.LLL.SVPBox
open scoped BigOperators

/-! ## 1. Signed 64-Bit `BitVec` Arithmetic & Comparison Helpers -/

lemma bv_ofInt_add (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

lemma bv_ofInt_sub (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofInt]
  omega

lemma bv_ofInt_mul (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) := by
  exact (BitVec.ofInt_mul (n := 64) a b).symm

lemma bv_ofInt_zero : BitVec.ofInt 64 0 = (0#64 : Word) := rfl

lemma bv_ofInt_ofNat (n : Nat) : BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  omega

lemma bv_ofInt_toInt_of_abs_lt {x : Int} (hx : |x| < 2 ^ 63) :
    (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  have ⟨h1, h2⟩ := abs_lt.mp hx
  exact Int.bmod_eq_of_le (by omega) (by omega)

lemma bv_ofInt_toInt_of_range {x : Int} (hlo : -(2 ^ 63) ≤ x) (hhi : x < 2 ^ 63) :
    (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

lemma bv_srai24_ofInt {s : Int} (hs : |s| < 2 ^ 62) :
    BitVec.sshiftRight (BitVec.ofInt 64 s) 24 = BitVec.ofInt 64 (s / 2 ^ 24) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, bv_ofInt_toInt_of_abs_lt (by omega)]
  have hq_abs : |s / 2 ^ 24| < 2 ^ 63 := by
    have ⟨h1, h2⟩ := abs_lt.mp hs
    rw [abs_lt]; constructor <;> omega
  rw [bv_ofInt_toInt_of_abs_lt hq_abs]
  rw [Int.shiftRight_eq_div_pow]
  rfl

lemma blt_ofInt_true {a b : Int} (ha : |a| < 2 ^ 63) (hb : |b| < 2 ^ 63) (hlt : a < b) :
    BitVec.slt (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = true := by
  rw [BitVec.slt_eq_decide, bv_ofInt_toInt_of_abs_lt ha, bv_ofInt_toInt_of_abs_lt hb, decide_eq_true_eq]
  exact hlt

lemma blt_ofInt_false {a b : Int} (ha : |a| < 2 ^ 63) (hb : |b| < 2 ^ 63) (hge : b ≤ a) :
    BitVec.slt (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = false := by
  rw [BitVec.slt_eq_decide, bv_ofInt_toInt_of_abs_lt ha, bv_ofInt_toInt_of_abs_lt hb, decide_eq_false_iff_not]
  omega

lemma bge_ofInt_true {a b : Int} (ha : |a| < 2 ^ 63) (hb : |b| < 2 ^ 63) (hge : b ≤ a) :
    (!BitVec.slt (BitVec.ofInt 64 a) (BitVec.ofInt 64 b)) = true := by
  rw [blt_ofInt_false ha hb hge]; rfl

lemma bge_ofInt_false {a b : Int} (ha : |a| < 2 ^ 63) (hb : |b| < 2 ^ 63) (hlt : a < b) :
    (!BitVec.slt (BitVec.ofInt 64 a) (BitVec.ofInt 64 b)) = false := by
  rw [blt_ofInt_true ha hb hlt]; rfl

lemma bv_ofInt_ne_zero {a : Int} (ha : |a| < 2 ^ 63) (hne : a ≠ 0) :
    BitVec.ofInt 64 a ≠ (0#64 : Word) := by
  intro h
  have := congrArg BitVec.toInt h
  rw [bv_ofInt_toInt_of_abs_lt ha] at this
  exact hne this

lemma bv_shl5_small {n : Nat} (hn : n < 2 ^ 30) :
    BitVec.ofNat 64 n <<< (5 : Nat) = BitVec.ofNat 64 (32 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

lemma bv_sub_one_nat {n : Nat} (hn1 : 1 ≤ n) (hn : n < 2 ^ 30) :
    BitVec.ofNat 64 n + signExtend12 (-1 : BitVec 12) = BitVec.ofNat 64 (n - 1) := by
  have hm1 : signExtend12 (-1 : BitVec 12) = BitVec.ofInt 64 (-1) := by decide
  rw [hm1, ← bv_ofInt_ofNat, bv_ofInt_add, ← bv_ofInt_ofNat]
  congr 1; omega

lemma bv_ofInt_add_one (a : Int) :
    BitVec.ofInt 64 a + signExtend12 (1 : BitVec 12) = BitVec.ofInt 64 (a + 1) := by
  have h1 : signExtend12 (1 : BitVec 12) = BitVec.ofInt 64 1 := by decide
  rw [h1, bv_ofInt_add]

lemma readBigS_lowWord_of_s64 {s : State} {base : Nat} {v : Int}
    (hread : readBigS s base = v) :
    s.getMem (BitVec.ofNat 64 base) = BitVec.ofInt 64 v := by
  rw [← hread]
  exact slotLimb_zero_eq_ofInt s base

/-! ## 2. Exact SVP Scratchpad Address Helpers -/

def xAddr (sb j : Nat) : Nat := sb + 8 * j
def candAddr (sb r : Nat) : Nat := sb + 64 + 8 * r
def radAddr (sb j : Nat) : Nat := sb + 128 + 8 * j
def frameAddr (sb lvl off : Nat) : Nat := sb + 192 + 32 * lvl + off
def topSaveAddr (sb off : Nat) : Nat := sb + 448 + off
/-- `muHat[i, j]` (`0 ≤ j < i < 8`) is stored in-place in limb 0 of lower-triangular `M[i, j]`. -/
def muHatAddr (sb i j : Nat) : Nat := mSlot sb i j

/-- Memory predicate: `muHat[i, j]` is stored at `muHatAddr sb i j` for all processed `(i, j)`. -/
def HoldsMuHatUpTo (s : State) (sb k : Nat) (muHat : Nat → Nat → Int) (iLim jLim : Nat) : Prop :=
  ∀ i j : Nat, j < i → i < k → (i < iLim ∨ (i = iLim ∧ j < jLim)) →
    s.getMem (BitVec.ofNat 64 (muHatAddr sb i j)) = BitVec.ofInt 64 (muHat i j)

def HoldsMuHat (s : State) (sb k : Nat) (muHat : Nat → Nat → Int) : Prop :=
  ∀ i j : Nat, j < i → i < k →
    s.getMem (BitVec.ofNat 64 (muHatAddr sb i j)) = BitVec.ofInt 64 (muHat i j)

/-- Remaining unprocessed Bareiss entries in `M` (all diagonals + off-diagonals `≥ (iLim, jLim)`). -/
def HoldsBareissFrom (s : State) (sb : Nat) {k : Nat} (B : Basis k) (iLim jLim : Nat) : Prop :=
  ∀ r c : Fin k, c.val ≤ r.val →
    (c.val = r.val ∨ iLim < r.val ∨ (r.val = iLim ∧ jLim ≤ c.val)) →
    readBigS s (mSlot sb r.val c.val) = bareissFinal B r c

lemma muHat_in_scratch {i j : Nat} (hi : i < 8) (hj : j < i) :
    504 + 72 * triIdx i j + 8 ≤ SCRATCH_BYTES ∧ (504 + 72 * triIdx i j) % 8 = 0 := by
  have htri := Bareiss.triIdx_lt_36 hi hj.le
  unfold SCRATCH_BYTES; omega

/-! ## 3. Phase 1 Verification (`PC 593..631`) -/

private lemma mu_sh_step {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {s : State} {sh : Nat} (hsh : sh < 24)
    {val : Int} (hval : readBigS s (tSlot regions.scratch.1 0) = val)
    (hfit : Fits9 (2 * val))
    (hpc : s.pc = pcAddr 606)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 sh) :
    ∃ t : State,
      RunsLe regions s t 132 ∧
      t.pc = pcAddr 606 ∧
      RegsEqOutside (ClobLeaf ++ [.x1, .x22]) s t ∧
      MemEqOutside (tSlot regions.scratch.1 0) (tSlot regions.scratch.1 0 + 72) s t ∧
      readBigS t (tSlot regions.scratch.1 0) = 2 * val ∧
      t.getReg .x22 = BitVec.ofNat 64 (sh + 1) := by
  have hsb := env.scratch_end_lt
  have h0 := step_ADDI (regions := regions) (s := s) (by decide) hpc decode_606
  set s1 := (s.setReg .x5 (s.getReg .x0 + signExtend12 24)).setPC (pcAddr 607)
  have h1 := step_BGE_notTaken (regions := regions) (s := s1) (by decide) rfl decode_607
    (by
      have hx22 : s1.getReg .x22 = BitVec.ofNat 64 sh := by
        simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6]
      have hx5 : s1.getReg .x5 = BitVec.ofNat 64 24 := by
        simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
      rw [hx22, hx5]; exact bge_lt_false (by omega) (by decide) hsh)
  set s2 := s1.setPC (pcAddr 608)
  have h2 := step_ADDI (regions := regions) (s := s2) (by decide) rfl decode_608
  set s3 := (s2.setReg .x10 (s2.getReg .x8 + signExtend12 0)).setPC (pcAddr 609)
  have h3 := step_ADDI (regions := regions) (s := s3) (by decide) rfl decode_609
  set s4 := (s3.setReg .x11 (s3.getReg .x10 + signExtend12 0)).setPC (pcAddr 610)
  have h4 := step_ADDI (regions := regions) (s := s4) (by decide) rfl decode_610
  set s5 := (s4.setReg .x12 (s4.getReg .x10 + signExtend12 0)).setPC (pcAddr 611)
  have h5 := step_JAL (regions := regions) (s := s5) (target := PC_bi_add) (by decide) (by decide) rfl decode_611 (by decide)
  set s6 := (s5.setReg .x1 (pcAddr 612)).setPC (pcAddr PC_bi_add)
  have hs3_x10 : s3.getReg .x10 = BitVec.ofNat 64 (tSlot regions.scratch.1 0) := by
    simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs0]
    unfold tSlot; exact addr_add_zero _ (by unfold SCRATCH_BYTES at hsb; omega)
  have ht0_a0 : s6.getReg .x10 = BitVec.ofNat 64 (tSlot regions.scratch.1 0) := by
    simp only [s6, s5, s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs3_x10]
  have ht0_a1 : s6.getReg .x11 = BitVec.ofNat 64 (tSlot regions.scratch.1 0) := by
    simp only [s6, s5, s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs3_x10]
    exact addr_add_zero _ (by unfold tSlot SCRATCH_BYTES at *; omega)
  have ht0_a2 : s6.getReg .x12 = BitVec.ofNat 64 (tSlot regions.scratch.1 0) := by
    simp only [s6, s5, s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs3_x10]
    exact addr_add_zero _ (by unfold tSlot SCRATCH_BYTES at *; omega)
  obtain ⟨s7, hadd, hpc7, hreg7, hmem7, hu7⟩ :=
    bi_add_spec env (s := s6) (valid_tSlot env (idx := 0) (by decide)) (valid_tSlot env (idx := 0) (by decide))
      (valid_tSlot env (idx := 0) (by decide)) (Or.inl rfl) (Or.inl rfl) (retIdx := 612) (by decide)
      rfl (by simp only [s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]) ht0_a0 ht0_a1 ht0_a2
  have hread7 : readBigS s7 (tSlot regions.scratch.1 0) = 2 * val := by
    have h6_s : readBigS s6 (tSlot regions.scratch.1 0) = val := hval
    have hfit' : Fits9 (readBigS s6 (tSlot regions.scratch.1 0) + readBigS s6 (tSlot regions.scratch.1 0)) := by
      rw [h6_s]; simpa [two_mul] using hfit
    rw [bi_add_signed hu7 hfit', h6_s]; ring
  have h7 := step_ADDI (regions := regions) (s := s7) (by decide) hpc7 decode_612
  set s8 := (s7.setReg .x22 (s7.getReg .x22 + signExtend12 1)).setPC (pcAddr 613)
  have h8 := step_JAL (regions := regions) (s := s8) (target := 606) (by decide) (by decide) rfl decode_613 (by decide)
  set t := (s8.setReg .x0 (pcAddr 614)).setPC (pcAddr 606)
  have ht_eq : t = s8.setPC (pcAddr 606) := rfl
  refine ⟨t, ((((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans hadd).trans h7).trans h8).weaken (by decide),
    rfl, ?_, hmem7, hread7, ?_⟩
  · intro reg hreg
    have hclob : reg ∉ ClobLeaf := fun h => hreg (List.mem_append_left _ h)
    have h1' : reg ≠ .x1 := fun h => hreg (by subst h; simp)
    have hx22 : reg ≠ .x22 := fun h => hreg (by subst h; simp)
    have h5' : reg ≠ .x5 := fun h => hclob (by subst h; decide)
    have h10' : reg ≠ .x10 := fun h => hclob (by subst h; decide)
    have h11' : reg ≠ .x11 := fun h => hclob (by subst h; decide)
    have h12' : reg ≠ .x12 := fun h => hclob (by subst h; decide)
    simp only [ht_eq, getReg_setPC, s8, getReg_setReg_ne _ _ hx22]
    rw [hreg7 reg hclob]
    simp only [s6, s5, s4, s3, s2, s1, getReg_setPC,
      getReg_setReg_ne _ _ h1', getReg_setReg_ne _ _ h12', getReg_setReg_ne _ _ h11',
      getReg_setReg_ne _ _ h10', getReg_setReg_ne _ _ h5']
  · have hx22_7 : s7.getReg .x22 = BitVec.ofNat 64 sh := by
      rw [hreg7 .x22 (by decide)]
      simp only [s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6]
    simp only [ht_eq, getReg_setPC, s8, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx22_7]
    exact bv_add_one (by omega)

private lemma mu_sh_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions) :
    ∀ (rem : Nat), rem ≤ 24 → ∀ (s : State) (val : Int),
      readBigS s (tSlot regions.scratch.1 0) = val →
      Fits9 (2 ^ rem * val) →
      s.pc = pcAddr 606 →
      s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 →
      s.getReg .x22 = BitVec.ofNat 64 (24 - rem) →
      ∃ t : State,
        RunsLe regions s t (132 * rem + 2) ∧
        t.pc = pcAddr 614 ∧
        RegsEqOutside (ClobLeaf ++ [.x1, .x22]) s t ∧
        MemEqOutside (tSlot regions.scratch.1 0) (tSlot regions.scratch.1 0 + 72) s t ∧
        readBigS t (tSlot regions.scratch.1 0) = 2 ^ rem * val := by
  intro rem
  induction rem with
  | zero =>
    intro _ s val hval _ hpc _ hs6
    have h0 := step_ADDI (regions := regions) (s := s) (by decide) hpc decode_606
    set s1 := (s.setReg .x5 (s.getReg .x0 + signExtend12 24)).setPC (pcAddr 607)
    have h1 := step_BGE_taken (regions := regions) (s := s1) (target := 614) (by decide) (by decide) rfl decode_607 (by decide)
      (by
        have hx22 : s1.getReg .x22 = BitVec.ofNat 64 24 := by
          simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6]
        have hx5 : s1.getReg .x5 = BitVec.ofNat 64 24 := by
          simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
        rw [hx22, hx5]; exact bge_ge_true (by decide) (by decide) le_rfl)
    refine ⟨s1.setPC (pcAddr 614), (h0.trans h1).weaken (by omega), rfl, ?_, fun _ _ => rfl, ?_⟩
    · intro reg hreg
      have h5' : reg ≠ .x5 := fun h => hreg (by subst h; decide)
      simp only [getReg_setPC, s1, getReg_setReg_ne _ _ h5']
    · have hmem_eq : readBigS (s1.setPC (pcAddr 614)) (tSlot regions.scratch.1 0) =
          readBigS s (tSlot regions.scratch.1 0) :=
        readBigS_eq_of_limbs fun _ _ => by simp only [s1, slotLimb, getMem_setPC, getMem_setReg]
      rw [hmem_eq, hval, pow_zero, one_mul]
  | succ rem' ih =>
    intro hrem s val hval hfit hpc hs0 hs6
    have hfit2 : Fits9 (2 * val) := by
      have hpow : (2 : Int) ^ (rem' + 1) * val = (2 : Int) ^ rem' * (2 * val) := by rw [pow_succ]; ring
      have hpos : (1 : Int) ≤ (2 : Int) ^ rem' := one_le_pow₀ (by norm_num)
      have h1 : -(2 : Int) ^ 575 ≤ (2 : Int) ^ rem' * (2 * val) := by rw [← hpow]; exact hfit.1
      have h2 : (2 : Int) ^ rem' * (2 * val) < (2 : Int) ^ 575 := by rw [← hpow]; exact hfit.2
      constructor
      · by_cases hnn : 0 ≤ 2 * val
        · exact le_trans (neg_nonpos.mpr (by positivity)) hnn
        · push Not at hnn
          have : (2 : Int) ^ rem' * (2 * val) ≤ 1 * (2 * val) := mul_le_mul_of_nonpos_right hpos hnn.le
          rw [one_mul] at this; exact le_trans h1 this
      · by_cases hnn : 0 ≤ 2 * val
        · have : 1 * (2 * val) ≤ (2 : Int) ^ rem' * (2 * val) := mul_le_mul_of_nonneg_right hpos hnn
          rw [one_mul] at this; exact lt_of_le_of_lt this h2
        · push Not at hnn; exact lt_trans hnn (by positivity)
    obtain ⟨s1, hstep, hpc1, hreg1, hmem1, hval1, hs6_1⟩ :=
      mu_sh_step env (sh := 24 - (rem' + 1)) (by omega) hval hfit2 hpc hs0 hs6
    have hfit_rest : Fits9 (2 ^ rem' * (2 * val)) := by
      have heq : (2 : Int) ^ rem' * (2 * val) = 2 ^ (rem' + 1) * val := by rw [pow_succ]; ring
      rwa [heq]
    have hs6_1' : s1.getReg .x22 = BitVec.ofNat 64 (24 - rem') := by
      rw [hs6_1]; exact congrArg (BitVec.ofNat 64) (by omega)
    obtain ⟨t, hrest, hpc_t, hreg_t, hmem_t, hval_t⟩ :=
      ih (by omega) s1 (2 * val) hval1 hfit_rest hpc1
        (by rw [hreg1 .x8 (by decide), hs0]) hs6_1'
    refine ⟨t, (hstep.trans hrest).weaken (by omega), hpc_t, hreg1.trans hreg_t, hmem1.trans hmem_t, ?_⟩
    rw [hval_t, pow_succ]; ring

/-- For a `(5, 6)`-LLL-reduced basis with `normSq (gs B l) < 2^39`,
    `0 < gramDet B (j+1) < 2^313` (`2 * den < 2^(64*5)`) and `2 * |num| + den < 2^338 < 2^(64*6)`,
    so `bi_round_div` runs with `(al := 6, bl := 5)` and all values fit cleanly in `Fits9`! -/
private lemma bareiss_muHat_fits {k : Nat} (hk8 : k ≤ 8) {B : Basis k} (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    (hred : IsLLLReduced B 5 6) {i j : Fin k} (hji : j.val < i.val) :
    let num := (2 : Int) ^ 24 * bareissFinal B i j
    let den := gramDet B (j.val + 1)
    0 < den ∧
    2 * den < (2 : Int) ^ (64 * 5) ∧
    2 * |num| + den < (2 : Int) ^ (64 * 6) ∧
    Fits9 num ∧
    Fits9 (2 * den) ∧
    Fits9 (2 * |num| + den) ∧
    Fits9 (-num) ∧
    |roundDiv num den| ≤ 2 ^ 23 ∧
    |(roundDiv num den : ℝ) - (2 : ℝ) ^ 24 * mu B i j| ≤ 1 / 2 := by
  intro num den
  have hden_pos : 0 < den := gramDet_pos B hdet (by omega)
  have hden_le : (den : ℝ) ≤ (2 : ℝ) ^ 312 := by
    have hprod := gramDet_eq_prod_gs B hdet (j.val + 1) (by omega)
    have h1 : (den : ℝ) ≤ ((2 : ℝ) ^ 39) ^ (j.val + 1) := by
      rw [hprod]
      have hprod_le : ∀ (m : Nat) (hm : m ≤ k),
          ∏ t : Fin m, normSq (gs B ⟨t.val, lt_of_lt_of_le t.isLt hm⟩) ≤ ((2 : ℝ) ^ 39) ^ m := by
        intro m; induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm; rw [Fin.prod_univ_castSucc, pow_succ]
          exact mul_le_mul (ih (by omega)) (hgs _).le (gs_normSq_pos B hdet _).le (by positivity)
      exact hprod_le (j.val + 1) (by omega)
    have hpow : ((2 : ℝ) ^ 39) ^ (j.val + 1) ≤ (2 : ℝ) ^ 312 := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact le_trans h1 hpow
  have hden_Z : den < (2 : Int) ^ 313 := by
    have hR : (den : ℝ) ≤ (((2 : Int) ^ 312 : Int) : ℝ) := by rw [Int.cast_pow, Int.cast_two]; exact hden_le
    exact lt_of_le_of_lt (Int.cast_le.mp hR) (pow_lt_pow_right₀ (by decide) (by decide))
  have hsr : 2 * |bareissFinal B i j| ≤ den := hred.1 i j hji
  have hnum_abs : |num| ≤ (2 : Int) ^ 23 * den := by
    dsimp only [num]; rw [abs_mul, abs_of_nonneg (by decide : (0 : Int) ≤ 2 ^ 24)]
    have h24 : (2 : Int) ^ 24 = 2 ^ 23 * 2 := by decide
    rw [h24, mul_assoc]; exact mul_le_mul_of_nonneg_left hsr (by positivity)
  have hnum_lt : |num| < (2 : Int) ^ 336 := by
    calc |num| ≤ (2 : Int) ^ 23 * den := hnum_abs
      _ < (2 : Int) ^ 23 * (2 : Int) ^ 313 := mul_lt_mul_of_pos_left hden_Z (by positivity)
      _ = (2 : Int) ^ 336 := by rw [← pow_add]
  have h2d_lt : 2 * den < (2 : Int) ^ (64 * 5) := by
    calc 2 * den < 2 * (2 : Int) ^ 313 := by omega
      _ = (2 : Int) ^ 314 := by rw [← pow_succ']
      _ < (2 : Int) ^ (64 * 5) := pow_lt_pow_right₀ (by decide) (by decide)
  have hcomb_lt : 2 * |num| + den < (2 : Int) ^ (64 * 6) := by
    have h313_337 : (2 : Int) ^ 313 < (2 : Int) ^ 337 := pow_lt_pow_right₀ (by decide) (by decide)
    calc 2 * |num| + den < 2 * (2 : Int) ^ 336 + (2 : Int) ^ 313 := by omega
      _ = (2 : Int) ^ 337 + (2 : Int) ^ 313 := by rw [← pow_succ']
      _ < (2 : Int) ^ 337 + (2 : Int) ^ 337 := add_lt_add_left h313_337 _
      _ = (2 : Int) ^ 338 := by rw [← two_mul, ← pow_succ']
      _ < (2 : Int) ^ (64 * 6) := pow_lt_pow_right₀ (by decide) (by decide)
  have hfit_num : Fits9 num := fits9_of_abs_lt_pow (e := 336) (by decide) hnum_lt
  have hfit_2d : Fits9 (2 * den) := fits9_of_abs_lt_pow (e := 320) (by decide) (by rw [abs_of_pos (by omega)]; exact h2d_lt)
  have hfit_comb : Fits9 (2 * |num| + den) :=
    fits9_of_abs_lt_pow (e := 384) (by decide) (by rw [abs_of_pos (by have := abs_nonneg num; omega)]; exact hcomb_lt)
  have hfit_neg : Fits9 (-num) := fits9_of_abs_lt_pow (e := 336) (by decide) (by rw [abs_neg]; exact hnum_lt)
  have hq_err : 2 * |num - roundDiv num den * den| ≤ den := (roundDiv_spec (a := num) hden_pos).1
  have hq_abs : |roundDiv num den| ≤ 2 ^ 23 := by
    have h1 := abs_le.mp (show |2 * (num - roundDiv num den * den)| ≤ den by
      rw [abs_mul, abs_of_pos (by decide : (0 : Int) < 2)]; exact hq_err)
    have h2 := abs_le.mp hnum_abs
    have hhi : roundDiv num den ≤ 2 ^ 23 := by
      by_contra hgt; push Not at hgt
      have hge : (2 ^ 23 + 1 : Int) ≤ roundDiv num den := by omega
      have hmul : (2 : Int) * ((2 ^ 23 + 1) * den) ≤ 2 * (roundDiv num den * den) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hge hden_pos.le) (by decide)
      omega
    have hlo : -(2 ^ 23) ≤ roundDiv num den := by
      by_contra hlt; push Not at hlt
      have hle : roundDiv num den ≤ -(2 ^ 23) - 1 := by omega
      have hmul : 2 * (roundDiv num den * den) ≤ (2 : Int) * ((-(2 ^ 23) - 1) * den) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle hden_pos.le) (by decide)
      omega
    exact abs_le.mpr ⟨hlo, hhi⟩
  have hq_real : |(roundDiv num den : ℝ) - (2 : ℝ) ^ 24 * mu B i j| ≤ 1 / 2 := by
    have hlam : (bareissFinal B i j : ℝ) = (den : ℝ) * mu B i j := by
      rw [bareissFinal_lower B hji.le, bareissInt_mu B hdet i j]
    have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_pos
    have hrat := roundDiv_real_abs_sub (a := num) hden_pos
    have hdiv_eq : (num : ℝ) / (den : ℝ) = (2 : ℝ) ^ 24 * mu B i j := by
      dsimp only [num]; push_cast; rw [hlam]; field_simp [hdenR.ne']; ring
    rw [hdiv_eq, abs_sub_comm] at hrat
    exact hrat
  exact ⟨hden_pos, h2d_lt, hcomb_lt, hfit_num, hfit_2d, hfit_comb, hfit_neg, hq_abs, hq_real⟩

/-- One `(i, j)` iteration of Phase 1 (`PC 598..628`, `≤ 70_000` cycles). -/
private lemma mu_j_step {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    (hred : IsLLLReduced B 5 6)
    {i j : Nat} (hji : j < i) (hik : i < k)
    {s : State}
    (hM_ij : readBigS s (mSlot regions.scratch.1 i j) = bareissFinal B ⟨i, hik⟩ ⟨j, by omega⟩)
    (hM_jj : readBigS s (mSlot regions.scratch.1 j j) = gramDet B (j + 1))
    (hpc : s.pc = pcAddr 598)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 i)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 j) :
    let q := roundDiv ((2 : Int) ^ 24 * bareissFinal B ⟨i, hik⟩ ⟨j, by omega⟩) (gramDet B (j + 1))
    ∃ t : State,
      RunsLe regions s t 70000 ∧
      t.pc = pcAddr 598 ∧
      RegsEqOutside (ClobSdiv ++ [.x4, .x21, .x22]) s t ∧
      (∀ a : Word, (a.toNat < regions.scratch.1 ∨
        (regions.scratch.1 + 504 ≤ a.toNat ∧ a ≠ BitVec.ofNat 64 (muHatAddr regions.scratch.1 i j))) →
        t.getMem a = s.getMem a) ∧
      t.getMem (BitVec.ofNat 64 (muHatAddr regions.scratch.1 i j)) = BitVec.ofInt 64 q ∧
      t.getReg .x21 = BitVec.ofNat 64 (j + 1) := by
  intro q
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hsb := env.scratch_end_lt
  obtain ⟨hden_pos, h2d_lt, hcomb_lt, hfit_num, hfit_2d, hfit_comb, hfit_neg, _, _⟩ :=
    bareiss_muHat_fits hk8 hdet hgs hred (i := ⟨i, hik⟩) (j := ⟨j, by omega⟩) hji
  -- PC 598..604: T0 := copy(M[i, j])
  have h0 := step_BGE_notTaken (regions := regions) (s := s) (by decide) hpc decode_598
    (by rw [hs5, hs4]; exact bge_lt_false (by omega) (by omega) hji)
  set s1 := s.setPC (pcAddr 599)
  have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_599
  set s2 := (s1.setReg .x10 (s1.getReg .x8 + signExtend12 0)).setPC (pcAddr 600)
  have hs2_s0 : s2.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 := by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs0]
  have hs2_s4 : s2.getReg .x20 = BitVec.ofNat 64 i := by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4]
  have hs2_s5 : s2.getReg .x21 = BitVec.ofNat 64 j := by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5]
  have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 (tSlot regions.scratch.1 0) := by
    simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs0]
    unfold tSlot; exact addr_add_zero _ (by unfold SCRATCH_BYTES at hsb; omega)
  obtain ⟨s3, hm_ij, hpc3, hreg3, hmem3, hs3_x11⟩ :=
    step_call_m_addr env (s := s2) (pc0 := 600) (i := i) (j := j) (by decide) (by omega) hji.le (by decide) (by decide)
      rfl decode_600 decode_601 decode_602 decode_603 (by decide) hs2_s0 hs2_s4 hs2_s5
  have h2 := step_JAL (regions := regions) (s := s3) (target := PC_bi_copy) (by decide) (by decide) hpc3 decode_604 (by decide)
  set s4 := (s3.setReg .x1 (pcAddr 605)).setPC (pcAddr PC_bi_copy)
  obtain ⟨s5, hcp, hpc5, hreg5, hmem5, _, hT0_5⟩ :=
    bi_copy_spec env (s := s4) (valid_tSlot env (idx := 0) (by decide))
      (valid_mSlot env (i := i) (j := j) (by omega) hji.le)
      (SlotAliasOrDisj.ofDisj (tSlot_disj_mSlot (by decide))) (retIdx := 605) (by decide) rfl
      (by simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg3 .x10 (by decide), hs2_x10])
      (by simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs3_x11])
  have hT0_5_val : readBigS s5 (tSlot regions.scratch.1 0) = bareissFinal B ⟨i, hik⟩ ⟨j, by omega⟩ := by
    rw [hT0_5, readBigS_eq_of_limbs fun _ _ => (show s4.getMem _ = s3.getMem _ from rfl).trans ((hmem3 _).trans (show s2.getMem _ = s.getMem _ from rfl)), hM_ij]
  have hs5_s0 : s5.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 := by
    rw [hreg5 .x8 (by decide)]; simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg3 .x8 (by decide), hs2_s0]
  have hs5_s4 : s5.getReg .x20 = BitVec.ofNat 64 i := by
    rw [hreg5 .x20 (by decide)]; simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg3 .x20 (by decide), hs2_s4]
  have hs5_s5 : s5.getReg .x21 = BitVec.ofNat 64 j := by
    rw [hreg5 .x21 (by decide)]; simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg3 .x21 (by decide), hs2_s5]
  -- PC 605..614: shift T0 left by 24
  have h3 := step_ADDI (regions := regions) (s := s5) (by decide) hpc5 decode_605
  set s6 := (s5.setReg .x22 (s5.getReg .x0 + signExtend12 0)).setPC (pcAddr 606)
  obtain ⟨s7, hsh_run, hpc7, hreg7, hmem7, hT0_7⟩ :=
    mu_sh_loop env 24 le_rfl s6 (bareissFinal B ⟨i, hik⟩ ⟨j, by omega⟩)
      ((readBigS_eq_of_limbs fun _ _ => rfl).trans hT0_5_val) hfit_num rfl
      (by simp only [s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5_s0])
      (by simp only [Nat.sub_self, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide)
  have hs7_s0 : s7.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 := by
    rw [hreg7 .x8 (by decide)]; simp only [s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5_s0]
  have hs7_s4 : s7.getReg .x20 = BitVec.ofNat 64 i := by
    rw [hreg7 .x20 (by decide)]; simp only [s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5_s4]
  have hs7_s5 : s7.getReg .x21 = BitVec.ofNat 64 j := by
    rw [hreg7 .x21 (by decide)]; simp only [s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5_s5]
  -- PC 614..620: T1 := bi_round_div(T0, M[j, j]) with al = 6, bl = 5
  have h4 := step_ADDI (regions := regions) (s := s7) (by decide) hpc7 decode_614
  set s8 := (s7.setReg .x10 (s7.getReg .x8 + signExtend12 72)).setPC (pcAddr 615)
  have h5 := step_ADDI (regions := regions) (s := s8) (by decide) rfl decode_615
  set s9 := (s8.setReg .x11 (s8.getReg .x8 + signExtend12 0)).setPC (pcAddr 616)
  have hs9_s0 : s9.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 := by simp only [s9, s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs7_s0]
  have hs9_s5 : s9.getReg .x21 = BitVec.ofNat 64 j := by simp only [s9, s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs7_s5]
  have hs9_x10 : s9.getReg .x10 = BitVec.ofNat 64 (tSlot regions.scratch.1 1) := by
    simp only [s9, s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs7_s0]
    unfold tSlot; exact addr_add_imm (base := regions.scratch.1) (off := 72) (by unfold SCRATCH_BYTES at hsb; omega) (by decide)
  have hs9_x11 : s9.getReg .x11 = BitVec.ofNat 64 (tSlot regions.scratch.1 0) := by
    simp only [s9, s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs7_s0]
    unfold tSlot; exact addr_add_zero _ (by unfold SCRATCH_BYTES at hsb; omega)
  obtain ⟨s10, hm_jj, hpc10, hreg10, hmem10, hs10_x12⟩ :=
    step_call_m_addr env (s := s9) (pc0 := 616) (i := j) (j := j) (by decide) (by omega) le_rfl (by decide) (by decide)
      rfl decode_616 decode_617 decode_618 decode_619 (by decide) hs9_s0 hs9_s5 hs9_s5
  have h6 := step_JAL (regions := regions) (s := s10) (target := PC_bi_round_div) (by decide) (by decide) hpc10 decode_620 (by decide)
  set s11 := (s10.setReg .x4 (pcAddr 621)).setPC (pcAddr PC_bi_round_div)
  have hmem_s_7 : MemEqOutside regions.scratch.1 (regions.scratch.1 + 72) s s7 := by
    intro a ha
    rw [hmem7 a (by unfold tSlot; omega), show s6.getMem a = s5.getMem a from rfl,
        hmem5 a (by unfold tSlot; omega), show s4.getMem a = s3.getMem a from rfl, hmem3 a]; rfl
  have hMjj_11 : readBigS s11 (mSlot regions.scratch.1 j j) = gramDet B (j + 1) := by
    have htri := Bareiss.triIdx_lt_36 (show j < 8 by omega) le_rfl
    have h11_7 : readBigS s11 (mSlot regions.scratch.1 j j) = readBigS s7 (mSlot regions.scratch.1 j j) :=
      readBigS_eq_of_limbs fun _ _ => (show s11.getMem _ = s10.getMem _ from rfl).trans (hmem10 _)
    rw [h11_7, readBigS_frame (by rw [mSlot_eq]; unfold SCRATCH_BYTES at hsb; omega)
      (Or.inr (by rw [mSlot_eq]; omega)) hmem_s_7, hM_jj]
  have hT0_11 : readBigS s11 (tSlot regions.scratch.1 0) = (2 : Int) ^ 24 * bareissFinal B ⟨i, hik⟩ ⟨j, by omega⟩ :=
    (readBigS_eq_of_limbs fun _ _ => (show s11.getMem _ = s10.getMem _ from rfl).trans (hmem10 _)).trans hT0_7
  obtain ⟨s12, hrdiv, hpc12, hreg12, hmem12, hT1_12⟩ :=
    bi_round_div_spec env (s := s11) (al := 6) (bl := 5)
      (valid_tSlot env (idx := 1) (by decide)) (valid_tSlot env (idx := 0) (by decide))
      (valid_mSlot env (i := j) (j := j) (by omega) le_rfl)
      (tSlot_disj_tSlot (by decide)) (tSlot_disj_mSlot (by decide))
      (tSlot_disj_tSlot (i1 := 1) (i2 := 2) (by decide))
      (tSlot_disj_tSlot (i1 := 1) (i2 := 3) (by decide))
      (tSlot_disj_tSlot (i1 := 1) (i2 := 5) (by decide))
      (tSlot_disj_tSlot (i1 := 0) (i2 := 2) (by decide))
      (tSlot_disj_tSlot (i1 := 0) (i2 := 3) (by decide))
      (tSlot_disj_tSlot (i1 := 0) (i2 := 5) (by decide))
      (tSlot_disj_mSlot (idx := 2) (by decide)).symm
      (tSlot_disj_mSlot (idx := 3) (by decide)).symm
      (tSlot_disj_mSlot (idx := 5) (by decide)).symm
      (by decide) (by decide) (by decide) (by decide) (retIdx := 621) (by decide)
      (by rw [hMjj_11]; exact hden_pos)
      (by rw [hMjj_11]; exact h2d_lt)
      (by rw [hMjj_11]; exact hfit_2d)
      (by rw [hT0_11, hMjj_11]; exact hcomb_lt)
      (by rw [hT0_11, hMjj_11]; exact hfit_comb)
      (by rw [hT0_11]; exact hfit_neg)
      rfl
      (by simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg10 .x8 (by decide), hs9_s0])
      (by simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg10 .x10 (by decide), hs9_x10])
      (by simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg10 .x11 (by decide), hs9_x11])
      (by simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs10_x12])
  rw [hT0_11, hMjj_11] at hT1_12
  -- PC 621..628: load T1[0], compute mSlot(i, j), store in-place, j += 1, jump 598
  have hs12_s0 : s12.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 := by
    rw [hreg12 .x8 (by decide)]; simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg10 .x8 (by decide), hs9_s0]
  have hs12_s4 : s12.getReg .x20 = BitVec.ofNat 64 i := by
    rw [hreg12 .x20 (by decide)]; simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg10 .x20 (by decide)]; simp only [s9, s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs7_s4]
  have hs12_s5 : s12.getReg .x21 = BitVec.ofNat 64 j := by
    rw [hreg12 .x21 (by decide)]; simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg10 .x21 (by decide), hs9_s5]
  have haccT1 := env.scratch_access (off := 72) (by unfold SCRATCH_BYTES; omega) (by decide) false
  have haddrT1 : s12.getReg .x8 + signExtend12 72 = BitVec.ofNat 64 (tSlot regions.scratch.1 1) := by
    rw [hs12_s0]; unfold tSlot; exact addr_add_imm (off := 72) (by unfold SCRATCH_BYTES at hsb; omega) (by decide)
  have h7 := step_LD (regions := regions) (s := s12) (by decide) hpc12 decode_621
    (by rw [haddrT1]; unfold tSlot; exact haccT1.2.1)
    (by rw [haddrT1]; unfold tSlot; exact haccT1.2.2.1)
    (by rw [haddrT1]; unfold tSlot; exact haccT1.2.2.2)
  set s13 := (s12.setReg .x11 (s12.getMem (s12.getReg .x8 + signExtend12 72))).setPC (pcAddr 622)
  obtain ⟨s14, hm_dst, hpc14, hreg14, hmem14, hs14_x10⟩ :=
    step_call_m_addr env (s := s13) (pc0 := 622) (i := i) (j := j) (by decide) (by omega) hji.le (by decide) (by decide)
      rfl decode_622 decode_623 decode_624 decode_625 (by decide)
      (by simp only [s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs12_s0])
      (by simp only [s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs12_s4])
      (by simp only [s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs12_s5])
  have hmu_acc := env.scratch_access (off := 504 + 72 * triIdx i j)
    (muHat_in_scratch (by omega) hji).1 (muHat_in_scratch (by omega) hji).2 true
  have hmu_eq : muHatAddr regions.scratch.1 i j = regions.scratch.1 + (504 + 72 * triIdx i j) := by
    unfold muHatAddr; rw [mSlot_eq]; omega
  have haddrMu : s14.getReg .x10 + signExtend12 0 = BitVec.ofNat 64 (muHatAddr regions.scratch.1 i j) := by
    rw [hs14_x10]; unfold muHatAddr; rw [mSlot_eq]
    have htri := Bareiss.triIdx_lt_36 (show i < 8 by omega) hji.le
    exact addr_add_zero _ (by unfold SCRATCH_BYTES at hsb; omega)
  have h8 := step_SD (regions := regions) (s := s14) (by decide) hpc14 decode_626
    (by rw [haddrMu, hmu_eq]; exact hmu_acc.2.1)
    (by rw [haddrMu, hmu_eq]; exact hmu_acc.2.2.1)
    (by rw [haddrMu, hmu_eq]; exact hmu_acc.2.2.2)
  set s15 := (s14.setMem (s14.getReg .x10 + signExtend12 0) (s14.getReg .x11)).setPC (pcAddr 627)
  have h9 := step_ADDI (regions := regions) (s := s15) (by decide) rfl decode_627
  set s16 := (s15.setReg .x21 (s15.getReg .x21 + signExtend12 1)).setPC (pcAddr 628)
  have h10 := step_JAL (regions := regions) (s := s16) (target := 598) (by decide) (by decide) rfl decode_628 (by decide)
  set t := (s16.setReg .x0 (pcAddr 629)).setPC (pcAddr 598)
  have ht_eq : t = s16.setPC (pcAddr 598) := rfl
  have hruns := (((((((((((((h0.trans h1).trans hm_ij).trans h2).trans hcp).trans h3).trans hsh_run).trans
    h4).trans h5).trans hm_jj).trans h6).trans hrdiv).trans h7).trans hm_dst).trans h8 |>.trans h9 |>.trans h10
  refine ⟨t, hruns.weaken (by decide), rfl, ?_, ?_, ?_, ?_⟩
  · intro reg hreg
    have hdiv : reg ∉ ClobSdiv := fun h => hreg (List.mem_append_left _ h)
    have h4' : reg ≠ .x4 := fun h => hreg (by subst h; simp)
    have hx21 : reg ≠ .x21 := fun h => hreg (by subst h; simp)
    have hx22 : reg ≠ .x22 := fun h => hreg (by subst h; simp)
    have hleaf : reg ∉ ClobLeaf := fun h => hdiv (by revert h; cases reg <;> decide)
    have h1' : reg ≠ .x1 := fun h => hdiv (by subst h; decide)
    have h5' : reg ≠ .x5 := fun h => hdiv (by subst h; decide)
    have h6' : reg ≠ .x6 := fun h => hdiv (by subst h; decide)
    have h7' : reg ≠ .x7 := fun h => hdiv (by subst h; decide)
    have h10' : reg ≠ .x10 := fun h => hdiv (by subst h; decide)
    have h11' : reg ≠ .x11 := fun h => hdiv (by subst h; decide)
    have h12' : reg ≠ .x12 := fun h => hdiv (by subst h; decide)
    have h28' : reg ≠ .x28 := fun h => hdiv (by subst h; decide)
    have hr7_eq : s7.getReg reg = s.getReg reg := by
      rw [hreg7 reg (by simp [hleaf, h1', hx22])]
      simp only [s6, getReg_setPC, getReg_setReg_ne _ _ hx22]
      rw [hreg5 reg hleaf]
      simp only [s4, getReg_setPC, getReg_setReg_ne _ _ h1']
      rw [hreg3 reg (by simp [h5', h6', h7', h28', h11'])]
      simp only [s2, s1, getReg_setPC, getReg_setReg_ne _ _ h10']
    simp only [ht_eq, getReg_setPC, s16, s15, getReg_setMem, getReg_setReg_ne _ _ hx21]
    rw [hreg14 reg (by simp [h5', h6', h7', h28', h10'])]
    simp only [s13, getReg_setPC, getReg_setReg_ne _ _ h11']
    rw [hreg12 reg hdiv]
    simp only [s11, getReg_setPC, getReg_setReg_ne _ _ h4']
    rw [hreg10 reg (by simp [h5', h6', h7', h28', h12'])]
    simp only [s9, s8, getReg_setPC, getReg_setReg_ne _ _ h11', getReg_setReg_ne _ _ h10', hr7_eq]
  · intro a ha
    have h14_eq : s14.getMem a = s.getMem a := by
      rw [hmem14 a, show s13.getMem a = s12.getMem a from rfl]
      have h12_11 : s12.getMem a = s11.getMem a := by
        apply hmem12 a; intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl <;> (try unfold tSlot) <;> rcases ha with hlt | ⟨hge, _⟩ <;> omega
      rw [h12_11, show s11.getMem a = s10.getMem a from rfl, hmem10 a,
          show s9.getMem a = s7.getMem a from rfl]
      exact hmem_s_7 a (by rcases ha with hlt | ⟨hge, _⟩ <;> omega)
    rw [ht_eq, getMem_setPC]; simp only [s16, s15, getMem_setPC, getMem_setReg]; rw [haddrMu]
    rcases ha with hlt | ⟨_, hne⟩
    · have hne' : a ≠ BitVec.ofNat 64 (muHatAddr regions.scratch.1 i j) := by
        intro heq; rw [heq, hmu_eq, hmu_acc.1] at hlt; omega
      rw [getMem_setMem_ne _ _ hne']; exact h14_eq
    · rw [getMem_setMem_ne _ _ hne]; exact h14_eq
  · rw [ht_eq, getMem_setPC]; simp only [s16, s15, getMem_setPC, getMem_setReg]
    rw [haddrMu, getMem_setMem_self, hreg14 .x11 (by decide)]
    simp only [s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, haddrT1]
    exact readBigS_lowWord_of_s64 hT1_12
  · simp only [ht_eq, getReg_setPC, s16, s15, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    rw [hreg14 .x21 (by decide)]; simp only [s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs12_s5]
    exact bv_add_one (by omega)

/-- Exact fixed-point rounding function `muHatOf B i j`. -/
def muHatOf {k : Nat} (B : Basis k) (i j : Nat) : Int :=
  if h : j < i ∧ i < k then
    roundDiv ((2 : Int) ^ 24 * bareissFinal B ⟨i, h.2⟩ ⟨j, by omega⟩) (gramDet B (j + 1))
  else 0

private lemma mu_j_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    (hred : IsLLLReduced B 5 6)
    {i : Nat} (hik : i < k) :
    ∀ (rem : Nat), rem ≤ i → ∀ (s : State),
      HoldsBareissFrom s regions.scratch.1 B i (i - rem) →
      HoldsMuHatUpTo s regions.scratch.1 k (muHatOf B) i (i - rem) →
      s.pc = pcAddr 598 →
      s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 →
      s.getReg .x20 = BitVec.ofNat 64 i →
      s.getReg .x21 = BitVec.ofNat 64 (i - rem) →
      ∃ t : State,
        RunsLe regions s t (70000 * rem + 1) ∧
        t.pc = pcAddr 629 ∧
        RegsEqOutside (ClobSdiv ++ [.x4, .x21, .x22]) s t ∧
        (∀ a : Word, a.toNat < regions.scratch.1 → t.getMem a = s.getMem a) ∧
        HoldsBareissFrom t regions.scratch.1 B (i + 1) 0 ∧
        HoldsMuHatUpTo t regions.scratch.1 k (muHatOf B) i i := by
  intro rem
  induction rem with
  | zero =>
    intro _ s hM hmu hpc _ hs4 hs5
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have h0 := step_BGE_taken (regions := regions) (s := s) (target := 629) (by decide) (by decide) hpc decode_598 (by decide)
      (by rw [hs5, hs4]; simp only [Nat.sub_zero]; exact bge_ge_true (by omega) (by omega) le_rfl)
    refine ⟨s.setPC (pcAddr 629), h0.weaken (by omega), rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
    · intro r c hcr hcond
      exact hM r c hcr (by rcases hcond with h | h | ⟨h1, _⟩; exact Or.inl h; exact Or.inr (Or.inl (by omega)); exact Or.inr (Or.inl (by omega)))
    · intro i' j' hj'i' hi'k hcond; exact hmu i' j' hj'i' hi'k (by simpa [Nat.sub_zero] using hcond)
  | succ rem' ih =>
    intro hrem s hM hmu hpc hs0 hs4 hs5
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have hsb := env.scratch_end_lt
    set j := i - (rem' + 1)
    have hji : j < i := by omega
    have hM_ij := hM ⟨i, hik⟩ ⟨j, by omega⟩ hji.le (Or.inr (Or.inr ⟨rfl, le_rfl⟩))
    have hM_jj : readBigS s (mSlot regions.scratch.1 j j) = gramDet B (j + 1) := by
      have h1 := hM ⟨j, by omega⟩ ⟨j, by omega⟩ le_rfl (Or.inl rfl)
      rw [bareissFinal_diag B ⟨j, by omega⟩] at h1; exact h1
    obtain ⟨s1, hstep, hpc1, hreg1, hmem1, hval1, hs5_1⟩ :=
      mu_j_step env hdet hgs hred hji hik hM_ij hM_jj hpc hs0 hs4 hs5
    have hM1 : HoldsBareissFrom s1 regions.scratch.1 B i (i - rem') := by
      intro r c hcr hcond
      have hne_pair : r.val ≠ i ∨ c.val ≠ j := by
        rcases hcond with h | h | ⟨h1, h2⟩ <;> omega
      have htri_rc := Bareiss.triIdx_lt_36 (show r.val < 8 by omega) hcr
      have htri_ij := Bareiss.triIdx_lt_36 (show i < 8 by omega) hji.le
      have htri_ne := Bareiss.triIdx_ne (show r.val < 8 by omega) hcr (show i < 8 by omega) hji.le hne_pair
      have hpres : readBigS s1 (mSlot regions.scratch.1 r.val c.val) =
          readBigS s (mSlot regions.scratch.1 r.val c.val) := by
        apply readBigS_eq_of_limbs; intro idx hidx
        apply hmem1; right
        have hlt_l : mSlot regions.scratch.1 r.val c.val + 8 * idx < 2 ^ 64 := by
          rw [mSlot_eq]; unfold SCRATCH_BYTES at hsb; omega
        have hlt_mu : muHatAddr regions.scratch.1 i j < 2 ^ 64 := by
          unfold muHatAddr; rw [mSlot_eq]; unfold SCRATCH_BYTES at hsb; omega
        refine ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_l, mSlot_eq]; omega, ?_⟩
        apply word_ne_of_toNat_ne
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_l, Nat.mod_eq_of_lt hlt_mu,
            mSlot_eq, show muHatAddr regions.scratch.1 i j = regions.scratch.1 + 504 + 72 * triIdx i j from mSlot_eq _ _ _]
        omega
      rw [hpres]
      exact hM r c hcr (by rcases hcond with h | h | ⟨h1, h2⟩; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨h1, by omega⟩))
    have hmu1 : HoldsMuHatUpTo s1 regions.scratch.1 k (muHatOf B) i (i - rem') := by
      intro i' j' hj'i' hi'k hcond
      by_cases heq : i' = i ∧ j' = j
      · rcases heq with ⟨rfl, rfl⟩
        rw [hval1]; unfold muHatOf; rw [dif_pos ⟨hji, hik⟩]
      · have hne_pair : i' ≠ i ∨ j' ≠ j := by omega
        have htri1 := Bareiss.triIdx_lt_36 (show i' < 8 by omega) hj'i'.le
        have htri2 := Bareiss.triIdx_lt_36 (show i < 8 by omega) hji.le
        have htri_ne := Bareiss.triIdx_ne (show i' < 8 by omega) hj'i'.le (show i < 8 by omega) hji.le hne_pair
        have hlt1 : muHatAddr regions.scratch.1 i' j' < 2 ^ 64 := by
          unfold muHatAddr; rw [mSlot_eq]; unfold SCRATCH_BYTES at hsb; omega
        have hlt2 : muHatAddr regions.scratch.1 i j < 2 ^ 64 := by
          unfold muHatAddr; rw [mSlot_eq]; unfold SCRATCH_BYTES at hsb; omega
        rw [hmem1 _ (Or.inr ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1]; unfold muHatAddr; rw [mSlot_eq]; omega,
          by apply word_ne_of_toNat_ne
             rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
             unfold muHatAddr; rw [mSlot_eq, mSlot_eq]; omega⟩)]
        exact hmu i' j' hj'i' hi'k (by
          rcases hcond with hlt | ⟨rfl, hlt⟩
          · exact Or.inl hlt
          · exact Or.inr ⟨rfl, by have hne_j : j' ≠ j := fun hj => heq ⟨rfl, hj⟩; omega⟩)
    have hs5_1' : s1.getReg .x21 = BitVec.ofNat 64 (i - rem') := by
      rw [hs5_1]; exact congrArg (BitVec.ofNat 64) (by omega)
    obtain ⟨t, hrest, hpc_t, hreg_t, hmem_t, hMt, hmut⟩ :=
      ih (by omega) s1 hM1 hmu1 hpc1 (by rw [hreg1 .x8 (by decide), hs0])
        (by rw [hreg1 .x20 (by decide), hs4]) hs5_1'
    refine ⟨t, (hstep.trans hrest).weaken (by omega), hpc_t, hreg1.trans hreg_t, ?_, hMt, hmut⟩
    intro a ha; rw [hmem_t a ha, hmem1 a (Or.inl ha)]

private lemma mu_i_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    (hred : IsLLLReduced B 5 6) :
    ∀ (rem : Nat), rem < k → ∀ (s : State),
      HoldsBareissFrom s regions.scratch.1 B (k - rem) 0 →
      HoldsMuHatUpTo s regions.scratch.1 k (muHatOf B) (k - rem) 0 →
      s.pc = pcAddr 596 →
      s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x20 = BitVec.ofNat 64 (k - rem) →
      ∃ t : State,
        RunsLe regions s t (495000 * rem + 1) ∧
        t.pc = pcAddr 631 ∧
        RegsEqOutside (ClobSdiv ++ [.x4, .x20, .x21, .x22]) s t ∧
        (∀ a : Word, a.toNat < regions.scratch.1 → t.getMem a = s.getMem a) ∧
        HoldsMuHat t regions.scratch.1 k (muHatOf B) := by
  intro rem
  induction rem with
  | zero =>
    intro _ s _ hmu hpc _ hs1 hs4
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have h0 := step_BGE_taken (regions := regions) (s := s) (target := 631) (by decide) (by decide) hpc decode_596 (by decide)
      (by rw [hs4, hs1]; simp only [Nat.sub_zero]; exact bge_ge_true (by omega) (by omega) le_rfl)
    refine ⟨s.setPC (pcAddr 631), h0.weaken (by omega), rfl, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
    intro i j hji hik; exact hmu i j hji hik (Or.inl (by omega))
  | succ rem' ih =>
    intro hrem s hM hmu hpc hs0 hs1 hs4
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    set i := k - (rem' + 1)
    have hik : i < k := by omega
    have h0 := step_BGE_notTaken (regions := regions) (s := s) (by decide) hpc decode_596
      (by rw [hs4, hs1]; exact bge_lt_false (by omega) (by omega) hik)
    set s1 := s.setPC (pcAddr 597)
    have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_597
    set s2 := (s1.setReg .x21 (s1.getReg .x0 + signExtend12 0)).setPC (pcAddr 598)
    have hM2 : HoldsBareissFrom s2 regions.scratch.1 B i (i - i) := by
      intro r c hcr hcond; exact hM r c hcr (by simpa [Nat.sub_self] using hcond)
    have hmu2 : HoldsMuHatUpTo s2 regions.scratch.1 k (muHatOf B) i (i - i) := by
      intro i' j' hj'i' hi'k hcond; exact hmu i' j' hj'i' hi'k (by simpa [Nat.sub_self] using hcond)
    obtain ⟨s3, hjloop, hpc3, hreg3, hmem3, hM3, hmu3⟩ :=
      mu_j_loop env hdet hgs hred hik i le_rfl s2 hM2 hmu2 rfl
        (by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs0])
        (by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4])
        (by simp only [Nat.sub_self, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide)
    have h3 := step_ADDI (regions := regions) (s := s3) (by decide) hpc3 decode_629
    set s4 := (s3.setReg .x20 (s3.getReg .x20 + signExtend12 1)).setPC (pcAddr 630)
    have h4 := step_JAL (regions := regions) (s := s4) (target := 596) (by decide) (by decide) rfl decode_630 (by decide)
    set s5 := (s4.setReg .x0 (pcAddr 631)).setPC (pcAddr 596)
    have hs5_eq : s5 = s4.setPC (pcAddr 596) := rfl
    have hreg_step : RegsEqOutside (ClobSdiv ++ [.x4, .x20, .x21, .x22]) s s5 := by
      intro reg hreg
      have hx20 : reg ≠ .x20 := fun h => hreg (by subst h; simp)
      have hx21 : reg ≠ .x21 := fun h => hreg (by subst h; simp)
      have hsub : reg ∉ ClobSdiv ++ [.x4, .x21, .x22] := by
        intro h; apply hreg; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      simp only [hs5_eq, getReg_setPC, s4, getReg_setReg_ne _ _ hx20]
      rw [hreg3 reg hsub]
      simp only [s2, s1, getReg_setPC, getReg_setReg_ne _ _ hx21]
    have hs5_x20 : s5.getReg .x20 = BitVec.ofNat 64 (k - rem') := by
      have hs3_x20 : s3.getReg .x20 = BitVec.ofNat 64 i := by
        rw [hreg3 .x20 (by decide)]
        simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4]
      simp only [hs5_eq, getReg_setPC, s4, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs3_x20]
      rw [bv_add_one (by omega)]; exact congrArg (BitVec.ofNat 64) (by omega)
    have hM5 : HoldsBareissFrom s5 regions.scratch.1 B (k - rem') 0 := by
      intro r c hcr hcond
      have h1' := hM3 r c hcr (by rwa [show i + 1 = k - rem' by omega])
      exact (readBigS_eq_of_limbs fun _ _ => rfl).trans h1'
    have hmu5 : HoldsMuHatUpTo s5 regions.scratch.1 k (muHatOf B) (k - rem') 0 := by
      intro i' j' hj'i' hi'k hcond
      rcases hcond with hlt | ⟨_, hlt⟩
      · exact hmu3 i' j' hj'i' hi'k (by
          by_cases heq : i' = i
          · exact Or.inr ⟨heq, by omega⟩
          · exact Or.inl (by omega))
      · omega
    obtain ⟨t, hrest, hpc_t, hreg_t, hmem_t, hmut⟩ :=
      ih (by omega) s5 hM5 hmu5 rfl
        (by rw [hreg_step .x8 (by decide), hs0])
        (by rw [hreg_step .x9 (by decide), hs1]) hs5_x20
    refine ⟨t, (((((h0.trans h1).trans hjloop).trans h3).trans h4).trans hrest).weaken ?_,
      hpc_t, hreg_step.trans hreg_t, fun a ha => (hmem_t a ha).trans (hmem3 a ha), hmut⟩
    have : 70000 * i ≤ 490000 := by omega
    omega

/-- Master Phase 1 theorem (`PC 593..631` for `1 < k`): precomputes `muHatOf B` in-place in `≤ 3_500_000` cycles! -/
theorem precompute_muHat_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    (hk1 : 1 < k) {B : Basis k} (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    (hred : IsLLLReduced B 5 6)
    {s : State}
    (hB : HoldsBasis s B)
    (hM : ∀ r c : Fin k, c.val ≤ r.val →
      readBigS s (mSlot regions.scratch.1 r.val c.val) = bareissFinal B r c)
    (hout : ∀ r : Fin k, s.getMem (BitVec.ofNat 64 (regions.output.1 + 8 * r.val)) =
      BitVec.ofInt 64 (B r ⟨0, env.hk0⟩))
    (hpc : s.pc = pcAddr PC_exact_svp)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8))
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 regions.output.1) :
    ∃ t : State,
      RunsLe regions s t 3500000 ∧
      t.pc = pcAddr 631 ∧
      HoldsBasis t B ∧
      (∀ r : Fin k, t.getMem (BitVec.ofNat 64 (regions.output.1 + 8 * r.val)) =
        BitVec.ofInt 64 (B r ⟨0, env.hk0⟩)) ∧
      HoldsMuHat t regions.scratch.1 k (muHatOf B) ∧
      ValidMuHat k (muHatOf B) ∧
      (∀ i j : Fin k, j.val < i.val →
        |(muHatOf B i.val j.val : ℝ) - (2 : ℝ) ^ 24 * mu B i j| ≤ 1 / 2) ∧
      t.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 ∧
      t.getReg .x9 = BitVec.ofNat 64 k ∧
      t.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) ∧
      t.getReg .x19 = BitVec.ofNat 64 regions.output.1 := by
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hdisj := env.regions_disjoint
  have h0 := step_ADDI (regions := regions) (s := s) (by decide) hpc decode_593
  set s1 := (s.setReg .x5 (s.getReg .x0 + signExtend12 1)).setPC (pcAddr 594)
  have h1 := step_BGE_notTaken (regions := regions) (s := s1) (by decide) rfl decode_594
    (by
      have hx5 : s1.getReg .x5 = BitVec.ofNat 64 1 := by
        simp only [s1, getReg_setPC, getReg_setReg_eq, ite_true, getReg_x0]; decide
      have hx9 : s1.getReg .x9 = BitVec.ofNat 64 k := by
        simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs1]
      rw [hx5, hx9]; exact bge_lt_false (by decide) (by omega) hk1)
  set s2 := s1.setPC (pcAddr 595)
  have h2 := step_ADDI (regions := regions) (s := s2) (by decide) rfl decode_595
  set s3 := (s2.setReg .x20 (s2.getReg .x0 + signExtend12 1)).setPC (pcAddr 596)
  have hM_init : HoldsBareissFrom s3 regions.scratch.1 B (k - (k - 1)) 0 :=
    fun r c hcr _ => (readBigS_eq_of_limbs fun _ _ => rfl).trans (hM r c hcr)
  have hmu_init : HoldsMuHatUpTo s3 regions.scratch.1 k (muHatOf B) (k - (k - 1)) 0 := by
    intro i j hji _ hcond; omega
  obtain ⟨t, hloop, hpc_t, hreg_t, hmem_t, hmu_t⟩ :=
    mu_i_loop env hdet hgs hred (k - 1) (by omega) s3 hM_init hmu_init rfl
      (by simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs0])
      (by simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs1])
      (by simp only [show k - (k - 1) = 1 by omega, s3, s2, s1, getReg_setPC, getReg_setReg_eq, ite_true, getReg_x0]; decide)
  have hBt : HoldsBasis t B := by
    intro r c
    have hacc := env.b_access r.isLt c.isLt false
    have hidx : r.val * k + c.val < k * k := by
      have h1' : (r.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
      have h2' : r.val * k + k = (r.val + 1) * k := by rw [Nat.succ_mul]
      omega
    rw [hmem_t _ (by unfold bAddr; rw [hacc.1]; omega)]
    exact hB r c
  have hout_t : ∀ r : Fin k, t.getMem (BitVec.ofNat 64 (regions.output.1 + 8 * r.val)) =
      BitVec.ofInt 64 (B r ⟨0, env.hk0⟩) := by
    intro r
    have hacc := env.out_access r.isLt false
    rw [hmem_t _ (by rw [hacc.1]; have := r.isLt; omega)]
    exact hout r
  have hvalid : ValidMuHat k (muHatOf B) := by
    intro i j hji hik
    unfold muHatOf; rw [dif_pos ⟨hji, hik⟩]
    exact (bareiss_muHat_fits hk8 hdet hgs hred (i := ⟨i, hik⟩) (j := ⟨j, by omega⟩) hji).2.2.2.2.2.2.2.1
  have happrox : ∀ i j : Fin k, j.val < i.val →
      |(muHatOf B i.val j.val : ℝ) - (2 : ℝ) ^ 24 * mu B i j| ≤ 1 / 2 := by
    intro i j hji
    unfold muHatOf; rw [dif_pos ⟨hji, i.isLt⟩]
    exact (bareiss_muHat_fits hk8 hdet hgs hred hji).2.2.2.2.2.2.2.2
  refine ⟨t, (((h0.trans h1).trans h2).trans hloop).weaken (by omega), hpc_t,
    hBt, hout_t, hmu_t, hvalid, happrox,
    by rw [hreg_t .x8 (by decide)]; simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs0],
    by rw [hreg_t .x9 (by decide)]; simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs1],
    by rw [hreg_t .x18 (by decide)]; simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs2],
    by rw [hreg_t .x19 (by decide)]; simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs3]⟩

end HermiteSVP.LLL.ExactSVP
