import Submission.Riscv.LLL
import Submission.Math.SVPBox

/-!
# Exact SVP Phase 1 Verification: Fixed-Point `μ̂` Precomputation (`PC 497..543`)

Provides:
1. Signed 64-bit `BitVec` arithmetic and comparison helpers for Exact SVP.
2. Exact SVP scratchpad address definitions (`xAddr`, `candAddr`, `radAddr`, `frameAddr`,
   `topSaveAddr`, `muHatAddr`) and disjointness/access lemmas.
3. Full verification of Phase 1 (`PC 497..543`): precomputing
   `muHat[i, j] = roundDiv (2^24 * bareissFinal B i j) (gramDet B (j+1))`
   for `0 ≤ j < i < k` and storing it at `scratch + 640 + 8 * (8 * i + j)`
   (reusing the unused upper-triangle `M[0, 1..7]` scratchpad region!).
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
    (hv : |v| < 2 ^ 63) (hread : readBigS s base = v) :
    s.getMem (BitVec.ofNat 64 base) = BitVec.ofInt 64 v := by
  have hmod := readBigS_emod s base
  have hlow : (s.getMem (BitVec.ofNat 64 base)).toNat = readBigU s base % 2 ^ 64 := by
    unfold readBigU
    have hstep : ∀ n : Nat, (readBigNat s base (n + 1)) % 2 ^ 64 = (s.getMem (BitVec.ofNat 64 base)).toNat := by
      intro n; induction n with
      | zero =>
        simp only [readBigNat, slotLimb, Nat.zero_add, Finset.sum_range_one, Nat.mul_zero, Nat.add_zero, pow_zero, mul_one]
        exact Nat.mod_eq_of_lt (s.getMem (BitVec.ofNat 64 base)).isLt
      | succ n ih =>
        rw [readBigNat_succ]
        have hpow : 2 ^ 64 ∣ (2 ^ 64) ^ (n + 1) := by rw [pow_succ]; exact dvd_mul_left _ _
        rcases hpow with ⟨c, hc⟩
        have hterm : (slotLimb s base (n + 1)).toNat * (2 ^ 64) ^ (n + 1) =
            ((slotLimb s base (n + 1)).toNat * c) * 2 ^ 64 := by rw [hc]; ring
        rw [hterm, Nat.add_mul_mod_self_right, ih]
    exact (hstep 9).symm
  apply BitVec.eq_of_toNat_eq
  rw [hlow, BitVec.toNat_ofInt]
  have h1 : (readBigU s base : Int) % 2 ^ 64 = (readBigS s base) % 2 ^ 64 := by
    have hdiv : (2 ^ 64 : Int) ∣ (2 ^ 640 : Int) := pow_dvd_pow (2 : Int) (by decide)
    rw [← readBigS_emod s base, Int.emod_emod_of_dvd _ hdiv]
  rw [hread] at h1
  clear hmod
  omega

/-! ## 2. Exact SVP Scratchpad Address Helpers -/

def xAddr (sb j : Nat) : Nat := sb + 8 * j
def candAddr (sb r : Nat) : Nat := sb + 64 + 8 * r
def radAddr (sb j : Nat) : Nat := sb + 128 + 8 * j
def frameAddr (sb lvl off : Nat) : Nat := sb + 192 + 32 * lvl + off
def topSaveAddr (sb off : Nat) : Nat := sb + 448 + off
def muHatAddr (sb i j : Nat) : Nat := sb + 640 + 8 * (8 * i + j)

/-- Memory predicate: `muHat[i, j]` is stored at `muHatAddr sb i j` for all `(i, j)` in a range. -/
def HoldsMuHatUpTo (s : State) (sb k : Nat) (muHat : Nat → Nat → Int) (iLim jLim : Nat) : Prop :=
  ∀ i j : Nat, j < i → i < k → (i < iLim ∨ (i = iLim ∧ j < jLim)) →
    s.getMem (BitVec.ofNat 64 (muHatAddr sb i j)) = BitVec.ofInt 64 (muHat i j)

def HoldsMuHat (s : State) (sb k : Nat) (muHat : Nat → Nat → Int) : Prop :=
  ∀ i j : Nat, j < i → i < k →
    s.getMem (BitVec.ofNat 64 (muHatAddr sb i j)) = BitVec.ofInt 64 (muHat i j)

lemma muHat_in_scratch {i j : Nat} (hi : i < 8) (hj : j < 8) :
    640 + 8 * (8 * i + j) + 8 ≤ SCRATCH_BYTES ∧ (640 + 8 * (8 * i + j)) % 8 = 0 := by
  unfold SCRATCH_BYTES; omega

/-! ## 3. Phase 1 Verification (`PC 497..543`) -/

private lemma mu_sh_step {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {s : State} {sh : Nat} (hsh : sh < 24)
    {val : Int} (hval : readBigS s (tSlot regions.scratch.1 0) = val)
    (hfit : Fits10 (2 * val))
    (hpc : s.pc = pcAddr 516)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 sh) :
    ∃ t : State,
      RunsLe regions s t 132 ∧
      t.pc = pcAddr 516 ∧
      RegsEqOutside (ClobLeaf ++ [.x1, .x22]) s t ∧
      MemEqOutside (tSlot regions.scratch.1 0) (tSlot regions.scratch.1 0 + 80) s t ∧
      readBigS t (tSlot regions.scratch.1 0) = 2 * val ∧
      t.getReg .x22 = BitVec.ofNat 64 (sh + 1) := by
  have hsb := env.scratch_end_lt
  have h0 := step_ADDI (regions := regions) (s := s) (by decide) hpc decode_516
  set s1 := (s.setReg .x5 (s.getReg .x0 + signExtend12 24)).setPC (pcAddr 517)
  have h1 := step_BGE_notTaken (regions := regions) (s := s1) (by decide) rfl decode_517
    (by
      have hx22 : s1.getReg .x22 = BitVec.ofNat 64 sh := by
        simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6]
      have hx5 : s1.getReg .x5 = BitVec.ofNat 64 24 := by
        simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
      rw [hx22, hx5]; exact bge_lt_false (by omega) (by decide) hsh)
  set s2 := s1.setPC (pcAddr 518)
  have h2 := step_ADDI (regions := regions) (s := s2) (by decide) rfl decode_518
  set s3 := (s2.setReg .x10 (s2.getReg .x8 + signExtend12 0)).setPC (pcAddr 519)
  have h3 := step_ADDI (regions := regions) (s := s3) (by decide) rfl decode_519
  set s4 := (s3.setReg .x11 (s3.getReg .x8 + signExtend12 0)).setPC (pcAddr 520)
  have h4 := step_ADDI (regions := regions) (s := s4) (by decide) rfl decode_520
  set s5 := (s4.setReg .x12 (s4.getReg .x8 + signExtend12 0)).setPC (pcAddr 521)
  have h5 := step_JAL (regions := regions) (s := s5) (target := PC_bi_add) (by decide) (by decide) rfl decode_521 (by decide)
  set s6 := (s5.setReg .x1 (pcAddr 522)).setPC (pcAddr PC_bi_add)
  have ht0_addr : s6.getReg .x10 = BitVec.ofNat 64 (tSlot regions.scratch.1 0) := by
    simp only [s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs0]
    unfold tSlot; exact addr_add_zero _ (by unfold SCRATCH_BYTES at hsb; omega)
  have ht0_a1 : s6.getReg .x11 = BitVec.ofNat 64 (tSlot regions.scratch.1 0) := by
    simp only [s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs0]
    unfold tSlot; exact addr_add_zero _ (by unfold SCRATCH_BYTES at hsb; omega)
  have ht0_a2 : s6.getReg .x12 = BitVec.ofNat 64 (tSlot regions.scratch.1 0) := by
    simp only [s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs0]
    unfold tSlot; exact addr_add_zero _ (by unfold SCRATCH_BYTES at hsb; omega)
  obtain ⟨s7, hadd, hpc7, hreg7, hmem7, hu7⟩ :=
    bi_add_spec env (valid_tSlot env (idx := 0) (by decide)) (valid_tSlot env (idx := 0) (by decide))
      (valid_tSlot env (idx := 0) (by decide)) (Or.inl rfl) (Or.inl rfl) (retIdx := 522) (by decide)
      rfl (by simp only [s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]) ht0_addr ht0_a1 ht0_a2
  have hread7 : readBigS s7 (tSlot regions.scratch.1 0) = 2 * val := by
    have h6_s : readBigS s6 (tSlot regions.scratch.1 0) = val := hval
    have hfit' : Fits10 (readBigS s6 (tSlot regions.scratch.1 0) + readBigS s6 (tSlot regions.scratch.1 0)) := by
      rw [h6_s]; simpa [two_mul] using hfit
    rw [bi_add_signed hu7 hfit', h6_s]; ring
  have h7 := step_ADDI (regions := regions) (s := s7) (by decide) hpc7 decode_522
  set s8 := (s7.setReg .x22 (s7.getReg .x22 + signExtend12 1)).setPC (pcAddr 523)
  have h8 := step_JAL (regions := regions) (s := s8) (target := 516) (by decide) (by decide) rfl decode_523 (by decide)
  set t := (s8.setReg .x0 (pcAddr 524)).setPC (pcAddr 516)
  have ht_eq : t = s8.setPC (pcAddr 516) := rfl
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
      Fits10 (2 ^ rem * val) →
      s.pc = pcAddr 516 →
      s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 →
      s.getReg .x22 = BitVec.ofNat 64 (24 - rem) →
      ∃ t : State,
        RunsLe regions s t (132 * rem + 2) ∧
        t.pc = pcAddr 524 ∧
        RegsEqOutside (ClobLeaf ++ [.x1, .x22]) s t ∧
        MemEqOutside (tSlot regions.scratch.1 0) (tSlot regions.scratch.1 0 + 80) s t ∧
        readBigS t (tSlot regions.scratch.1 0) = 2 ^ rem * val := by
  intro rem
  induction rem with
  | zero =>
    intro _ s val hval _ hpc _ hs6
    have h0 := step_ADDI (regions := regions) (s := s) (by decide) hpc decode_516
    set s1 := (s.setReg .x5 (s.getReg .x0 + signExtend12 24)).setPC (pcAddr 517)
    have h1 := step_BGE_taken (regions := regions) (s := s1) (target := 524) (by decide) (by decide) rfl decode_517 (by decide)
      (by
        have hx22 : s1.getReg .x22 = BitVec.ofNat 64 24 := by
          simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6]
        have hx5 : s1.getReg .x5 = BitVec.ofNat 64 24 := by
          simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
        rw [hx22, hx5]; exact bge_ge_true (by decide) (by decide) le_rfl)
    refine ⟨s1.setPC (pcAddr 524), (h0.trans h1).weaken (by omega), rfl, ?_, fun _ _ => rfl, ?_⟩
    · intro reg hreg
      have h5' : reg ≠ .x5 := fun h => hreg (by subst h; decide)
      simp only [getReg_setPC, s1, getReg_setReg_ne _ _ h5']
    · have hmem_eq : readBigS (s1.setPC (pcAddr 524)) (tSlot regions.scratch.1 0) =
          readBigS s (tSlot regions.scratch.1 0) :=
        readBigS_eq_of_limbs fun _ _ => by simp only [s1, slotLimb, getMem_setPC, getMem_setReg]
      rw [hmem_eq, hval, pow_zero, one_mul]
  | succ rem' ih =>
    intro hrem s val hval hfit hpc hs0 hs6
    have hfit2 : Fits10 (2 * val) := by
      have hpow : (2 : Int) ^ (rem' + 1) * val = (2 : Int) ^ rem' * (2 * val) := by rw [pow_succ]; ring
      have hpos : (1 : Int) ≤ (2 : Int) ^ rem' := one_le_pow₀ (by norm_num)
      have h1 : -(2 : Int) ^ 639 ≤ (2 : Int) ^ rem' * (2 * val) := by rw [← hpow]; exact hfit.1
      have h2 : (2 : Int) ^ rem' * (2 * val) < (2 : Int) ^ 639 := by rw [← hpow]; exact hfit.2
      constructor
      · by_cases hnn : 0 ≤ 2 * val
        · have hneg : -(2 : Int) ^ 639 ≤ 0 := neg_nonpos.mpr (by positivity)
          exact le_trans hneg hnn
        · push Not at hnn
          have : (2 : Int) ^ rem' * (2 * val) ≤ 1 * (2 * val) := mul_le_mul_of_nonpos_right hpos hnn.le
          rw [one_mul] at this
          exact le_trans h1 this
      · by_cases hnn : 0 ≤ 2 * val
        · have : 1 * (2 * val) ≤ (2 : Int) ^ rem' * (2 * val) := mul_le_mul_of_nonneg_right hpos hnn
          rw [one_mul] at this
          exact lt_of_le_of_lt this h2
        · push Not at hnn
          have hpos639 : (0 : Int) < (2 : Int) ^ 639 := by positivity
          exact lt_trans hnn hpos639
    obtain ⟨s1, hstep, hpc1, hreg1, hmem1, hval1, hs6_1⟩ :=
      mu_sh_step env (sh := 24 - (rem' + 1)) (by omega) hval hfit2 hpc hs0 hs6
    have hfit_rest : Fits10 (2 ^ rem' * (2 * val)) := by
      have heq : (2 : Int) ^ rem' * (2 * val) = 2 ^ (rem' + 1) * val := by rw [pow_succ]; ring
      rwa [heq]
    have hs6_1' : s1.getReg .x22 = BitVec.ofNat 64 (24 - rem') := by
      rw [hs6_1]; exact congrArg (BitVec.ofNat 64) (by omega)
    obtain ⟨t, hrest, hpc_t, hreg_t, hmem_t, hval_t⟩ :=
      ih (by omega) s1 (2 * val) hval1 hfit_rest hpc1
        (by rw [hreg1 .x8 (by decide), hs0]) hs6_1'
    refine ⟨t, (hstep.trans hrest).weaken (by omega), hpc_t, hreg1.trans hreg_t, hmem1.trans hmem_t, ?_⟩
    rw [hval_t, pow_succ]; ring

/-- Helper: for a `(3, 4)`-LLL-reduced basis with `normSq (gs B l) < 2^39`,
    `0 < gramDet B (j+1) < 2^312` and `|bareissFinal B i j| ≤ gramDet B (j+1) / 2`,
    so `2^24 * bareissFinal B i j` and `bi_round_div` operands easily fit in `Fits10`! -/
private lemma bareiss_muHat_fits {k : Nat} (hk8 : k ≤ 8) {B : Basis k} (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    (hred : IsLLLReduced B 3 4) {i j : Fin k} (hji : j.val < i.val) :
    let num := (2 : Int) ^ 24 * bareissFinal B i j
    let den := gramDet B (j.val + 1)
    0 < den ∧
    Fits10 (bareissFinal B i j) ∧
    Fits10 num ∧
    Fits10 (2 * den) ∧
    Fits10 (2 * |num| + den) ∧
    Fits10 (-num) ∧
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
          intro hm
          rw [Fin.prod_univ_castSucc, pow_succ]
          exact mul_le_mul (ih (by omega)) (hgs _).le (gs_normSq_pos B hdet _).le (by positivity)
      exact hprod_le (j.val + 1) (by omega)
    have hpow : ((2 : ℝ) ^ 39) ^ (j.val + 1) ≤ (2 : ℝ) ^ 312 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact le_trans h1 hpow
  have hden_Z : den < (2 : Int) ^ 313 := by
    have hR : (den : ℝ) ≤ (((2 : Int) ^ 312 : Int) : ℝ) := by
      rw [Int.cast_pow, Int.cast_two]; exact hden_le
    have hZ : den ≤ (2 : Int) ^ 312 := Int.cast_le.mp hR
    exact lt_of_le_of_lt hZ (pow_lt_pow_right₀ (by decide) (by decide))
  have hsr : 2 * |bareissFinal B i j| ≤ den := hred.1 i j hji
  have hnum_abs : |num| ≤ (2 : Int) ^ 23 * den := by
    dsimp only [num]; rw [abs_mul, abs_of_nonneg (by decide : (0 : Int) ≤ 2 ^ 24)]
    have h24 : (2 : Int) ^ 24 = 2 ^ 23 * 2 := by decide
    rw [h24, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsr (by positivity)
  have hnum_lt : |num| < (2 : Int) ^ 336 := by
    calc |num| ≤ (2 : Int) ^ 23 * den := hnum_abs
      _ < (2 : Int) ^ 23 * (2 : Int) ^ 313 := mul_lt_mul_of_pos_left hden_Z (by positivity)
      _ = (2 : Int) ^ 336 := by rw [← pow_add]
  have h313_639 : (2 : Int) ^ 313 < (2 : Int) ^ 639 := pow_lt_pow_right₀ (by decide) (by decide)
  have h314_639 : (2 : Int) ^ 314 < (2 : Int) ^ 639 := pow_lt_pow_right₀ (by decide) (by decide)
  have h336_639 : (2 : Int) ^ 336 < (2 : Int) ^ 639 := pow_lt_pow_right₀ (by decide) (by decide)
  have h338_639 : (2 : Int) ^ 338 < (2 : Int) ^ 639 := pow_lt_pow_right₀ (by decide) (by decide)
  have hfit_b : Fits10 (bareissFinal B i j) := fits10_of_abs_lt <| by
    calc |bareissFinal B i j| ≤ 2 * |bareissFinal B i j| := le_mul_of_one_le_left (abs_nonneg _) (by decide)
      _ ≤ den := hsr
      _ < (2 : Int) ^ 313 := hden_Z
      _ < (2 : Int) ^ 639 := h313_639
  have hfit_num : Fits10 num := fits10_of_abs_lt (lt_trans hnum_lt h336_639)
  have hfit_2d : Fits10 (2 * den) := fits10_of_abs_lt <| by
    rw [abs_of_pos (by omega)]
    calc 2 * den < 2 * (2 : Int) ^ 313 := by omega
      _ = (2 : Int) ^ 314 := by rw [← pow_succ']
      _ < (2 : Int) ^ 639 := h314_639
  have hfit_comb : Fits10 (2 * |num| + den) := fits10_of_abs_lt <| by
    have hpos : 0 < 2 * |num| + den := by have := abs_nonneg num; omega
    rw [abs_of_pos hpos]
    have h313_337 : (2 : Int) ^ 313 < (2 : Int) ^ 337 := pow_lt_pow_right₀ (by decide) (by decide)
    calc 2 * |num| + den < 2 * (2 : Int) ^ 336 + (2 : Int) ^ 313 := by omega
      _ = (2 : Int) ^ 337 + (2 : Int) ^ 313 := by rw [← pow_succ']
      _ < (2 : Int) ^ 337 + (2 : Int) ^ 337 := add_lt_add_left h313_337 _
      _ = (2 : Int) ^ 338 := by rw [← two_mul, ← pow_succ']
      _ < (2 : Int) ^ 639 := h338_639
  have hfit_neg : Fits10 (-num) := fits10_of_abs_lt (by rw [abs_neg]; exact lt_trans hnum_lt h336_639)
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
  exact ⟨hden_pos, hfit_b, hfit_num, hfit_2d, hfit_comb, hfit_neg, hq_abs, hq_real⟩

/-- One `(i, j)` iteration of Phase 1 (`PC 502..540`). -/
private lemma mu_j_step {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    (hred : IsLLLReduced B 3 4)
    {i j : Nat} (hji : j < i) (hik : i < k)
    {s : State}
    (hM_ij : readBigS s (mSlot regions.scratch.1 i j) = bareissFinal B ⟨i, hik⟩ ⟨j, by omega⟩)
    (hM_jj : readBigS s (mSlot regions.scratch.1 j j) = gramDet B (j + 1))
    (hpc : s.pc = pcAddr 502)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 i)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 j) :
    let q := roundDiv ((2 : Int) ^ 24 * bareissFinal B ⟨i, hik⟩ ⟨j, by omega⟩) (gramDet B (j + 1))
    ∃ t : State,
      RunsLe regions s t 260000 ∧
      t.pc = pcAddr 502 ∧
      RegsEqOutside (ClobSdiv ++ [.x4, .x21, .x22]) s t ∧
      (∀ a : Word, (a.toNat < regions.scratch.1 ∨
        (regions.scratch.1 + 560 ≤ a.toNat ∧ a ≠ BitVec.ofNat 64 (muHatAddr regions.scratch.1 i j))) →
        t.getMem a = s.getMem a) ∧
      t.getMem (BitVec.ofNat 64 (muHatAddr regions.scratch.1 i j)) = BitVec.ofInt 64 q ∧
      t.getReg .x21 = BitVec.ofNat 64 (j + 1) := by
  intro q
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hsb := env.scratch_end_lt
  obtain ⟨hden_pos, hfit_b, hfit_num, hfit_2d, hfit_comb, hfit_neg, hq_abs, _⟩ :=
    bareiss_muHat_fits hk8 hdet hgs hred (i := ⟨i, hik⟩) (j := ⟨j, by omega⟩) hji
  -- PC 502: BGE x21, x20 -> not taken (j < i)
  have h0 := step_BGE_notTaken (regions := regions) (s := s) (by decide) hpc decode_502
    (by rw [hs5, hs4]; exact bge_lt_false (by omega) (by omega) hji)
  set s1 := s.setPC (pcAddr 503)
  -- PC 503..505: T1 := 0 via bi_from_s64 (ret PC 506)
  have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_503
  set s2 := (s1.setReg .x10 (s1.getReg .x8 + signExtend12 80)).setPC (pcAddr 504)
  have h2 := step_ADDI (regions := regions) (s := s2) (by decide) rfl decode_504
  set s3 := (s2.setReg .x11 (s2.getReg .x0 + signExtend12 0)).setPC (pcAddr 505)
  have h3 := step_JAL (regions := regions) (s := s3) (target := PC_bi_from_s64) (by decide) (by decide) rfl decode_505 (by decide)
  set s4 := (s3.setReg .x1 (pcAddr 506)).setPC (pcAddr PC_bi_from_s64)
  obtain ⟨s5, hfrom0, hpc5, hreg5, hmem5, ht1_5⟩ :=
    bi_from_s64_spec env (valid_tSlot env (idx := 1) (by decide)) (retIdx := 506) (by decide) rfl
      (by simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs0]
          unfold tSlot; exact addr_add_imm (base := regions.scratch.1) (off := 80) (by unfold SCRATCH_BYTES at hsb; omega) (by decide))
      (show s4.getReg .x11 = BitVec.ofNat 64 0 by
        simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide)
  have ht1_s5 : readBigS s5 (tSlot regions.scratch.1 1) = 0 := by rw [ht1_5]; decide
  have hs5_s0 : s5.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 := by
    rw [hreg5 .x8 (by decide)]; simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs0]
  have hs5_s4 : s5.getReg .x20 = BitVec.ofNat 64 i := by
    rw [hreg5 .x20 (by decide)]; simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4]
  have hs5_s5 : s5.getReg .x21 = BitVec.ofNat 64 j := by
    rw [hreg5 .x21 (by decide)]; simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5]
  -- PC 506..514: T0 := M[i, j] + T1 (= M[i, j]) via bi_add (ret PC 515)
  have h5 := step_ADDI (regions := regions) (s := s5) (by decide) hpc5 decode_506
  set s6 := (s5.setReg .x10 (s5.getReg .x8 + signExtend12 0)).setPC (pcAddr 507)
  have h6 := step_SLLI (regions := regions) (s := s6) (by decide) rfl decode_507
  set s7 := (s6.setReg .x11 (s6.getReg .x20 <<< (3 : Nat))).setPC (pcAddr 508)
  have h7 := step_ADD (regions := regions) (s := s7) (by decide) rfl decode_508
  set s8 := (s7.setReg .x11 (s7.getReg .x11 + s7.getReg .x21)).setPC (pcAddr 509)
  have h8 := step_ADDI (regions := regions) (s := s8) (by decide) rfl decode_509
  set s9 := (s8.setReg .x5 (s8.getReg .x0 + signExtend12 80)).setPC (pcAddr 510)
  have h9 := step_MUL (regions := regions) (s := s9) (by decide) rfl decode_510
  set s10 := (s9.setReg .x11 (s9.getReg .x11 * s9.getReg .x5)).setPC (pcAddr 511)
  have h10 := step_ADD (regions := regions) (s := s10) (by decide) rfl decode_511
  set s11 := (s10.setReg .x11 (s10.getReg .x8 + s10.getReg .x11)).setPC (pcAddr 512)
  have h11 := step_ADDI (regions := regions) (s := s11) (by decide) rfl decode_512
  set s12 := (s11.setReg .x11 (s11.getReg .x11 + signExtend12 560)).setPC (pcAddr 513)
  have h12 := step_ADDI (regions := regions) (s := s12) (by decide) rfl decode_513
  set s13 := (s12.setReg .x12 (s12.getReg .x8 + signExtend12 80)).setPC (pcAddr 514)
  have h13 := step_JAL (regions := regions) (s := s13) (target := PC_bi_add) (by decide) (by decide) rfl decode_514 (by decide)
  set s14 := (s13.setReg .x1 (pcAddr 515)).setPC (pcAddr PC_bi_add)
  have hs14_a0 : s14.getReg .x10 = BitVec.ofNat 64 (tSlot regions.scratch.1 0) := by
    simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs5_s0]
    unfold tSlot; exact addr_add_zero _ (by unfold SCRATCH_BYTES at hsb; omega)
  have hs14_a1 : s14.getReg .x11 = BitVec.ofNat 64 (mSlot regions.scratch.1 i j) := by
    simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs5_s0, hs5_s4, hs5_s5, getReg_x0]
    rw [bv_shl3_small (by omega), bv_add_small (by omega),
        show (0 : Word) + signExtend12 80 = BitVec.ofNat 64 80 by decide,
        bv_mul_small (by omega) (by decide), bv_add_small (by unfold SCRATCH_BYTES at hsb; omega),
        show (560 : BitVec 12) = BitVec.ofNat 12 560 from rfl,
        addr_add_imm (base := regions.scratch.1 + (8 * i + j) * 80) (off := 560)
          (by unfold SCRATCH_BYTES at hsb; omega) (by decide)]
    exact congrArg (BitVec.ofNat 64) (by unfold mSlot; omega)
  have hs14_a2 : s14.getReg .x12 = BitVec.ofNat 64 (tSlot regions.scratch.1 1) := by
    simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs5_s0]
    unfold tSlot; exact addr_add_imm (base := regions.scratch.1) (off := 80) (by unfold SCRATCH_BYTES at hsb; omega) (by decide)
  obtain ⟨s15, hadd0, hpc15, hreg15, hmem15, hu15⟩ :=
    bi_add_spec env (valid_tSlot env (idx := 0) (by decide)) (valid_mSlot env (by omega) (by omega))
      (valid_tSlot env (idx := 1) (by decide))
      (Or.inr (Or.inl (by unfold tSlot mSlot; omega)))
      (Or.inr (Or.inl (by unfold tSlot; omega))) (retIdx := 515) (by decide)
      rfl (by simp only [s14, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]) hs14_a0 hs14_a1 hs14_a2
  have hT0_15 : readBigS s15 (tSlot regions.scratch.1 0) = bareissFinal B ⟨i, hik⟩ ⟨j, by omega⟩ := by
    have hM14 : readBigS s14 (mSlot regions.scratch.1 i j) = bareissFinal B ⟨i, hik⟩ ⟨j, by omega⟩ := by
      have hfr := readBigS_frame (base := mSlot regions.scratch.1 i j)
        (by unfold mSlot SCRATCH_BYTES at *; omega) (Or.inr (by unfold tSlot mSlot; omega)) hmem5
      exact hfr.trans hM_ij
    have hT1_14 : readBigS s14 (tSlot regions.scratch.1 1) = 0 := ht1_s5
    rw [bi_add_signed hu15 (by rw [hM14, hT1_14, add_zero]; exact hfit_b), hM14, hT1_14, add_zero]
  -- PC 515..524: shift T0 left by 24 via mu_sh_loop
  have h15 := step_ADDI (regions := regions) (s := s15) (by decide) hpc15 decode_515
  set s16 := (s15.setReg .x22 (s15.getReg .x0 + signExtend12 0)).setPC (pcAddr 516)
  have hs16_s0 : s16.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 := by
    simp only [s16, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg15 .x8 (by decide)]
    simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5_s0]
  obtain ⟨s17, hsh_run, hpc17, hreg17, hmem17, hT0_17⟩ :=
    mu_sh_loop env 24 le_rfl s16 (bareissFinal B ⟨i, hik⟩ ⟨j, by omega⟩) hT0_15 hfit_num rfl hs16_s0
      (by simp only [Nat.sub_self, s16, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide)
  have hs17_s0 : s17.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 := by
    rw [hreg17 .x8 (by decide), hs16_s0]
  have hs17_s4 : s17.getReg .x20 = BitVec.ofNat 64 i := by
    rw [hreg17 .x20 (by decide)]
    simp only [s16, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg15 .x20 (by decide)]
    simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5_s4]
  have hs17_s5 : s17.getReg .x21 = BitVec.ofNat 64 j := by
    rw [hreg17 .x21 (by decide)]
    simp only [s16, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg15 .x21 (by decide)]
    simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5_s5]
  -- PC 524..532: T1 := bi_round_div(T0, M[j, j]) (ret PC 533 in x4 = TP)
  have h17 := step_ADDI (regions := regions) (s := s17) (by decide) hpc17 decode_524
  set s18 := (s17.setReg .x10 (s17.getReg .x8 + signExtend12 80)).setPC (pcAddr 525)
  have h18 := step_ADDI (regions := regions) (s := s18) (by decide) rfl decode_525
  set s19 := (s18.setReg .x11 (s18.getReg .x8 + signExtend12 0)).setPC (pcAddr 526)
  have h19 := step_SLLI (regions := regions) (s := s19) (by decide) rfl decode_526
  set s20 := (s19.setReg .x12 (s19.getReg .x21 <<< (3 : Nat))).setPC (pcAddr 527)
  have h20 := step_ADD (regions := regions) (s := s20) (by decide) rfl decode_527
  set s21 := (s20.setReg .x12 (s20.getReg .x12 + s20.getReg .x21)).setPC (pcAddr 528)
  have h21 := step_ADDI (regions := regions) (s := s21) (by decide) rfl decode_528
  set s22 := (s21.setReg .x5 (s21.getReg .x0 + signExtend12 80)).setPC (pcAddr 529)
  have h22 := step_MUL (regions := regions) (s := s22) (by decide) rfl decode_529
  set s23 := (s22.setReg .x12 (s22.getReg .x12 * s22.getReg .x5)).setPC (pcAddr 530)
  have h23 := step_ADD (regions := regions) (s := s23) (by decide) rfl decode_530
  set s24 := (s23.setReg .x12 (s23.getReg .x8 + s23.getReg .x12)).setPC (pcAddr 531)
  have h24 := step_ADDI (regions := regions) (s := s24) (by decide) rfl decode_531
  set s25 := (s24.setReg .x12 (s24.getReg .x12 + signExtend12 560)).setPC (pcAddr 532)
  have h25 := step_JAL (regions := regions) (s := s25) (target := PC_bi_round_div) (by decide) (by decide) rfl decode_532 (by decide)
  set s26 := (s25.setReg .x4 (pcAddr 533)).setPC (pcAddr PC_bi_round_div)
  have hmem_s_17 : MemEqOutside regions.scratch.1 (regions.scratch.1 + 160) s s17 := by
    intro a ha
    have h17_15 : s17.getMem a = s15.getMem a := hmem17 a (by unfold tSlot; omega)
    have h15_5 : s15.getMem a = s5.getMem a := hmem15 a (by unfold tSlot; omega)
    have h5_s : s5.getMem a = s.getMem a := hmem5 a (by unfold tSlot; omega)
    rw [h17_15, h15_5, h5_s]
  have hMjj_26 : readBigS s26 (mSlot regions.scratch.1 j j) = gramDet B (j + 1) := by
    have hfr := readBigS_frame (base := mSlot regions.scratch.1 j j)
      (by unfold mSlot SCRATCH_BYTES at *; omega) (Or.inr (by unfold mSlot; omega)) hmem_s_17
    exact hfr.trans hM_jj
  have hT0_26 : readBigS s26 (tSlot regions.scratch.1 0) = (2 : Int) ^ 24 * bareissFinal B ⟨i, hik⟩ ⟨j, by omega⟩ := hT0_17
  have hs26_a0 : s26.getReg .x10 = BitVec.ofNat 64 (tSlot regions.scratch.1 1) := by
    simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs17_s0]
    unfold tSlot; exact addr_add_imm (base := regions.scratch.1) (off := 80) (by unfold SCRATCH_BYTES at hsb; omega) (by decide)
  have hs26_a1 : s26.getReg .x11 = BitVec.ofNat 64 (tSlot regions.scratch.1 0) := by
    simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs17_s0]
    unfold tSlot; exact addr_add_zero _ (by unfold SCRATCH_BYTES at hsb; omega)
  have hs26_a2 : s26.getReg .x12 = BitVec.ofNat 64 (mSlot regions.scratch.1 j j) := by
    simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs17_s0, hs17_s5, getReg_x0]
    rw [bv_shl3_small (by omega), bv_add_small (by omega),
        show (0 : Word) + signExtend12 80 = BitVec.ofNat 64 80 by decide,
        bv_mul_small (by omega) (by decide), bv_add_small (by unfold SCRATCH_BYTES at hsb; omega),
        show (560 : BitVec 12) = BitVec.ofNat 12 560 from rfl,
        addr_add_imm (base := regions.scratch.1 + (8 * j + j) * 80) (off := 560)
          (by unfold SCRATCH_BYTES at hsb; omega) (by decide)]
    exact congrArg (BitVec.ofNat 64) (by unfold mSlot; omega)
  obtain ⟨s27, hrdiv, hpc27, hreg27, hmem27, hT1_27⟩ :=
    bi_round_div_spec env (valid_tSlot env (idx := 1) (by decide)) (valid_tSlot env (idx := 0) (by decide))
      (valid_mSlot env (by omega) (by omega))
      (Or.inr (by unfold tSlot; omega))
      (Or.inl (by unfold tSlot mSlot; omega))
      (Or.inl (by unfold tSlot; omega)) (Or.inl (by unfold tSlot; omega)) (Or.inl (by unfold tSlot; omega))
      (Or.inl (by unfold tSlot; omega)) (Or.inl (by unfold tSlot; omega)) (Or.inl (by unfold tSlot; omega))
      (Or.inr (by unfold mSlot; omega)) (Or.inr (by unfold mSlot; omega)) (Or.inr (by unfold mSlot; omega))
      (retIdx := 533) (by decide)
      (by rw [hMjj_26]; exact hden_pos)
      (by rw [hMjj_26]; exact hfit_2d)
      (by rw [hT0_26, hMjj_26]; exact hfit_comb)
      (by rw [hT0_26]; exact hfit_neg)
      rfl
      (by simp only [s26, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs17_s0])
      hs26_a0 hs26_a1 hs26_a2
  rw [hT0_26, hMjj_26] at hT1_27
  have hs27_s0 : s27.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 := by
    rw [hreg27 .x8 (by decide)]
    simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs17_s0]
  have hs27_s4 : s27.getReg .x20 = BitVec.ofNat 64 i := by
    rw [hreg27 .x20 (by decide)]
    simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs17_s4]
  have hs27_s5 : s27.getReg .x21 = BitVec.ofNat 64 j := by
    rw [hreg27 .x21 (by decide)]
    simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs17_s5]
  -- PC 533..540: load T1[0], store to muHatAddr(i, j), j += 1, jump back to PC 502
  have haccT1 := env.scratch_access (off := 80) (by unfold SCRATCH_BYTES; omega) (by decide) false
  have haddrT1 : s27.getReg .x8 + signExtend12 80 = BitVec.ofNat 64 (tSlot regions.scratch.1 1) := by
    rw [hs27_s0]; unfold tSlot; exact addr_add_imm (off := 80) (by unfold SCRATCH_BYTES at hsb; omega) (by decide)
  have h27 := step_LD (regions := regions) (s := s27) (by decide) hpc27 decode_533
    (by rw [haddrT1]; unfold tSlot; exact haccT1.2.1)
    (by rw [haddrT1]; unfold tSlot; exact haccT1.2.2.1)
    (by rw [haddrT1]; unfold tSlot; exact haccT1.2.2.2)
  set s28 := (s27.setReg .x5 (s27.getMem (s27.getReg .x8 + signExtend12 80))).setPC (pcAddr 534)
  have h28 := step_SLLI (regions := regions) (s := s28) (by decide) rfl decode_534
  set s29 := (s28.setReg .x6 (s28.getReg .x20 <<< (3 : Nat))).setPC (pcAddr 535)
  have h29 := step_ADD (regions := regions) (s := s29) (by decide) rfl decode_535
  set s30 := (s29.setReg .x6 (s29.getReg .x6 + s29.getReg .x21)).setPC (pcAddr 536)
  have h30 := step_SLLI (regions := regions) (s := s30) (by decide) rfl decode_536
  set s31 := (s30.setReg .x6 (s30.getReg .x6 <<< (3 : Nat))).setPC (pcAddr 537)
  have h31 := step_ADD (regions := regions) (s := s31) (by decide) rfl decode_537
  set s32 := (s31.setReg .x6 (s31.getReg .x8 + s31.getReg .x6)).setPC (pcAddr 538)
  have hmu_acc := env.scratch_access (off := 640 + 8 * (8 * i + j))
    (muHat_in_scratch (by omega) (by omega)).1 (muHat_in_scratch (by omega) (by omega)).2 true
  have haddrMu : s32.getReg .x6 + signExtend12 640 = BitVec.ofNat 64 (muHatAddr regions.scratch.1 i j) := by
    simp only [s32, s31, s30, s29, s28, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs27_s0, hs27_s4, hs27_s5]
    rw [bv_shl3_small (by omega), bv_add_small (by omega), bv_shl3_small (by omega),
        bv_add_small (by unfold SCRATCH_BYTES at hsb; omega),
        show (640 : BitVec 12) = BitVec.ofNat 12 640 from rfl,
        addr_add_imm (base := regions.scratch.1 + 8 * (8 * i + j)) (off := 640)
          (by unfold SCRATCH_BYTES at hsb; omega) (by decide)]
    exact congrArg (BitVec.ofNat 64) (by unfold muHatAddr; omega)
  have hmu_eq : muHatAddr regions.scratch.1 i j = regions.scratch.1 + (640 + 8 * (8 * i + j)) := by
    unfold muHatAddr; omega
  have h32 := step_SD (regions := regions) (s := s32) (by decide) rfl decode_538
    (by rw [haddrMu, hmu_eq]; exact hmu_acc.2.1)
    (by rw [haddrMu, hmu_eq]; exact hmu_acc.2.2.1)
    (by rw [haddrMu, hmu_eq]; exact hmu_acc.2.2.2)
  set s33 := (s32.setMem (s32.getReg .x6 + signExtend12 640) (s32.getReg .x5)).setPC (pcAddr 539)
  have h33 := step_ADDI (regions := regions) (s := s33) (by decide) rfl decode_539
  set s34 := (s33.setReg .x21 (s33.getReg .x21 + signExtend12 1)).setPC (pcAddr 540)
  have h34 := step_JAL (regions := regions) (s := s34) (target := 502) (by decide) (by decide) rfl decode_540 (by decide)
  set t := (s34.setReg .x0 (pcAddr 541)).setPC (pcAddr 502)
  have ht_eq : t = s34.setPC (pcAddr 502) := rfl
  have hruns_pre1 := ((((h0.trans h1).trans h2).trans h3).trans hfrom0)
  have hruns_pre2 := ((((((((((h5.trans h6).trans h7).trans h8).trans h9).trans h10).trans h11).trans h12).trans h13).trans hadd0).trans h15).trans hsh_run
  have hruns_pre3 := ((((((((((h17.trans h18).trans h19).trans h20).trans h21).trans h22).trans h23).trans h24).trans h25).trans hrdiv))
  have hruns_post := (((((((h27.trans h28).trans h29).trans h30).trans h31).trans h32).trans h33).trans h34)
  refine ⟨t, (((hruns_pre1.trans hruns_pre2).trans hruns_pre3).trans hruns_post).weaken (by decide), rfl, ?_, ?_, ?_, ?_⟩
  · -- RegsEqOutside (ClobSdiv ++ [.x4, .x21, .x22]) s t
    intro reg hreg
    have hdiv : reg ∉ ClobSdiv := fun h => hreg (List.mem_append_left _ h)
    have h4' : reg ≠ .x4 := fun h => hreg (by subst h; simp)
    have hx21 : reg ≠ .x21 := fun h => hreg (by subst h; simp)
    have hx22 : reg ≠ .x22 := fun h => hreg (by subst h; simp)
    have hleaf : reg ∉ ClobLeaf := fun h => hdiv (by revert h; cases reg <;> decide)
    have h1' : reg ≠ .x1 := fun h => hdiv (by subst h; decide)
    have h5' : reg ≠ .x5 := fun h => hdiv (by subst h; decide)
    have h6' : reg ≠ .x6 := fun h => hdiv (by subst h; decide)
    have h10' : reg ≠ .x10 := fun h => hdiv (by subst h; decide)
    have h11' : reg ≠ .x11 := fun h => hdiv (by subst h; decide)
    have h12' : reg ≠ .x12 := fun h => hdiv (by subst h; decide)
    have hr17_eq : s17.getReg reg = s.getReg reg := by
      rw [hreg17 reg (by simp [hleaf, h1', hx22])]
      simp only [s16, getReg_setPC, getReg_setReg_ne _ _ hx22]
      rw [hreg15 reg hleaf]
      simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, getReg_setPC,
        getReg_setReg_ne _ _ h1', getReg_setReg_ne _ _ h12', getReg_setReg_ne _ _ h11',
        getReg_setReg_ne _ _ h10', getReg_setReg_ne _ _ h5']
      rw [hreg5 reg hleaf]
      simp only [s4, s3, s2, s1, getReg_setPC,
        getReg_setReg_ne _ _ h1', getReg_setReg_ne _ _ h11', getReg_setReg_ne _ _ h10']
    simp only [ht_eq, getReg_setPC, s34, s33, s32, s31, s30, s29, s28, getReg_setMem,
      getReg_setReg_ne _ _ hx21, getReg_setReg_ne _ _ h6', getReg_setReg_ne _ _ h5']
    rw [hreg27 reg hdiv]
    simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, getReg_setPC,
      getReg_setReg_ne _ _ h4', getReg_setReg_ne _ _ h12', getReg_setReg_ne _ _ h11',
      getReg_setReg_ne _ _ h10', getReg_setReg_ne _ _ h5', hr17_eq]
  · -- Memory framing outside [sb, sb + 560) and muHatAddr(i, j)
    intro a ha
    have h27_eq : s27.getMem a = s.getMem a := by
      have h27_26 : s27.getMem a = s26.getMem a := by
        apply hmem27 a
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl <;> (try unfold tSlot) <;> rcases ha with hlt | ⟨hge, _⟩ <;> omega
      rw [h27_26]
      exact hmem_s_17 a (by rcases ha with hlt | ⟨hge, _⟩ <;> omega)
    rcases ha with hlt | ⟨hge, hne⟩
    · have hne' : a ≠ BitVec.ofNat 64 (muHatAddr regions.scratch.1 i j) := by
        intro heq; rw [heq, hmu_eq, hmu_acc.1] at hlt; omega
      simp only [ht_eq, getMem_setPC, s34, s33, getMem_setReg, haddrMu]
      rw [getMem_setMem_ne _ _ hne']
      exact h27_eq
    · simp only [ht_eq, getMem_setPC, s34, s33, getMem_setReg, haddrMu]
      rw [getMem_setMem_ne _ _ hne]
      exact h27_eq
  · -- Value stored at muHatAddr(i, j) is BitVec.ofInt 64 q
    simp only [ht_eq, getMem_setPC, s34, s33, getMem_setReg, haddrMu, getMem_setMem_eq, ite_true]
    simp only [s32, s31, s30, s29, s28, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, haddrT1]
    exact readBigS_lowWord_of_s64 (lt_of_le_of_lt hq_abs (by decide)) hT1_27
  · -- x21 = j + 1
    simp only [ht_eq, getReg_setPC, s34, s33, s32, s31, s30, s29, s28, getReg_setMem,
      getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs27_s5]
    exact bv_add_one (by omega)

/-- Exact fixed-point rounding function `muHatOf B i j`. -/
def muHatOf {k : Nat} (B : Basis k) (i j : Nat) : Int :=
  if h : j < i ∧ i < k then
    roundDiv ((2 : Int) ^ 24 * bareissFinal B ⟨i, h.2⟩ ⟨j, by omega⟩) (gramDet B (j + 1))
  else 0

private lemma mu_j_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    (hred : IsLLLReduced B 3 4)
    {i : Nat} (hik : i < k) :
    ∀ (rem : Nat), rem ≤ i → ∀ (s : State),
      (∀ r c : Fin k, c.val ≤ r.val →
        readBigS s (mSlot regions.scratch.1 r.val c.val) = bareissFinal B r c) →
      HoldsMuHatUpTo s regions.scratch.1 k (muHatOf B) i (i - rem) →
      s.pc = pcAddr 502 →
      s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 →
      s.getReg .x20 = BitVec.ofNat 64 i →
      s.getReg .x21 = BitVec.ofNat 64 (i - rem) →
      ∃ t : State,
        RunsLe regions s t (260000 * rem + 1) ∧
        t.pc = pcAddr 541 ∧
        RegsEqOutside (ClobSdiv ++ [.x4, .x21, .x22]) s t ∧
        (∀ a : Word, (a.toNat < regions.scratch.1 ∨ regions.scratch.1 + 1200 ≤ a.toNat) → t.getMem a = s.getMem a) ∧
        (∀ r c : Fin k, c.val ≤ r.val →
          readBigS t (mSlot regions.scratch.1 r.val c.val) = bareissFinal B r c) ∧
        HoldsMuHatUpTo t regions.scratch.1 k (muHatOf B) i i := by
  intro rem
  induction rem with
  | zero =>
    intro _ s hM hmu hpc _ hs4 hs5
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have h0 := step_BGE_taken (regions := regions) (s := s) (target := 541) (by decide) (by decide) hpc decode_502 (by decide)
      (by rw [hs5, hs4]; simp only [Nat.sub_zero]; exact bge_ge_true (by omega) (by omega) le_rfl)
    refine ⟨s.setPC (pcAddr 541), h0.weaken (by omega), rfl, fun _ _ => rfl, fun _ _ => rfl, hM, ?_⟩
    intro i' j' hj'i' hi'k hcond; exact hmu i' j' hj'i' hi'k (by simpa [Nat.sub_zero] using hcond)
  | succ rem' ih =>
    intro hrem s hM hmu hpc hs0 hs4 hs5
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have hsb := env.scratch_end_lt
    set j := i - (rem' + 1)
    have hji : j < i := by omega
    have hM_ij := hM ⟨i, hik⟩ ⟨j, by omega⟩ hji.le
    have hM_jj : readBigS s (mSlot regions.scratch.1 j j) = gramDet B (j + 1) := by
      have h1 := hM ⟨j, by omega⟩ ⟨j, by omega⟩ le_rfl
      rw [bareissFinal_diag B ⟨j, by omega⟩] at h1
      exact h1
    obtain ⟨s1, hstep, hpc1, hreg1, hmem1, hval1, hs5_1⟩ :=
      mu_j_step env hdet hgs hred hji hik hM_ij hM_jj hpc hs0 hs4 hs5
    have hmem1_out : ∀ a : Word, (a.toNat < regions.scratch.1 ∨ regions.scratch.1 + 1200 ≤ a.toNat) →
        s1.getMem a = s.getMem a := by
      intro a ha
      apply hmem1 a
      rcases ha with hlt | hge
      · exact Or.inl hlt
      · refine Or.inr ⟨by omega, ?_⟩
        have hacc := env.scratch_access (off := 640 + 8 * (8 * i + j))
          (muHat_in_scratch (by omega) (by omega)).1 (muHat_in_scratch (by omega) (by omega)).2 false
        have hmu_eq : muHatAddr regions.scratch.1 i j = regions.scratch.1 + (640 + 8 * (8 * i + j)) := by
          unfold muHatAddr; omega
        intro heq; rw [heq, hmu_eq, hacc.1] at hge; omega
    -- Lower triangle M[r, c] (c <= r) is preserved:
    -- r = 0, c = 0 sits at [sb + 560, sb + 640); r >= 1 sits at >= sb + 1200!
    have hM1 : ∀ r c : Fin k, c.val ≤ r.val →
        readBigS s1 (mSlot regions.scratch.1 r.val c.val) = bareissFinal B r c := by
      intro r c hcr
      have hpres : readBigS s1 (mSlot regions.scratch.1 r.val c.val) = readBigS s (mSlot regions.scratch.1 r.val c.val) := by
        apply readBigS_eq_of_limbs
        intro idx hidx
        apply hmem1
        have hacc_l := env.scratch_access (off := 560 + 80 * (8 * r.val + c.val) + 8 * idx)
          (by unfold SCRATCH_BYTES; have := r.isLt; have := c.isLt; omega) (by omega) false
        have hadd_eq : mSlot regions.scratch.1 r.val c.val + 8 * idx =
            regions.scratch.1 + (560 + 80 * (8 * r.val + c.val) + 8 * idx) := by
          unfold mSlot; omega
        rw [hadd_eq, hacc_l.1]
        refine Or.inr ⟨by omega, ?_⟩
        have hacc_mu := env.scratch_access (off := 640 + 8 * (8 * i + j))
          (muHat_in_scratch (by omega) (by omega)).1 (muHat_in_scratch (by omega) (by omega)).2 false
        have hmu_eq : muHatAddr regions.scratch.1 i j = regions.scratch.1 + (640 + 8 * (8 * i + j)) := by
          unfold muHatAddr; omega
        apply word_ne_of_toNat_ne
        rw [hacc_l.1, hmu_eq, hacc_mu.1]
        by_cases hr0 : r.val = 0
        · have hc0 : c.val = 0 := by omega
          omega
        · omega
      rw [hpres]; exact hM r c hcr
    have hmu1 : HoldsMuHatUpTo s1 regions.scratch.1 k (muHatOf B) i (i - rem') := by
      intro i' j' hj'i' hi'k hcond
      by_cases heq : i' = i ∧ j' = j
      · rcases heq with ⟨rfl, rfl⟩
        rw [hval1]; unfold muHatOf; rw [dif_pos ⟨hji, hik⟩]
      · have hacc1 := env.scratch_access (off := 640 + 8 * (8 * i' + j'))
          (muHat_in_scratch (by omega) (by omega)).1 (muHat_in_scratch (by omega) (by omega)).2 false
        have hacc2 := env.scratch_access (off := 640 + 8 * (8 * i + j))
          (muHat_in_scratch (by omega) (by omega)).1 (muHat_in_scratch (by omega) (by omega)).2 false
        have heq1 : muHatAddr regions.scratch.1 i' j' = regions.scratch.1 + (640 + 8 * (8 * i' + j')) := by
          unfold muHatAddr; omega
        have heq2 : muHatAddr regions.scratch.1 i j = regions.scratch.1 + (640 + 8 * (8 * i + j)) := by
          unfold muHatAddr; omega
        rw [hmem1 _ (Or.inr ⟨by rw [heq1, hacc1.1]; omega,
          by apply word_ne_of_toNat_ne; rw [heq1, heq2, hacc1.1, hacc2.1]; omega⟩)]
        exact hmu i' j' hj'i' hi'k (by
          rcases hcond with hlt | ⟨rfl, hlt⟩
          · exact Or.inl hlt
          · refine Or.inr ⟨rfl, ?_⟩
            have hne_j : j' ≠ j := fun hj => heq ⟨rfl, hj⟩
            omega)
    have hs5_1' : s1.getReg .x21 = BitVec.ofNat 64 (i - rem') := by
      rw [hs5_1]; exact congrArg (BitVec.ofNat 64) (by omega)
    obtain ⟨t, hrest, hpc_t, hreg_t, hmem_t, hMt, hmut⟩ :=
      ih (by omega) s1 hM1 hmu1 hpc1 (by rw [hreg1 .x8 (by decide), hs0])
        (by rw [hreg1 .x20 (by decide), hs4]) hs5_1'
    refine ⟨t, (hstep.trans hrest).weaken (by omega), hpc_t, hreg1.trans hreg_t, ?_, hMt, hmut⟩
    intro a ha; rw [hmem_t a ha, hmem1_out a ha]

private lemma mu_i_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    (hred : IsLLLReduced B 3 4) :
    ∀ (rem : Nat), rem < k → ∀ (s : State),
      (∀ r c : Fin k, c.val ≤ r.val →
        readBigS s (mSlot regions.scratch.1 r.val c.val) = bareissFinal B r c) →
      HoldsMuHatUpTo s regions.scratch.1 k (muHatOf B) (k - rem) 0 →
      s.pc = pcAddr 500 →
      s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x20 = BitVec.ofNat 64 (k - rem) →
      ∃ t : State,
        RunsLe regions s t (2100000 * rem + 1) ∧
        t.pc = pcAddr 543 ∧
        RegsEqOutside (ClobSdiv ++ [.x4, .x20, .x21, .x22]) s t ∧
        (∀ a : Word, (a.toNat < regions.scratch.1 ∨ regions.scratch.1 + 1200 ≤ a.toNat) → t.getMem a = s.getMem a) ∧
        HoldsMuHat t regions.scratch.1 k (muHatOf B) := by
  intro rem
  induction rem with
  | zero =>
    intro _ s _ hmu hpc _ hs1 hs4
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have h0 := step_BGE_taken (regions := regions) (s := s) (target := 543) (by decide) (by decide) hpc decode_500 (by decide)
      (by rw [hs4, hs1]; simp only [Nat.sub_zero]; exact bge_ge_true (by omega) (by omega) le_rfl)
    refine ⟨s.setPC (pcAddr 543), h0.weaken (by omega), rfl, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
    intro i j hji hik
    exact hmu i j hji hik (Or.inl (by omega))
  | succ rem' ih =>
    intro hrem s hM hmu hpc hs0 hs1 hs4
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    set i := k - (rem' + 1)
    have hik : i < k := by omega
    have h0 := step_BGE_notTaken (regions := regions) (s := s) (by decide) hpc decode_500
      (by rw [hs4, hs1]; exact bge_lt_false (by omega) (by omega) hik)
    set s1 := s.setPC (pcAddr 501)
    have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_501
    set s2 := (s1.setReg .x21 (s1.getReg .x0 + signExtend12 0)).setPC (pcAddr 502)
    have hmu2 : HoldsMuHatUpTo s2 regions.scratch.1 k (muHatOf B) i (i - i) := by
      intro i' j' hj'i' hi'k hcond
      exact hmu i' j' hj'i' hi'k (by simpa [Nat.sub_self] using hcond)
    obtain ⟨s3, hjloop, hpc3, hreg3, hmem3, hM3, hmu3⟩ :=
      mu_j_loop env hdet hgs hred hik i le_rfl s2 hM hmu2 rfl
        (by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs0])
        (by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4])
        (by simp only [Nat.sub_self, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide)
    have h3 := step_ADDI (regions := regions) (s := s3) (by decide) hpc3 decode_541
    set s4 := (s3.setReg .x20 (s3.getReg .x20 + signExtend12 1)).setPC (pcAddr 542)
    have h4 := step_JAL (regions := regions) (s := s4) (target := 500) (by decide) (by decide) rfl decode_542 (by decide)
    set s5 := (s4.setReg .x0 (pcAddr 543)).setPC (pcAddr 500)
    have hs5_eq : s5 = s4.setPC (pcAddr 500) := rfl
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
      rw [bv_add_one (by omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hmu5 : HoldsMuHatUpTo s5 regions.scratch.1 k (muHatOf B) (k - rem') 0 := by
      intro i' j' hj'i' hi'k hcond
      rcases hcond with hlt | ⟨_, hlt⟩
      · exact hmu3 i' j' hj'i' hi'k (by
          by_cases heq : i' = i
          · exact Or.inr ⟨heq, by omega⟩
          · exact Or.inl (by omega))
      · omega
    obtain ⟨t, hrest, hpc_t, hreg_t, hmem_t, hmut⟩ :=
      ih (by omega) s5 hM3 hmu5 rfl
        (by rw [hreg_step .x8 (by decide), hs0])
        (by rw [hreg_step .x9 (by decide), hs1]) hs5_x20
    refine ⟨t, (((((h0.trans h1).trans hjloop).trans h3).trans h4).trans hrest).weaken ?_,
      hpc_t, hreg_step.trans hreg_t, fun a ha => (hmem_t a ha).trans (hmem3 a ha), hmut⟩
    have : 260000 * i ≤ 2080000 := by omega
    omega

/-- Master Phase 1 theorem (`PC 497..543` for `1 < k`): precomputes `muHatOf B` in `≤ 15_000_000` cycles! -/
theorem precompute_muHat_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    (hk1 : 1 < k) {B : Basis k} (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    (hred : IsLLLReduced B 3 4)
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
      RunsLe regions s t 15000000 ∧
      t.pc = pcAddr 543 ∧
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
  have h0 := step_ADDI (regions := regions) (s := s) (by decide) hpc decode_497
  set s1 := (s.setReg .x5 (s.getReg .x0 + signExtend12 1)).setPC (pcAddr 498)
  have h1 := step_BGE_notTaken (regions := regions) (s := s1) (by decide) rfl decode_498
    (by
      have hx5 : s1.getReg .x5 = BitVec.ofNat 64 1 := by
        simp only [s1, getReg_setPC, getReg_setReg_eq, ite_true, getReg_x0]; decide
      have hx9 : s1.getReg .x9 = BitVec.ofNat 64 k := by
        simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs1]
      rw [hx5, hx9]; exact bge_lt_false (by decide) (by omega) hk1)
  set s2 := s1.setPC (pcAddr 499)
  have h2 := step_ADDI (regions := regions) (s := s2) (by decide) rfl decode_499
  set s3 := (s2.setReg .x20 (s2.getReg .x0 + signExtend12 1)).setPC (pcAddr 500)
  have hmu_init : HoldsMuHatUpTo s3 regions.scratch.1 k (muHatOf B) (k - (k - 1)) 0 := by
    intro i j hji _ hcond; omega
  obtain ⟨t, hloop, hpc_t, hreg_t, hmem_t, hmu_t⟩ :=
    mu_i_loop env hdet hgs hred (k - 1) (by omega) s3 hM hmu_init rfl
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
    rw [hmem_t _ (Or.inl (by unfold bAddr; rw [hacc.1]; omega))]
    exact hB r c
  have hout_t : ∀ r : Fin k, t.getMem (BitVec.ofNat 64 (regions.output.1 + 8 * r.val)) =
      BitVec.ofInt 64 (B r ⟨0, env.hk0⟩) := by
    intro r
    have hacc := env.out_access r.isLt false
    rw [hmem_t _ (Or.inl (by rw [hacc.1]; have := r.isLt; omega))]
    exact hout r
  have hvalid : ValidMuHat k (muHatOf B) := by
    intro i j hji hik
    unfold muHatOf; rw [dif_pos ⟨hji, hik⟩]
    exact (bareiss_muHat_fits hk8 hdet hgs hred (i := ⟨i, hik⟩) (j := ⟨j, by omega⟩) hji).2.2.2.2.2.2.1
  have happrox : ∀ i j : Fin k, j.val < i.val →
      |(muHatOf B i.val j.val : ℝ) - (2 : ℝ) ^ 24 * mu B i j| ≤ 1 / 2 := by
    intro i j hji
    unfold muHatOf; rw [dif_pos ⟨hji, i.isLt⟩]
    exact (bareiss_muHat_fits hk8 hdet hgs hred hji).2.2.2.2.2.2.2
  refine ⟨t, (((h0.trans h1).trans h2).trans hloop).weaken (by omega), hpc_t,
    hBt, hout_t, hmu_t, hvalid, happrox,
    by rw [hreg_t .x8 (by decide)]; simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs0],
    by rw [hreg_t .x9 (by decide)]; simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs1],
    by rw [hreg_t .x18 (by decide)]; simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs2],
    by rw [hreg_t .x19 (by decide)]; simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs3]⟩

end HermiteSVP.LLL.ExactSVP
