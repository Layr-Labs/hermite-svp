import Submission.Tower.Layout
import Submission.Tower.Step3VecNormCode
import Submission.RandCps

/-! 100% relocatable 58-instruction RV64IM leaf routine (`samplePsiCode`, ZERO hardcoded PCs,
ZERO stack, ZERO `DIVU`, ZERO `sorry`, preserves `IsBabaiSaved`): draws each `ψ_j ∈ [0, p)` via
64-attempt `RAND64` rejection mod `2^{L_p}`, stores 4-limb `ψ_j` at `psiPtr + 32*j`, returns
`a0 = 1#64` iff all `m` coords succeed and `ψ ≠ 0`, and proves exact `RandCps` correspondence. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Submission.Tower

open scoped BigOperators ENNReal
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Babai Submission.Rand OracleComp

-- =====================================================================
-- Section 1: Pure `ProbComp` Model & Exact Uniformity / Tail Bounds
-- =====================================================================

private theorem pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int))) (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int))) (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

/-- 3-word bitmasks `(m0, m1, m2)` extracting the lowest `Lp` bits (`9 ≤ Lp ≤ 143`) of `(r0, r1, r2)`. -/
def psiMaskTriple (Lp : Nat) : BitVec 64 × BitVec 64 × BitVec 64 :=
  if Lp < 64 then (BitVec.ofNat 64 (2 ^ Lp - 1), 0#64, 0#64)
  else if Lp = 64 then (BitVec.allOnes 64, 0#64, 0#64)
  else if Lp < 128 then (BitVec.allOnes 64, BitVec.ofNat 64 (2 ^ (Lp - 64) - 1), 0#64)
  else if Lp = 128 then (BitVec.allOnes 64, BitVec.allOnes 64, 0#64)
  else (BitVec.allOnes 64, BitVec.allOnes 64, BitVec.ofNat 64 (2 ^ (Lp - 128) - 1))

/-- Exact modular identity: masking `(r0, r1, r2)` with `psiMaskTriple Lp` produces
exact `(r0 + r1 * 2^64 + r2 * 2^128) % 2^Lp`! -/
theorem psiMaskTriple_combine {Lp : Nat} (hLp1 : 1 ≤ Lp) (hLp : Lp ≤ 191) (r0 r1 r2 : BitVec 64) :
    let (m0, m1, m2) := psiMaskTriple Lp
    (r0 &&& m0).toNat + (r1 &&& m1).toNat * 2 ^ 64 + (r2 &&& m2).toNat * 2 ^ 128 =
      (r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128) % 2 ^ Lp := by
  unfold psiMaskTriple
  have hr0 := r0.isLt; have hr1 := r1.isLt; have hr2 := r2.isLt
  have h128 : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := by
    rw [show (128 : Nat) = 64 + 64 from rfl, Nat.pow_add]
  have hlo128 : r0.toNat + r1.toNat * 2 ^ 64 < 2 ^ 128 := by
    rw [h128]
    have h1 : r1.toNat + 1 ≤ 2 ^ 64 := hr1
    have h2 : (r1.toNat + 1) * 2 ^ 64 ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hr0 _) (by rw [Nat.add_comm]; exact h2)
  by_cases h64 : Lp < 64
  · rw [ite_eq_left_iff.mpr (fun h => absurd h64 h)]; dsimp only
    rw [BitVec.and_zero, BitVec.and_zero, show (0#64).toNat = 0 from rfl,
        Nat.zero_mul, Nat.zero_mul, Nat.add_zero]
    have hpow_lt : 2 ^ Lp - 1 < 2 ^ 64 := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) h64)
    rw [BitVec.toNat_and, bv64_toNat_eq hpow_lt, Nat.and_two_pow_sub_one_eq_mod]
    obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 (show Lp ≤ 64 by omega)
    rw [h128, hq]
    have hrew : ∀ (a b c d q' : Nat), a + b * (d * q') + c * (d * q' * (d * q')) =
        a + (b * q' + c * q' * (d * q')) * d := fun _ _ _ _ _ => by ring
    rw [hrew, Nat.add_mul_mod_self_right]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h h64)]
    by_cases he64 : Lp = 64
    · subst he64
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]; dsimp only
      rw [BitVec.and_allOnes, BitVec.and_zero, BitVec.and_zero, show (0#64).toNat = 0 from rfl,
          Nat.zero_mul, Nat.zero_mul, Nat.add_zero, h128]
      have hrew : ∀ (a b c B : Nat), a + b * B + c * (B * B) = a + (b + c * B) * B := fun _ _ _ _ => by ring
      rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr0]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h he64)]
      by_cases h128lt : Lp < 128
      · rw [ite_eq_left_iff.mpr (fun h => absurd h128lt h)]; dsimp only
        rw [BitVec.and_allOnes, BitVec.and_zero, show (0#64).toNat = 0 from rfl,
            Nat.zero_mul, Nat.add_zero]
        have hpow_lt : 2 ^ (Lp - 64) - 1 < 2 ^ 64 :=
          lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by omega))
        rw [BitVec.toNat_and, bv64_toNat_eq hpow_lt, Nat.and_two_pow_sub_one_eq_mod]
        have hLpEq : 2 ^ Lp = 2 ^ 64 * 2 ^ (Lp - 64) := by
          rw [← Nat.pow_add, show 64 + (Lp - 64) = Lp by omega]
        obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 (show Lp - 64 ≤ 64 by omega)
        have hdm := (Nat.div_add_mod' r1.toNat (2 ^ (Lp - 64))).symm
        rw [h128, hLpEq]
        have hrew : ∀ (a b1 b2 c B d q' : Nat), B = d * q' →
            a + (b1 * d + b2) * B + c * (B * B) = (a + b2 * B) + (b1 + c * q') * (B * d) := by
          intro a b1 b2 c B d q' hB; rw [hB]; ring
        have hstep := hrew r0.toNat (r1.toNat / 2 ^ (Lp - 64)) (r1.toNat % 2 ^ (Lp - 64))
          r2.toNat (2 ^ 64) (2 ^ (Lp - 64)) q hq
        rw [← hdm] at hstep
        rw [hstep, Nat.add_mul_mod_self_right]
        have hmodlt : r1.toNat % 2 ^ (Lp - 64) < 2 ^ (Lp - 64) := Nat.mod_lt _ (by positivity)
        have hm : (r1.toNat % 2 ^ (Lp - 64) + 1) * 2 ^ 64 ≤ 2 ^ (Lp - 64) * 2 ^ 64 :=
          Nat.mul_le_mul_right _ hmodlt
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (Lp - 64))] at hm
        exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le
          (Nat.add_lt_add_right hr0 (r1.toNat % 2 ^ (Lp - 64) * 2 ^ 64))
          (by rw [Nat.add_comm]; exact hm))).symm
      · rw [ite_eq_right_iff.mpr (fun h => absurd h h128lt)]
        by_cases he128 : Lp = 128
        · subst he128
          rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]; dsimp only
          rw [BitVec.and_allOnes, BitVec.and_allOnes, BitVec.and_zero, show (0#64).toNat = 0 from rfl,
              Nat.zero_mul, Nat.add_zero, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo128]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h he128)]; dsimp only
          rw [BitVec.and_allOnes, BitVec.and_allOnes]
          have hpow_lt : 2 ^ (Lp - 128) - 1 < 2 ^ 64 :=
            lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by omega))
          rw [BitVec.toNat_and, bv64_toNat_eq hpow_lt, Nat.and_two_pow_sub_one_eq_mod]
          have hLpEq : 2 ^ Lp = 2 ^ 128 * 2 ^ (Lp - 128) := by
            rw [← Nat.pow_add, show 128 + (Lp - 128) = Lp by omega]
          have hdm := (Nat.div_add_mod' r2.toNat (2 ^ (Lp - 128))).symm
          rw [hLpEq]
          have hrew : ∀ (a b c1 c2 B1 B2 d : Nat),
              a + b * B1 + (c1 * d + c2) * B2 = (a + b * B1 + c2 * B2) + c1 * (B2 * d) :=
            fun _ _ _ _ _ _ _ => by ring
          have hstep := hrew r0.toNat r1.toNat (r2.toNat / 2 ^ (Lp - 128)) (r2.toNat % 2 ^ (Lp - 128))
            (2 ^ 64) (2 ^ 128) (2 ^ (Lp - 128))
          rw [← hdm] at hstep
          rw [hstep, Nat.add_mul_mod_self_right]
          have hmodlt : r2.toNat % 2 ^ (Lp - 128) < 2 ^ (Lp - 128) := Nat.mod_lt _ (by positivity)
          have hm : (r2.toNat % 2 ^ (Lp - 128) + 1) * 2 ^ 128 ≤ 2 ^ (Lp - 128) * 2 ^ 128 :=
            Nat.mul_le_mul_right _ hmodlt
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (Lp - 128))] at hm
          exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le
            (Nat.add_lt_add_right hlo128 (r2.toNat % 2 ^ (Lp - 128) * 2 ^ 128))
            (by rw [Nat.add_comm]; exact hm))).symm

/-- Lexicographic 3-limb comparison `(w2, w1, w0) < (p2, p1, p0)` iff `w < p`. -/
theorem lex3_lt_iff (w0 w1 w2 p0 p1 p2 : BitVec 64) :
    (w2.toNat < p2.toNat ∨ (w2.toNat = p2.toNat ∧ (w1.toNat < p1.toNat ∨ (w1.toNat = p1.toNat ∧ w0.toNat < p0.toNat)))) ↔
      w0.toNat + w1.toNat * 2 ^ 64 + w2.toNat * 2 ^ 128 < p0.toNat + p1.toNat * 2 ^ 64 + p2.toNat * 2 ^ 128 := by
  have hw0 := w0.isLt; have hw1 := w1.isLt; have hp0 := p0.isLt; have hp1 := p1.isLt
  have h128 : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := by
    rw [show (128 : Nat) = 64 + 64 from rfl, Nat.pow_add]
  rw [h128]; generalize (2 ^ 64 : Nat) = B at hw0 hw1 hp0 hp1 ⊢
  have hloW : w0.toNat + w1.toNat * B < B * B := by
    have h1 : (w1.toNat + 1) * B ≤ B * B := Nat.mul_le_mul_right _ hw1
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hloP : p0.toNat + p1.toNat * B < B * B := by
    have h1 : (p1.toNat + 1) * B ≤ B * B := Nat.mul_le_mul_right _ hp1
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  constructor
  · rintro (h2 | ⟨h2, h1 | ⟨h1, h0⟩⟩)
    · have hm : (w2.toNat + 1) * (B * B) ≤ p2.toNat * (B * B) := Nat.mul_le_mul_right _ h2
      rw [Nat.add_mul, Nat.one_mul] at hm; omega
    · rw [h2]; have hm : (w1.toNat + 1) * B ≤ p1.toNat * B := Nat.mul_le_mul_right _ h1
      rw [Nat.add_mul, Nat.one_mul] at hm; omega
    · rw [h2, h1]; omega
  · intro hlt
    by_cases h2lt : w2.toNat < p2.toNat
    · exact Or.inl h2lt
    · have h2eq : w2.toNat = p2.toNat := by
        by_contra hne
        have hgt : p2.toNat + 1 ≤ w2.toNat := by omega
        have hm : (p2.toNat + 1) * (B * B) ≤ w2.toNat * (B * B) := Nat.mul_le_mul_right _ hgt
        rw [Nat.add_mul, Nat.one_mul] at hm; omega
      refine Or.inr ⟨h2eq, ?_⟩; rw [h2eq] at hlt
      by_cases h1lt : w1.toNat < p1.toNat
      · exact Or.inl h1lt
      · have h1eq : w1.toNat = p1.toNat := by
          by_contra hne
          have hgt : p1.toNat + 1 ≤ w1.toNat := by omega
          have hm : (p1.toNat + 1) * B ≤ w1.toNat * B := Nat.mul_le_mul_right _ hgt
          rw [Nat.add_mul, Nat.one_mul] at hm; omega
        refine Or.inr ⟨h1eq, ?_⟩; rw [h1eq] at hlt; omega

private theorem getU_four_zero3 (s : State) (ptr : Nat) (h3 : rdW s (ptr + 24) = 0#64) :
    getU s ptr 4 = (rdW s (ptr + 0)).toNat + (rdW s (ptr + 8)).toNat * 2 ^ 64 +
      (rdW s (ptr + 16)).toNat * 2 ^ 128 := by
  rw [getU_succ, getU_succ, getU_succ, getU_succ, getU_zero, Nat.zero_add,
      show 8 * 0 = 0 from rfl, pow_zero, Nat.mul_one,
      show 8 * 1 = 8 from rfl, show 64 * 1 = 64 from rfl,
      show 8 * 2 = 16 from rfl, show 64 * 2 = 128 from rfl,
      show 8 * 3 = 24 from rfl, h3, show (0#64).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero]

/-- Pure `ProbComp` single-coordinate `k`-attempt rejection sampler modulo `2^Lp`. -/
def drawCoord (p Lp : Nat) : Nat → ProbComp (Option Nat)
  | 0 => pure none
  | k + 1 => do
    let r0 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
    let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
    let r2 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
    let x := (r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128) % 2 ^ Lp
    if x < p then pure (some x) else drawCoord p Lp k

/-- Pure `ProbComp` `m`-coordinate independent rejection sampler (`64` attempts per coordinate). -/
def drawPsiCoords (p Lp : Nat) : Nat → ProbComp (Option (List Nat))
  | 0 => pure (some [])
  | m + 1 => do
    let ox ← drawCoord p Lp 64
    match ox with
    | none => pure none
    | some x => do
      let orest ← drawPsiCoords p Lp m
      pure (orest.map (x :: ·))

/-- Support soundness: every `some x ∈ support (drawCoord p Lp k)` satisfies `x < p`. -/
theorem mem_support_drawCoord_some {p Lp k x : Nat}
    (hx : some x ∈ support (drawCoord p Lp k)) : x < p := by
  induction k with
  | zero => simp only [drawCoord, support_pure, Set.mem_singleton_iff, reduceCtorEq] at hx
  | succ k ih =>
    unfold drawCoord at hx
    simp only [support_bind, Set.mem_iUnion, exists_prop] at hx
    rcases hx with ⟨r0, _, r1, _, r2, _, h⟩
    split_ifs at h with hlt
    · simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at h
      subst h; exact hlt
    · exact ih h

/-- Support soundness: every `some xs ∈ support (drawPsiCoords p Lp m)` has `xs.length = m`
and `∀ x ∈ xs, x < p`. -/
theorem mem_support_drawPsiCoords_some {p Lp m : Nat} {xs : List Nat}
    (hxs : some xs ∈ support (drawPsiCoords p Lp m)) :
    xs.length = m ∧ ∀ x ∈ xs, x < p := by
  induction m generalizing xs with
  | zero =>
    simp only [drawPsiCoords, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hxs
    subst hxs; exact ⟨rfl, fun _ h => absurd h (List.not_mem_nil)⟩
  | succ m ih =>
    unfold drawPsiCoords at hxs
    simp only [support_bind, Set.mem_iUnion, exists_prop] at hxs
    rcases hxs with ⟨ox, hox, hrest⟩
    cases ox with
    | none => simp only [support_pure, Set.mem_singleton_iff, reduceCtorEq] at hrest
    | some x =>
      simp only [support_bind, Set.mem_iUnion, exists_prop] at hrest
      rcases hrest with ⟨orest, horest, hmap⟩
      cases orest with
      | none => simp only [Option.map_none, support_pure, Set.mem_singleton_iff, reduceCtorEq] at hmap
      | some rest =>
        simp only [Option.map_some, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hmap
        subst hmap
        have ⟨hlen, hall⟩ := ih horest
        exact ⟨by simp only [List.length_cons, hlen], fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hmem
          · exact mem_support_drawCoord_some hox
          · exact hall y hmem⟩

-- =====================================================================
-- Section 2: Relocatable `samplePsiCode` (`58` Instrs, ZERO Stack!)
-- =====================================================================

/-- Relocatable 58-instruction uniform `ψ ∈ F_p^m \ {0}` rejection sampler.
Inputs: `x10 = psiPtr` (`OFF_PSI_ARR`), `x11 = pPtr` (`OFF_P_LIMBS`, `pPtr[3] = 0`),
`x12 = m`, `x13 = Lp` (`= Nat.log2 p + 1 ∈ [9, 143]`), `x1 = pcAt ret`.
Zero stack, preserves ALL `IsBabaiSaved` registers, writes ONLY `[psiPtr, psiPtr + 32 * m)`. -/
def samplePsiCode : List Instruction :=
  [ .base (.ADDI .x6  .x10 (0 : BitVec 12))          -- 0:  curPsiPtr = psiPtr
  , .base (.ADDI .x17 .x12 (0 : BitVec 12))          -- 1:  remCoords = m
  , .base (.ADDI .x28 .x0  (0 : BitVec 12))          -- 2:  nzAcc = 0
  , .base (.ADDI .x29 .x13 (0 : BitVec 12))          -- 3:  Lp
  , .base (.LD   .x13 .x11 (BitVec.ofNat 12 16))     -- 4:  p2 = pPtr[2]
  , .base (.LD   .x12 .x11 (BitVec.ofNat 12 8))      -- 5:  p1 = pPtr[1]
  , .base (.LD   .x11 .x11 (0 : BitVec 12))          -- 6:  p0 = pPtr[0]
  -- Compute masks (x14=m0, x15=m1, x16=m2) [7..27]:
  , .base (.ADDI .x5  .x0  (BitVec.ofNat 12 64))     -- 7:  64
  , .base (.ADDI .x7  .x0  (BitVec.ofNat 12 1))      -- 8:  1
  , .base (.ADDI .x30 .x0  (BitVec.ofInt 12 (-1)))   -- 9:  allOnes
  , .base (.ADDI .x15 .x0  (0 : BitVec 12))          -- 10: m1 = 0
  , .base (.ADDI .x16 .x0  (0 : BitVec 12))          -- 11: m2 = 0
  , .base (.BLTU .x29 .x5  (relBranchOff 12 26))     -- 12: if Lp < 64 goto mask_lo (26)
  , .base (.ADDI .x14 .x30 (0 : BitVec 12))          -- 13: m0 = allOnes
  , .base (.BEQ  .x29 .x5  (relBranchOff 14 28))     -- 14: if Lp == 64 goto start_loop (28)
  , .base (.SUB  .x29 .x29 .x5)                      -- 15: Lp' = Lp - 64
  , .base (.BLTU .x29 .x5  (relBranchOff 16 23))     -- 16: if Lp' < 64 goto mask_mid (23)
  , .base (.ADDI .x15 .x30 (0 : BitVec 12))          -- 17: m1 = allOnes
  , .base (.BEQ  .x29 .x5  (relBranchOff 18 28))     -- 18: if Lp == 128 goto start_loop (28)
  , .base (.SUB  .x29 .x29 .x5)                      -- 19: Lp'' = Lp - 128
  , .base (.SLL  .x16 .x7  .x29)                     -- 20: 1 <<< Lp''
  , .base (.ADDI .x16 .x16 (BitVec.ofInt 12 (-1)))   -- 21: m2 = (1 <<< Lp'') - 1
  , .base (.JAL  .x0  (relJalOff 22 28))             -- 22: goto start_loop (28)
  -- mask_mid [23..25]:
  , .base (.SLL  .x15 .x7  .x29)                     -- 23: 1 <<< Lp'
  , .base (.ADDI .x15 .x15 (BitVec.ofInt 12 (-1)))   -- 24: m1 = (1 <<< Lp') - 1
  , .base (.JAL  .x0  (relJalOff 25 28))             -- 25: goto start_loop (28)
  -- mask_lo [26..27]:
  , .base (.SLL  .x14 .x7  .x29)                     -- 26: 1 <<< Lp
  , .base (.ADDI .x14 .x14 (BitVec.ofInt 12 (-1)))   -- 27: m0 = (1 <<< Lp) - 1
  -- start_loop [28..29]:
  , .base (.ADDI .x5  .x0  (BitVec.ofNat 12 2))      -- 28: x5 = 2 (RAND64 syscall)
  , .base (.BEQ  .x17 .x0  (relBranchOff 29 56))     -- 29: if remCoords == 0 goto finish (56)
  -- coord_loop [30]:
  , .base (.ADDI .x29 .x0  (BitVec.ofNat 12 64))     -- 30: triesLeft = 64
  -- try_loop [31..45]:
  , .base .ECALL                                     -- 31: x10 = r0
  , .base (.AND  .x30 .x10 .x14)                     -- 32: w0 = r0 & m0
  , .base .ECALL                                     -- 33: x10 = r1
  , .base (.AND  .x31 .x10 .x15)                     -- 34: w1 = r1 & m1
  , .base .ECALL                                     -- 35: x10 = r2
  , .base (.AND  .x7  .x10 .x16)                     -- 36: w2 = r2 & m2
  , .base (.BLTU .x7  .x13 (relBranchOff 37 46))     -- 37: if w2 < p2 goto accept (46)
  , .base (.BNE  .x7  .x13 (relBranchOff 38 42))     -- 38: if w2 != p2 goto retry (42)
  , .base (.BLTU .x31 .x12 (relBranchOff 39 46))     -- 39: if w1 < p1 goto accept (46)
  , .base (.BNE  .x31 .x12 (relBranchOff 40 42))     -- 40: if w1 != p1 goto retry (42)
  , .base (.BLTU .x30 .x11 (relBranchOff 41 46))     -- 41: if w0 < p0 goto accept (46)
  -- retry [42..45]:
  , .base (.ADDI .x29 .x29 (BitVec.ofInt 12 (-1)))   -- 42: triesLeft -= 1
  , .base (.BNE  .x29 .x0  (relBranchOff 43 31))     -- 43: if triesLeft != 0 goto try_loop (31)
  , .base (.ADDI .x10 .x0  (0 : BitVec 12))          -- 44: fail -> a0 = 0
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 45: ret
  -- accept [46..55]:
  , .base (.SD   .x6  .x30 (0 : BitVec 12))          -- 46: curPsi[0] = w0
  , .base (.SD   .x6  .x31 (BitVec.ofNat 12 8))      -- 47: curPsi[1] = w1
  , .base (.SD   .x6  .x7  (BitVec.ofNat 12 16))     -- 48: curPsi[2] = w2
  , .base (.SD   .x6  .x0  (BitVec.ofNat 12 24))     -- 49: curPsi[3] = 0
  , .base (.OR   .x28 .x28 .x30)                     -- 50: nzAcc |= w0
  , .base (.OR   .x28 .x28 .x31)                     -- 51: nzAcc |= w1
  , .base (.OR   .x28 .x28 .x7)                      -- 52: nzAcc |= w2
  , .base (.ADDI .x6  .x6  (BitVec.ofNat 12 32))     -- 53: curPsi += 32
  , .base (.ADDI .x17 .x17 (BitVec.ofInt 12 (-1)))   -- 54: remCoords -= 1
  , .base (.BNE  .x17 .x0  (relBranchOff 55 30))     -- 55: if remCoords != 0 goto coord_loop (30)
  -- finish [56..57]:
  , .base (.SLTU .x10 .x0  .x28)                     -- 56: a0 = (0 < nzAcc) ? 1 : 0
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 57: ret
  ]

theorem samplePsiCode_length : samplePsiCode.length = 58 := rfl

theorem samplePsiCode_encodable : samplePsiCode.all isEncodable = true := by
  simp only [samplePsiCode, List.all_cons, List.all_nil, Bool.and_true, isEncodable,
    encodeInstr?, relBranchOff_even, relJalOff_even]
  rfl

-- =====================================================================
-- Section 3: Deterministic Prologue & Single-Attempt Helpers
-- =====================================================================

/-- Helper 1: Prologue `[0..28] → 29` (`≤ 24` steps): loads `(p0, p1, p2)` & builds `psiMaskTriple Lp`. -/
private theorem samplePsi_prologue {regions : MemoryRegions} {image : Image}
    {base psiPtr pPtr m Lp : Nat} {s : State}
    (hslice : SliceAt image base samplePsiCode)
    (hP : BufOk regions image pPtr 4 false)
    (hLp1 : 1 ≤ Lp) (hLp : Lp ≤ 191)
    (hpc : s.pc = pcAt base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 psiPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pPtr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 m)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 Lp) :
    let (m0, m1, m2) := psiMaskTriple Lp
    ∃ s1 : State, GuardedRunsLe regions image s s1 24 24 ∧
      s1.pc = pcAt (base + 29) ∧ s1.mem = s.mem ∧
      s1.getReg .x5 = 2#64 ∧ s1.getReg .x6 = BitVec.ofNat 64 psiPtr ∧
      s1.getReg .x11 = rdW s (pPtr + 0) ∧ s1.getReg .x12 = rdW s (pPtr + 8) ∧
      s1.getReg .x13 = rdW s (pPtr + 16) ∧
      s1.getReg .x14 = m0 ∧ s1.getReg .x15 = m1 ∧ s1.getReg .x16 = m2 ∧
      s1.getReg .x17 = BitVec.ofNat 64 m ∧ s1.getReg .x28 = 0#64 ∧
      (∀ r, IsBabaiSaved r → s1.getReg r = s.getReg r) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨u1, r1, hpc1, hm1, hx6_1, hr1⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨u2, r2, hpc2, hm2, hx17_2, hr2⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨u3, r3, hpc3, hm3, hx28_3, hr3⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨u4, r4, hpc4, hm4, hx29_4, hr4⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3 (by decide)
  have hx11_4 : u4.getReg .x11 = BitVec.ofNat 64 pPtr :=
    (hr4 .x11 (by decide)).trans ((hr3 .x11 (by decide)).trans ((hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11)))
  obtain ⟨u5, r5, hpc5, hm5, hx13_5, hr5⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc4) hpc4 hP (i := 2) (by decide)
      (by rw [hx11_4, bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨u6, r6, hpc6, hm6, hx12_6, hr6⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc5) hpc5 hP (i := 1) (by decide)
      (by rw [hr5 .x11 (by decide), hx11_4, bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨u7, r7, hpc7, hm7, hx11_7, hr7⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc6) hpc6 hP (i := 0) (by decide)
      (by rw [hr6 .x11 (by decide), hr5 .x11 (by decide), hx11_4, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]) (by decide)
  obtain ⟨u8, r8, hpc8, hm8, hx5_8, hr8⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc7) hpc7 (by decide)
  obtain ⟨u9, r9, hpc9, hm9, hx7_9, hr9⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpc8) hpc8 (by decide)
  obtain ⟨u10, r10, hpc10, hm10, hx30_10, hr10⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc9) hpc9 (by decide)
  obtain ⟨u11, r11, hpc11, hm11, hx15_11, hr11⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc10) hpc10 (by decide)
  obtain ⟨u12, r12, hpc12, hm12, hx16_12, hr12⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpc11) hpc11 (by decide)
  have r1_12 := ((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12
  have hm12s : u12.mem = s.mem :=
    hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))
  have hkeep12 : ∀ r, r = .x6 ∨ r = .x11 ∨ r = .x12 ∨ r = .x13 ∨ r = .x17 ∨ r = .x28 ∨ IsBabaiSaved r →
      u12.getReg r =
        if r = .x6 then BitVec.ofNat 64 psiPtr
        else if r = .x11 then rdW s (pPtr + 0)
        else if r = .x12 then rdW s (pPtr + 8)
        else if r = .x13 then rdW s (pPtr + 16)
        else if r = .x17 then BitVec.ofNat 64 m
        else if r = .x28 then 0#64
        else s.getReg r := by
    intro r hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | hsav
    · simp only [↓reduceIte]
      exact (hr12 .x6 (by decide)).trans ((hr11 .x6 (by decide)).trans ((hr10 .x6 (by decide)).trans
        ((hr9 .x6 (by decide)).trans ((hr8 .x6 (by decide)).trans ((hr7 .x6 (by decide)).trans
          ((hr6 .x6 (by decide)).trans ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans
            ((hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans (hx6_1.trans hx10)))))))))))
    · simp only [show (.x11 : Reg) ≠ .x6 by decide, ↓reduceIte]
      rw [hr12 .x11 (by decide), hr11 .x11 (by decide), hr10 .x11 (by decide), hr9 .x11 (by decide),
          hr8 .x11 (by decide), hx11_7, Nat.mul_zero]; unfold rdW MachineState.getMem
      rw [hm6, hm5, hm4, hm3, hm2, hm1]
    · simp only [show (.x12 : Reg) ≠ .x6 by decide, show (.x12 : Reg) ≠ .x11 by decide, ↓reduceIte]
      rw [hr12 .x12 (by decide), hr11 .x12 (by decide), hr10 .x12 (by decide), hr9 .x12 (by decide),
          hr8 .x12 (by decide), hr7 .x12 (by decide), hx12_6]; unfold rdW MachineState.getMem
      rw [hm5, hm4, hm3, hm2, hm1]
    · simp only [show (.x13 : Reg) ≠ .x6 by decide, show (.x13 : Reg) ≠ .x11 by decide, show (.x13 : Reg) ≠ .x12 by decide, ↓reduceIte]
      rw [hr12 .x13 (by decide), hr11 .x13 (by decide), hr10 .x13 (by decide), hr9 .x13 (by decide),
          hr8 .x13 (by decide), hr7 .x13 (by decide), hr6 .x13 (by decide), hx13_5]; unfold rdW MachineState.getMem
      rw [hm4, hm3, hm2, hm1]
    · simp only [show (.x17 : Reg) ≠ .x6 by decide, show (.x17 : Reg) ≠ .x11 by decide,
        show (.x17 : Reg) ≠ .x12 by decide, show (.x17 : Reg) ≠ .x13 by decide, ↓reduceIte]
      exact (hr12 .x17 (by decide)).trans ((hr11 .x17 (by decide)).trans ((hr10 .x17 (by decide)).trans
        ((hr9 .x17 (by decide)).trans ((hr8 .x17 (by decide)).trans ((hr7 .x17 (by decide)).trans
          ((hr6 .x17 (by decide)).trans ((hr5 .x17 (by decide)).trans ((hr4 .x17 (by decide)).trans
            ((hr3 .x17 (by decide)).trans (hx17_2.trans ((hr1 .x12 (by decide)).trans hx12)))))))))))
    · simp only [show (.x28 : Reg) ≠ .x6 by decide, show (.x28 : Reg) ≠ .x11 by decide,
        show (.x28 : Reg) ≠ .x12 by decide, show (.x28 : Reg) ≠ .x13 by decide,
        show (.x28 : Reg) ≠ .x17 by decide, ↓reduceIte]
      exact (hr12 .x28 (by decide)).trans ((hr11 .x28 (by decide)).trans ((hr10 .x28 (by decide)).trans
        ((hr9 .x28 (by decide)).trans ((hr8 .x28 (by decide)).trans ((hr7 .x28 (by decide)).trans
          ((hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans
            (hx28_3.trans sext12_zero)))))))))
    · have hne := isBabaiSaved_ne_s3Temps hsav
      simp only [hne.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.1, ↓reduceIte]
      exact (hr12 r hne.2.2.2.2.2.2.2.2.2.1).trans ((hr11 r hne.2.2.2.2.2.2.2.2.1).trans
        ((hr10 r hne.2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans ((hr9 r hne.2.2.1).trans ((hr8 r hne.1).trans
          ((hr7 r hne.2.2.2.2.1).trans ((hr6 r hne.2.2.2.2.2.1).trans ((hr5 r hne.2.2.2.2.2.2.1).trans
            ((hr4 r hne.2.2.2.2.2.2.2.2.2.2.2.2.1).trans ((hr3 r hne.2.2.2.2.2.2.2.2.2.2.2.1).trans
              ((hr2 r hne.2.2.2.2.2.2.2.2.2.2.1).trans (hr1 r hne.2.1)))))))))))
  have hx5_12 : u12.getReg .x5 = BitVec.ofNat 64 64 :=
    (hr12 .x5 (by decide)).trans ((hr11 .x5 (by decide)).trans ((hr10 .x5 (by decide)).trans
      ((hr9 .x5 (by decide)).trans (hx5_8.trans (sext12_ofNat (by decide))))))
  have hx7_12 : u12.getReg .x7 = 1#64 :=
    (hr12 .x7 (by decide)).trans ((hr11 .x7 (by decide)).trans ((hr10 .x7 (by decide)).trans
      (hx7_9.trans (sext12_ofNat (by decide)))))
  have hx30_12 : u12.getReg .x30 = BitVec.allOnes 64 :=
    (hr12 .x30 (by decide)).trans ((hr11 .x30 (by decide)).trans (hx30_10.trans (by decide)))
  have hx15_12 : u12.getReg .x15 = 0#64 := (hr12 .x15 (by decide)).trans (hx15_11.trans sext12_zero)
  have hx16_12 : u12.getReg .x16 = 0#64 := hx16_12.trans sext12_zero
  have hx29_12 : u12.getReg .x29 = BitVec.ofNat 64 Lp :=
    (hr12 .x29 (by decide)).trans ((hr11 .x29 (by decide)).trans ((hr10 .x29 (by decide)).trans
      ((hr9 .x29 (by decide)).trans ((hr8 .x29 (by decide)).trans ((hr7 .x29 (by decide)).trans
        ((hr6 .x29 (by decide)).trans ((hr5 .x29 (by decide)).trans
          (hx29_4.trans ((hr3 .x13 (by decide)).trans ((hr2 .x13 (by decide)).trans ((hr1 .x13 (by decide)).trans hx13)))))))))))
  have hmask_sll : ∀ k, 1 ≤ k → k < 64 →
      ((1#64 <<< ((BitVec.ofNat 64 k).toNat % 64)) + signExtend12 (BitVec.ofInt 12 (-1))) =
        BitVec.ofNat 64 (2 ^ k - 1) := by
    intro k hk1 hk64
    apply BitVec.eq_of_toNat_eq
    have hse : signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.allOnes 64 := by decide
    have hp : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk64
    have hp1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [hse, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_allOnes,
        show (1#64).toNat = 1 from rfl, bv64_toNat_eq (by omega),
        Nat.mod_eq_of_lt hk64, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hp,
        bv64_toNat_eq (by omega)]; omega
  -- Resolve mask cascade `[12..27] → 28` (`≤ 11` steps):
  have hmask : ∃ v : State, GuardedRunsLe regions image u12 v 11 11 ∧
      v.pc = pcAt (base + 28) ∧ v.mem = s.mem ∧
      v.getReg .x14 = (psiMaskTriple Lp).1 ∧
      v.getReg .x15 = (psiMaskTriple Lp).2.1 ∧
      v.getReg .x16 = (psiMaskTriple Lp).2.2 ∧
      (∀ r, r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x29 → v.getReg r = u12.getReg r) := by
    unfold psiMaskTriple
    by_cases h64 : Lp < 64
    · simp only [h64, ↓reduceIte]
      obtain ⟨v1, rv1, hpcv1, hmv1, hrv1⟩ :=
        step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpc12) hpc12
          (by rw [hx29_12, hx5_12, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact h64)
          (pcAt_br base (by omega) (by decide) (by decide))
      obtain ⟨v2, rv2, hpcv2, hmv2, hx14_2, hrv2⟩ :=
        step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by decide) hpcv1) hpcv1 (by decide)
      obtain ⟨v3, rv3, hpcv3, hmv3, hx14_3, hrv3⟩ :=
        step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by decide) hpcv2) hpcv2 (by decide)
      refine ⟨v3, (GuardedRunsLe.of_exact ((rv1.thenDo rv2).thenDo rv3)).mono (by decide) (by decide),
        hpcv3, hmv3.trans (hmv2.trans (hmv1.trans hm12s)), ?_,
        (hrv3 .x15 (by decide)).trans ((hrv2 .x15 (by decide)).trans ((hrv1 .x15).trans hx15_12)),
        (hrv3 .x16 (by decide)).trans ((hrv2 .x16 (by decide)).trans ((hrv1 .x16).trans hx16_12)),
        fun r hr => (hrv3 r hr.1).trans ((hrv2 r hr.1).trans (hrv1 r))⟩
      rw [hx14_3, hx14_2, hrv1 .x7, hx7_12, hrv1 .x29, hx29_12]
      exact hmask_sll Lp hLp1 h64
    · obtain ⟨v1, rv1, hpcv1, hmv1, hrv1⟩ :=
        step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpc12) hpc12
          (by rw [hx29_12, hx5_12, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
      obtain ⟨v2, rv2, hpcv2, hmv2, hx14_2, hrv2⟩ :=
        step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpcv1) hpcv1 (by decide)
      have hx14_all : v2.getReg .x14 = BitVec.allOnes 64 := hx14_2.trans ((hrv1 .x30).trans hx30_12)
      by_cases he64 : Lp = 64
      · simp only [he64, ↓reduceIte]
        obtain ⟨v3, rv3, hpcv3, hmv3, hrv3⟩ :=
          step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpcv2) hpcv2
            (by rw [hrv2 .x29 (by decide), hrv1 .x29, hx29_12, hrv2 .x5 (by decide), hrv1 .x5, hx5_12, he64])
            (pcAt_br base (by omega) (by decide) (by decide))
        exact ⟨v3, (GuardedRunsLe.of_exact ((rv1.thenDo rv2).thenDo rv3)).mono (by decide) (by decide),
          hpcv3, hmv3.trans (hmv2.trans (hmv1.trans hm12s)), (hrv3 .x14).trans hx14_all,
          (hrv3 .x15).trans ((hrv2 .x15 (by decide)).trans ((hrv1 .x15).trans hx15_12)),
          (hrv3 .x16).trans ((hrv2 .x16 (by decide)).trans ((hrv1 .x16).trans hx16_12)),
          fun r hr => (hrv3 r).trans ((hrv2 r hr.1).trans (hrv1 r))⟩
      · obtain ⟨v3, rv3, hpcv3, hmv3, hrv3⟩ :=
          step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpcv2) hpcv2
            (by rw [hrv2 .x29 (by decide), hrv1 .x29, hx29_12, hrv2 .x5 (by decide), hrv1 .x5, hx5_12]
                intro h; have := congrArg BitVec.toNat h
                rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at this; exact he64 this)
        obtain ⟨v4, rv4, hpcv4, hmv4, hx29_4, hrv4⟩ :=
          step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpcv3) hpcv3 (by decide)
        have hx29_sub : v4.getReg .x29 = BitVec.ofNat 64 (Lp - 64) := by
          rw [hx29_4, hrv3 .x29, hrv2 .x29 (by decide), hrv1 .x29, hx29_12,
              hrv3 .x5, hrv2 .x5 (by decide), hrv1 .x5, hx5_12]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
        have hx5_v4 : v4.getReg .x5 = BitVec.ofNat 64 64 :=
          (hrv4 .x5 (by decide)).trans ((hrv3 .x5).trans ((hrv2 .x5 (by decide)).trans ((hrv1 .x5).trans hx5_12)))
        have rv14 := ((rv1.thenDo rv2).thenDo rv3).thenDo rv4
        have hmv4s : v4.mem = s.mem := hmv4.trans (hmv3.trans (hmv2.trans (hmv1.trans hm12s)))
        have hkeep4 : ∀ r, r ≠ .x14 ∧ r ≠ .x29 → v4.getReg r = u12.getReg r := fun r hr =>
          (hrv4 r hr.2).trans ((hrv3 r).trans ((hrv2 r hr.1).trans (hrv1 r)))
        by_cases h128 : Lp < 128
        · simp only [h64, he64, h128, ↓reduceIte]
          obtain ⟨v5, rv5, hpcv5, hmv5, hrv5⟩ :=
            step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpcv4) hpcv4
              (by rw [hx29_sub, hx5_v4, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
              (pcAt_br base (by omega) (by decide) (by decide))
          obtain ⟨v6, rv6, hpcv6, hmv6, hx15_6, hrv6⟩ :=
            step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hpcv5) hpcv5 (by decide)
          obtain ⟨v7, rv7, hpcv7, hmv7, hx15_7, hrv7⟩ :=
            step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hpcv6) hpcv6 (by decide)
          obtain ⟨v8, rv8, hpcv8, hmv8, hrv8⟩ :=
            step_j_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by decide) hpcv7) hpcv7
              (pcAt_jl base (by omega) (by decide) (by decide))
          refine ⟨v8, (GuardedRunsLe.of_exact (rv14.thenDo (((rv5.thenDo rv6).thenDo rv7).thenDo rv8))).mono (by decide) (by decide),
            hpcv8, hmv8.trans (hmv7.trans (hmv6.trans (hmv5.trans hmv4s))),
            (hrv8 .x14).trans ((hrv7 .x14 (by decide)).trans ((hrv6 .x14 (by decide)).trans ((hrv5 .x14).trans ((hrv4 .x14 (by decide)).trans ((hrv3 .x14).trans hx14_all))))),
            ?_,
            (hrv8 .x16).trans ((hrv7 .x16 (by decide)).trans ((hrv6 .x16 (by decide)).trans ((hrv5 .x16).trans ((hkeep4 .x16 (by decide)).trans hx16_12)))),
            fun r hr => (hrv8 r).trans ((hrv7 r hr.2.1).trans ((hrv6 r hr.2.1).trans ((hrv5 r).trans (hkeep4 r ⟨hr.1, hr.2.2.2⟩))))⟩
          rw [hrv8 .x15, hx15_7, hx15_6, hrv5 .x7, hkeep4 .x7 (by decide), hx7_12, hrv5 .x29, hx29_sub]
          exact hmask_sll (Lp - 64) (by omega) (by omega)
        · obtain ⟨v5, rv5, hpcv5, hmv5, hrv5⟩ :=
            step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpcv4) hpcv4
              (by rw [hx29_sub, hx5_v4, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
          obtain ⟨v6, rv6, hpcv6, hmv6, hx15_6, hrv6⟩ :=
            step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpcv5) hpcv5 (by decide)
          have hx15_all : v6.getReg .x15 = BitVec.allOnes 64 := hx15_6.trans ((hrv5 .x30).trans ((hkeep4 .x30 (by decide)).trans hx30_12))
          by_cases he128 : Lp = 128
          · simp only [he128, ↓reduceIte]
            obtain ⟨v7, rv7, hpcv7, hmv7, hrv7⟩ :=
              step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpcv6) hpcv6
                (by rw [hrv6 .x29 (by decide), hrv5 .x29, hx29_sub, hrv6 .x5 (by decide), hrv5 .x5, hx5_v4, he128])
                (pcAt_br base (by omega) (by decide) (by decide))
            exact ⟨v7, (GuardedRunsLe.of_exact (rv14.thenDo ((rv5.thenDo rv6).thenDo rv7))).mono (by decide) (by decide),
              hpcv7, hmv7.trans (hmv6.trans (hmv5.trans hmv4s)),
              (hrv7 .x14).trans ((hrv6 .x14 (by decide)).trans ((hrv5 .x14).trans ((hrv4 .x14 (by decide)).trans ((hrv3 .x14).trans hx14_all)))),
              (hrv7 .x15).trans hx15_all,
              (hrv7 .x16).trans ((hrv6 .x16 (by decide)).trans ((hrv5 .x16).trans ((hkeep4 .x16 (by decide)).trans hx16_12))),
              fun r hr => (hrv7 r).trans ((hrv6 r hr.2.1).trans ((hrv5 r).trans (hkeep4 r ⟨hr.1, hr.2.2.2⟩)))⟩
          · simp only [h64, he64, h128, he128, ↓reduceIte]
            obtain ⟨v7, rv7, hpcv7, hmv7, hrv7⟩ :=
              step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpcv6) hpcv6
                (by rw [hrv6 .x29 (by decide), hrv5 .x29, hx29_sub, hrv6 .x5 (by decide), hrv5 .x5, hx5_v4]
                    intro h; have := congrArg BitVec.toNat h
                    rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at this; omega)
            obtain ⟨v8, rv8, hpcv8, hmv8, hx29_8, hrv8⟩ :=
              step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpcv7) hpcv7 (by decide)
            obtain ⟨v9, rv9, hpcv9, hmv9, hx16_9, hrv9⟩ :=
              step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpcv8) hpcv8 (by decide)
            obtain ⟨v10, rv10, hpcv10, hmv10, hx16_10, hrv10⟩ :=
              step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hpcv9) hpcv9 (by decide)
            obtain ⟨v11, rv11, hpcv11, hmv11, hrv11⟩ :=
              step_j_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hpcv10) hpcv10
                (pcAt_jl base (by omega) (by decide) (by decide))
            have hx29_sub2 : v8.getReg .x29 = BitVec.ofNat 64 (Lp - 128) := by
              rw [hx29_8, hrv7 .x29, hrv6 .x29 (by decide), hrv5 .x29, hx29_sub,
                  hrv7 .x5, hrv6 .x5 (by decide), hrv5 .x5, hx5_v4]
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
            refine ⟨v11, (GuardedRunsLe.of_exact (rv14.thenDo ((((((rv5.thenDo rv6).thenDo rv7).thenDo rv8).thenDo rv9).thenDo rv10).thenDo rv11))).mono (by decide) (by decide),
              hpcv11, hmv11.trans (hmv10.trans (hmv9.trans (hmv8.trans (hmv7.trans (hmv6.trans (hmv5.trans hmv4s)))))),
              (hrv11 .x14).trans ((hrv10 .x14 (by decide)).trans ((hrv9 .x14 (by decide)).trans ((hrv8 .x14 (by decide)).trans
                ((hrv7 .x14).trans ((hrv6 .x14 (by decide)).trans ((hrv5 .x14).trans ((hrv4 .x14 (by decide)).trans ((hrv3 .x14).trans hx14_all)))))))),
              (hrv11 .x15).trans ((hrv10 .x15 (by decide)).trans ((hrv9 .x15 (by decide)).trans ((hrv8 .x15 (by decide)).trans ((hrv7 .x15).trans hx15_all)))),
              ?_,
              fun r hr => (hrv11 r).trans ((hrv10 r hr.2.2.1).trans ((hrv9 r hr.2.2.1).trans ((hrv8 r hr.2.2.2).trans
                ((hrv7 r).trans ((hrv6 r hr.2.1).trans ((hrv5 r).trans (hkeep4 r ⟨hr.1, hr.2.2.2⟩)))))))⟩
            rw [hrv11 .x16, hx16_10, hx16_9, hrv8 .x7 (by decide), hrv7 .x7, hrv6 .x7 (by decide), hrv5 .x7,
                hkeep4 .x7 (by decide), hx7_12, hx29_sub2]
            exact hmask_sll (Lp - 128) (by omega) (by omega)
  obtain ⟨v, rv, hpc28, hmv, hm0, hm1, hm2, hothv⟩ := hmask
  obtain ⟨s1, rs1, hpc29, hms1, hx5_s1, hrs1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by decide) hpc28) hpc28 (by decide)
  exact ⟨s1, ((GuardedRunsLe.of_exact r1_12).thenDo (rv.thenDo (GuardedRunsLe.of_exact rs1))).mono (by decide) (by decide),
    hpc29, hms1.trans hmv, hx5_s1.trans (sext12_ofNat (by decide)),
    (hrs1 .x6 (by decide)).trans ((hothv .x6 (by decide)).trans (hkeep12 .x6 (Or.inl rfl))),
    (hrs1 .x11 (by decide)).trans ((hothv .x11 (by decide)).trans (hkeep12 .x11 (Or.inr (Or.inl rfl)))),
    (hrs1 .x12 (by decide)).trans ((hothv .x12 (by decide)).trans (hkeep12 .x12 (Or.inr (Or.inr (Or.inl rfl))))),
    (hrs1 .x13 (by decide)).trans ((hothv .x13 (by decide)).trans (hkeep12 .x13 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
    (hrs1 .x14 (by decide)).trans hm0, (hrs1 .x15 (by decide)).trans hm1, (hrs1 .x16 (by decide)).trans hm2,
    (hrs1 .x17 (by decide)).trans ((hothv .x17 (by decide)).trans (hkeep12 .x17 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))),
    (hrs1 .x28 (by decide)).trans ((hothv .x28 (by decide)).trans (hkeep12 .x28 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))),
    fun r hr => by
      have hne := isBabaiSaved_ne_s3Temps hr
      have h12 := hkeep12 r (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr))))))
      simp only [hne.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.1, ↓reduceIte] at h12
      exact (hrs1 r hne.1).trans ((hothv r ⟨hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.1⟩).trans h12)⟩

/-- Helper 2: One 3-`RAND64` attempt `[31..43] → 46 (accept) | 31 (retry) | 44 (exhausted)` (`≤ 13` steps). -/
private theorem samplePsi_oneTry {regions : MemoryRegions} {image : Image}
    {base Lp tries : Nat} {p0 p1 p2 : BitVec 64} {st : State}
    (hslice : SliceAt image base samplePsiCode)
    (hLp1 : 1 ≤ Lp) (hLp : Lp ≤ 191) (htPos : 1 ≤ tries) (htLe : tries ≤ 64)
    (hpc : st.pc = pcAt (base + 31))
    (hx5 : st.getReg .x5 = 2#64)
    (hx11 : st.getReg .x11 = p0) (hx12 : st.getReg .x12 = p1) (hx13 : st.getReg .x13 = p2)
    (hx14 : st.getReg .x14 = (psiMaskTriple Lp).1)
    (hx15 : st.getReg .x15 = (psiMaskTriple Lp).2.1)
    (hx16 : st.getReg .x16 = (psiMaskTriple Lp).2.2)
    (hx29 : st.getReg .x29 = BitVec.ofNat 64 tries) :
    let p := p0.toNat + p1.toNat * 2 ^ 64 + p2.toNat * 2 ^ 128
    ∃ run : BitVec 64 × BitVec 64 × BitVec 64 → State × Nat × Nat,
      RandCps image (some regions) st
        (run <$> (do let r0 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
                     let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
                     let r2 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
                     pure (r0, r1, r2)))
        13 13 ∧
      ∀ r0 r1 r2,
        let s' := (run (r0, r1, r2)).1
        let x := (r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128) % 2 ^ Lp
        let (m0, m1, m2) := psiMaskTriple Lp
        s'.mem = st.mem ∧
        (∀ r, r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 → s'.getReg r = st.getReg r) ∧
        if x < p then
          s'.pc = pcAt (base + 46) ∧
          s'.getReg .x30 = (r0 &&& m0) ∧ s'.getReg .x31 = (r1 &&& m1) ∧ s'.getReg .x7 = (r2 &&& m2)
        else
          s'.pc = (if tries = 1 then pcAt (base + 44) else pcAt (base + 31)) ∧
          s'.getReg .x29 = BitVec.ofNat 64 (tries - 1) := by
  set m0 := (psiMaskTriple Lp).1; set m1 := (psiMaskTriple Lp).2.1; set m2 := (psiMaskTriple Lp).2.2
  set p := p0.toNat + p1.toNat * 2 ^ 64 + p2.toNat * 2 ^ 128
  have hdec31 : (image.code[base + 31]?).bind decodeInstruction = some (.base .ECALL) := hslice.decoded_at (k := 31) (by decide)
  have hdec33 : (image.code[base + 33]?).bind decodeInstruction = some (.base .ECALL) := hslice.decoded_at (k := 33) (by decide)
  have hdec35 : (image.code[base + 35]?).bind decodeInstruction = some (.base .ECALL) := hslice.decoded_at (k := 35) (by decide)
  -- Step 32: `AND x30, x10, x14` after `r0`:
  have h32 : ∀ r0 : BitVec 64, ∃ u : State,
      GuardedRuns regions image ((st.setReg .x10 r0).setPC (pcAt (base + 32))) u 1 1 ∧
      u.pc = pcAt (base + 33) ∧ u.mem = st.mem ∧ u.getReg .x5 = 2#64 ∧
      u.getReg .x30 = r0 &&& m0 ∧ (∀ r, r ≠ .x10 ∧ r ≠ .x30 → u.getReg r = st.getReg r) := by
    intro r0; set s0 := (st.setReg .x10 r0).setPC (pcAt (base + 32))
    obtain ⟨u, ru, hpcu, hmu, hx30, hru⟩ :=
      step_and_ex (regions := regions) (s := s0) (fetch_of_slice hslice (k := 32) (by decide) pc_setPC) pc_setPC (by decide)
    have hoth : ∀ r, r ≠ .x10 ∧ r ≠ .x30 → u.getReg r = st.getReg r := fun r hr => by
      rw [hru r hr.2]; dsimp only [s0]; rw [getReg_setPC, getReg_setReg_other hr.1]
    exact ⟨u, ru, hpcu, hmu.trans (by dsimp only [s0]; rw [mem_setPC, mem_setReg]),
      (hoth .x5 (by decide)).trans hx5,
      by rw [hx30]; dsimp only [s0]; rw [getReg_setPC, getReg_setReg_eq_ne (by decide),
          getReg_setPC, getReg_setReg_other (by decide), hx14], hoth⟩
  obtain ⟨u32, hu32⟩ := Classical.axiomOfChoice h32
  -- Step 34: `AND x31, x10, x15` after `r1`:
  have h34 : ∀ q2 : BitVec 64 × BitVec 64, ∃ v : State,
      GuardedRuns regions image (((u32 q2.1).setReg .x10 q2.2).setPC (pcAt (base + 34))) v 1 1 ∧
      v.pc = pcAt (base + 35) ∧ v.mem = st.mem ∧ v.getReg .x5 = 2#64 ∧
      v.getReg .x30 = q2.1 &&& m0 ∧ v.getReg .x31 = q2.2 &&& m1 ∧
      (∀ r, r ≠ .x10 ∧ r ≠ .x30 ∧ r ≠ .x31 → v.getReg r = st.getReg r) := by
    rintro ⟨r0, r1⟩; have hA := hu32 r0
    set s1 := ((u32 r0).setReg .x10 r1).setPC (pcAt (base + 34))
    obtain ⟨v, rv, hpcv, hmv, hx31, hrv⟩ :=
      step_and_ex (regions := regions) (s := s1) (fetch_of_slice hslice (k := 34) (by decide) pc_setPC) pc_setPC (by decide)
    have hoth : ∀ r, r ≠ .x10 ∧ r ≠ .x30 ∧ r ≠ .x31 → v.getReg r = st.getReg r := fun r hr => by
      rw [hrv r hr.2.2]; dsimp only [s1]; rw [getReg_setPC, getReg_setReg_other hr.1]; exact hA.2.2.2.2.2 r ⟨hr.1, hr.2.1⟩
    exact ⟨v, rv, hpcv, hmv.trans (by dsimp only [s1]; rw [mem_setPC, mem_setReg]; exact hA.2.2.1),
      (hoth .x5 (by decide)).trans hx5,
      by rw [hrv .x30 (by decide)]; dsimp only [s1]; rw [getReg_setPC, getReg_setReg_other (by decide)]; exact hA.2.2.2.2.1,
      by rw [hx31]; dsimp only [s1]; rw [getReg_setPC, getReg_setReg_eq_ne (by decide),
          getReg_setPC, getReg_setReg_other (by decide), hA.2.2.2.2.2 .x15 (by decide), hx15], hoth⟩
  obtain ⟨v34p, hv34p⟩ := Classical.axiomOfChoice h34
  let v34 (r0 r1 : BitVec 64) : State := v34p (r0, r1)
  have hv34 : ∀ r0 r1, GuardedRuns regions image (((u32 r0).setReg .x10 r1).setPC (pcAt (base + 34))) (v34 r0 r1) 1 1 ∧
      (v34 r0 r1).pc = pcAt (base + 35) ∧ (v34 r0 r1).mem = st.mem ∧ (v34 r0 r1).getReg .x5 = 2#64 ∧
      (v34 r0 r1).getReg .x30 = r0 &&& m0 ∧ (v34 r0 r1).getReg .x31 = r1 &&& m1 ∧
      (∀ r, r ≠ .x10 ∧ r ≠ .x30 ∧ r ≠ .x31 → (v34 r0 r1).getReg r = st.getReg r) := fun r0 r1 => hv34p (r0, r1)
  -- Post-`r2` `[36..43]` deterministic decision (`≤ 8` steps):
  have hpost : ∀ q : BitVec 64 × BitVec 64 × BitVec 64, ∃ res : State × Nat × Nat,
      res.2.1 ≤ 8 ∧ res.2.2 ≤ 8 ∧
      GuardedRuns regions image (((v34 q.1 q.2.1).setReg .x10 q.2.2).setPC (pcAt (base + 36))) res.1 res.2.1 res.2.2 ∧
      res.1.mem = st.mem ∧
      (∀ r, r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 → res.1.getReg r = st.getReg r) ∧
      (if (q.1.toNat + q.2.1.toNat * 2 ^ 64 + q.2.2.toNat * 2 ^ 128) % 2 ^ Lp < p then
         res.1.pc = pcAt (base + 46) ∧
         res.1.getReg .x30 = q.1 &&& m0 ∧ res.1.getReg .x31 = q.2.1 &&& m1 ∧ res.1.getReg .x7 = q.2.2 &&& m2
       else
         res.1.pc = (if tries = 1 then pcAt (base + 44) else pcAt (base + 31)) ∧
         res.1.getReg .x29 = BitVec.ofNat 64 (tries - 1)) := by
    rintro ⟨r0, r1, r2⟩
    have hV := hv34 r0 r1
    set s2 := ((v34 r0 r1).setReg .x10 r2).setPC (pcAt (base + 36))
    obtain ⟨w, rw_, hpcw, hmw, hx7w, hrw⟩ :=
      step_and_ex (regions := regions) (s := s2) (fetch_of_slice hslice (k := 36) (by decide) pc_setPC) pc_setPC (by decide)
    have hmw_st : w.mem = st.mem := hmw.trans (by dsimp only [s2]; rw [mem_setPC, mem_setReg]; exact hV.2.2.1)
    have hothw : ∀ r, r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x30 ∧ r ≠ .x31 → w.getReg r = st.getReg r := fun r hr => by
      rw [hrw r hr.1]; dsimp only [s2]; rw [getReg_setPC, getReg_setReg_other hr.2.1]
      exact hV.2.2.2.2.2.2 r ⟨hr.2.1, hr.2.2.1, hr.2.2.2⟩
    set w0 := r0 &&& m0; set w1 := r1 &&& m1; set w2 := r2 &&& m2
    have hx30w : w.getReg .x30 = w0 := by
      rw [hrw .x30 (by decide)]; dsimp only [s2]; rw [getReg_setPC, getReg_setReg_other (by decide)]; exact hV.2.2.2.2.1
    have hx31w : w.getReg .x31 = w1 := by
      rw [hrw .x31 (by decide)]; dsimp only [s2]; rw [getReg_setPC, getReg_setReg_other (by decide)]; exact hV.2.2.2.2.2.1
    have hx7w_eq : w.getReg .x7 = w2 := by
      rw [hx7w]; dsimp only [s2]; rw [getReg_setPC, getReg_setReg_eq_ne (by decide),
          getReg_setPC, getReg_setReg_other (by decide), hV.2.2.2.2.2.2 .x16 (by decide), hx16]
    have hxEq : w0.toNat + w1.toNat * 2 ^ 64 + w2.toNat * 2 ^ 128 =
        (r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128) % 2 ^ Lp :=
      psiMaskTriple_combine hLp1 hLp r0 r1 r2
    have hlt_iff := lex3_lt_iff w0 w1 w2 p0 p1 p2
    rw [hxEq] at hlt_iff
    -- Retry continuation from `pc = 42`:
    have hretry : ∀ u : State, u.pc = pcAt (base + 42) → u.mem = st.mem →
        u.getReg .x29 = BitVec.ofNat 64 tries →
        (∀ r, r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x30 ∧ r ≠ .x31 → u.getReg r = st.getReg r) →
        ∃ f : State, GuardedRuns regions image u f 2 2 ∧ f.mem = st.mem ∧
          f.pc = (if tries = 1 then pcAt (base + 44) else pcAt (base + 31)) ∧
          f.getReg .x29 = BitVec.ofNat 64 (tries - 1) ∧
          (∀ r, r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 → f.getReg r = st.getReg r) := by
      intro u hpcu hmu hx29u hothu
      obtain ⟨f1, rf1, hpcf1, hmf1, hx29_1, hrf1⟩ :=
        step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 42) (by decide) hpcu) hpcu (by decide)
      have hx29_sub : f1.getReg .x29 = BitVec.ofNat 64 (tries - 1) := by
        rw [hx29_1, hx29u]; apply BitVec.eq_of_toNat_eq
        have hse : signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.allOnes 64 := by decide
        rw [hse, BitVec.toNat_add, BitVec.toNat_allOnes, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
      by_cases ht1 : tries = 1
      · obtain ⟨f2, rf2, hpcf2, hmf2, hrf2⟩ :=
          step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 43) (by decide) hpcf1) hpcf1
            (by rw [hx29_sub, ht1, getReg_x0])
        exact ⟨f2, rf1.thenDo rf2, hmf2.trans (hmf1.trans hmu), by simp only [ht1, ↓reduceIte]; exact hpcf2,
          (hrf2 .x29).trans hx29_sub, fun r hr => (hrf2 r).trans ((hrf1 r hr.2.2.1).trans (hothu r ⟨hr.1, hr.2.1, hr.2.2.2.1, hr.2.2.2.2⟩))⟩
      · obtain ⟨f2, rf2, hpcf2, hmf2, hrf2⟩ :=
          step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 43) (by decide) hpcf1) hpcf1
            (by rw [hx29_sub, getReg_x0]; intro h; have := congrArg BitVec.toNat h
                rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega)
            (pcAt_br base (by omega) (by decide) (by decide))
        exact ⟨f2, rf1.thenDo rf2, hmf2.trans (hmf1.trans hmu), by simp only [ht1, ↓reduceIte]; exact hpcf2,
          (hrf2 .x29).trans hx29_sub, fun r hr => (hrf2 r).trans ((hrf1 r hr.2.2.1).trans (hothu r ⟨hr.1, hr.2.1, hr.2.2.2.1, hr.2.2.2.2⟩))⟩
    -- 5-branch comparison `[37..41]`:
    by_cases h2lt : w2.toNat < p2.toNat
    · have hlt : (r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128) % 2 ^ Lp < p := hlt_iff.mp (Or.inl h2lt)
      obtain ⟨b1, rb1, hpcb1, hmb1, hrb1⟩ :=
        step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 37) (by decide) hpcw) hpcw
          (by rw [hx7w_eq, hothw .x13 (by decide), hx13]; exact h2lt) (pcAt_br base (by omega) (by decide) (by decide))
      exact ⟨(b1, 2, 2), by dsimp only; decide, by dsimp only; decide, rw_.thenDo rb1, hmb1.trans hmw_st,
        fun r hr => (hrb1 r).trans (hothw r ⟨hr.1, hr.2.1, hr.2.2.2.1, hr.2.2.2.2⟩),
        by simp only [hlt, ↓reduceIte]; exact ⟨hpcb1, (hrb1 .x30).trans hx30w, (hrb1 .x31).trans hx31w, (hrb1 .x7).trans hx7w_eq⟩⟩
    · obtain ⟨b1, rb1, hpcb1, hmb1, hrb1⟩ :=
        step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 37) (by decide) hpcw) hpcw
          (by rw [hx7w_eq, hothw .x13 (by decide), hx13]; omega)
      by_cases h2ne : w2 ≠ p2
      · have hnotlt : ¬((r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128) % 2 ^ Lp < p) := by
          intro h; rcases hlt_iff.mpr h with h2 | ⟨h2, _⟩
          · exact h2lt h2
          · exact h2ne (BitVec.eq_of_toNat_eq h2)
        obtain ⟨b2, rb2, hpcb2, hmb2, hrb2⟩ :=
          step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 38) (by decide) hpcb1) hpcb1
            (by rw [hrb1 .x7, hx7w_eq, hrb1 .x13, hothw .x13 (by decide), hx13]; exact h2ne)
            (pcAt_br base (by omega) (by decide) (by decide))
        obtain ⟨f, rf, hmf, hpcf, hx29f, hothf⟩ :=
          hretry b2 hpcb2 (hmb2.trans (hmb1.trans hmw_st))
            ((hrb2 .x29).trans ((hrb1 .x29).trans ((hothw .x29 (by decide)).trans hx29)))
            (fun r hr => (hrb2 r).trans ((hrb1 r).trans (hothw r hr)))
        exact ⟨(f, 5, 5), by dsimp only; decide, by dsimp only; decide, ((rw_.thenDo rb1).thenDo rb2).thenDo rf, hmf, hothf,
          by simp only [hnotlt, ↓reduceIte]; exact ⟨hpcf, hx29f⟩⟩
      · have h2eq : w2 = p2 := Classical.not_not.mp h2ne
        obtain ⟨b2, rb2, hpcb2, hmb2, hrb2⟩ :=
          step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 38) (by decide) hpcb1) hpcb1
            (by rw [hrb1 .x7, hx7w_eq, hrb1 .x13, hothw .x13 (by decide), hx13, h2eq])
        by_cases h1lt : w1.toNat < p1.toNat
        · have hlt : (r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128) % 2 ^ Lp < p :=
            hlt_iff.mp (Or.inr ⟨congrArg BitVec.toNat h2eq, Or.inl h1lt⟩)
          obtain ⟨b3, rb3, hpcb3, hmb3, hrb3⟩ :=
            step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 39) (by decide) hpcb2) hpcb2
              (by rw [hrb2 .x31, hrb1 .x31, hx31w, hrb2 .x12, hrb1 .x12, hothw .x12 (by decide), hx12]; exact h1lt)
              (pcAt_br base (by omega) (by decide) (by decide))
          exact ⟨(b3, 4, 4), by dsimp only; decide, by dsimp only; decide, ((rw_.thenDo rb1).thenDo rb2).thenDo rb3,
            hmb3.trans (hmb2.trans (hmb1.trans hmw_st)),
            fun r hr => (hrb3 r).trans ((hrb2 r).trans ((hrb1 r).trans (hothw r ⟨hr.1, hr.2.1, hr.2.2.2.1, hr.2.2.2.2⟩))),
            by simp only [hlt, ↓reduceIte]; exact ⟨hpcb3, (hrb3 .x30).trans ((hrb2 .x30).trans ((hrb1 .x30).trans hx30w)),
              (hrb3 .x31).trans ((hrb2 .x31).trans ((hrb1 .x31).trans hx31w)),
              (hrb3 .x7).trans ((hrb2 .x7).trans ((hrb1 .x7).trans hx7w_eq))⟩⟩
        · obtain ⟨b3, rb3, hpcb3, hmb3, hrb3⟩ :=
            step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 39) (by decide) hpcb2) hpcb2
              (by rw [hrb2 .x31, hrb1 .x31, hx31w, hrb2 .x12, hrb1 .x12, hothw .x12 (by decide), hx12]; omega)
          by_cases h1ne : w1 ≠ p1
          · have hnotlt : ¬((r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128) % 2 ^ Lp < p) := by
              intro h; rcases hlt_iff.mpr h with h2 | ⟨_, h1 | ⟨h1, _⟩⟩
              · exact h2lt h2
              · exact h1lt h1
              · exact h1ne (BitVec.eq_of_toNat_eq h1)
            obtain ⟨b4, rb4, hpcb4, hmb4, hrb4⟩ :=
              step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 40) (by decide) hpcb3) hpcb3
                (by rw [hrb3 .x31, hrb2 .x31, hrb1 .x31, hx31w, hrb3 .x12, hrb2 .x12, hrb1 .x12, hothw .x12 (by decide), hx12]; exact h1ne)
                (pcAt_br base (by omega) (by decide) (by decide))
            obtain ⟨f, rf, hmf, hpcf, hx29f, hothf⟩ :=
              hretry b4 hpcb4 (hmb4.trans (hmb3.trans (hmb2.trans (hmb1.trans hmw_st))))
                ((hrb4 .x29).trans ((hrb3 .x29).trans ((hrb2 .x29).trans ((hrb1 .x29).trans ((hothw .x29 (by decide)).trans hx29)))))
                (fun r hr => (hrb4 r).trans ((hrb3 r).trans ((hrb2 r).trans ((hrb1 r).trans (hothw r hr)))))
            exact ⟨(f, 7, 7), by dsimp only; decide, by dsimp only; decide, ((((rw_.thenDo rb1).thenDo rb2).thenDo rb3).thenDo rb4).thenDo rf,
              hmf, hothf, by simp only [hnotlt, ↓reduceIte]; exact ⟨hpcf, hx29f⟩⟩
          · have h1eq : w1 = p1 := Classical.not_not.mp h1ne
            obtain ⟨b4, rb4, hpcb4, hmb4, hrb4⟩ :=
              step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 40) (by decide) hpcb3) hpcb3
                (by rw [hrb3 .x31, hrb2 .x31, hrb1 .x31, hx31w, hrb3 .x12, hrb2 .x12, hrb1 .x12, hothw .x12 (by decide), hx12, h1eq])
            by_cases h0lt : w0.toNat < p0.toNat
            · have hlt : (r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128) % 2 ^ Lp < p :=
                hlt_iff.mp (Or.inr ⟨congrArg BitVec.toNat h2eq, Or.inr ⟨congrArg BitVec.toNat h1eq, h0lt⟩⟩)
              obtain ⟨b5, rb5, hpcb5, hmb5, hrb5⟩ :=
                step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 41) (by decide) hpcb4) hpcb4
                  (by rw [hrb4 .x30, hrb3 .x30, hrb2 .x30, hrb1 .x30, hx30w,
                          hrb4 .x11, hrb3 .x11, hrb2 .x11, hrb1 .x11, hothw .x11 (by decide), hx11]; exact h0lt)
                  (pcAt_br base (by omega) (by decide) (by decide))
              exact ⟨(b5, 6, 6), by dsimp only; decide, by dsimp only; decide, ((((rw_.thenDo rb1).thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5,
                hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans (hmb1.trans hmw_st)))),
                fun r hr => (hrb5 r).trans ((hrb4 r).trans ((hrb3 r).trans ((hrb2 r).trans ((hrb1 r).trans (hothw r ⟨hr.1, hr.2.1, hr.2.2.2.1, hr.2.2.2.2⟩))))),
                by simp only [hlt, ↓reduceIte]
                   exact ⟨hpcb5, (hrb5 .x30).trans ((hrb4 .x30).trans ((hrb3 .x30).trans ((hrb2 .x30).trans ((hrb1 .x30).trans hx30w)))),
                     (hrb5 .x31).trans ((hrb4 .x31).trans ((hrb3 .x31).trans ((hrb2 .x31).trans ((hrb1 .x31).trans hx31w)))),
                     (hrb5 .x7).trans ((hrb4 .x7).trans ((hrb3 .x7).trans ((hrb2 .x7).trans ((hrb1 .x7).trans hx7w_eq))))⟩⟩
            · have hnotlt : ¬((r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128) % 2 ^ Lp < p) := by
                intro h; rcases hlt_iff.mpr h with h2 | ⟨_, h1 | ⟨_, h0⟩⟩
                · exact h2lt h2
                · exact h1lt h1
                · exact h0lt h0
              obtain ⟨b5, rb5, hpcb5, hmb5, hrb5⟩ :=
                step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 41) (by decide) hpcb4) hpcb4
                  (by rw [hrb4 .x30, hrb3 .x30, hrb2 .x30, hrb1 .x30, hx30w,
                          hrb4 .x11, hrb3 .x11, hrb2 .x11, hrb1 .x11, hothw .x11 (by decide), hx11]; omega)
              obtain ⟨f, rf, hmf, hpcf, hx29f, hothf⟩ :=
                hretry b5 hpcb5 (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans (hmb1.trans hmw_st)))))
                  ((hrb5 .x29).trans ((hrb4 .x29).trans ((hrb3 .x29).trans ((hrb2 .x29).trans ((hrb1 .x29).trans ((hothw .x29 (by decide)).trans hx29))))))
                  (fun r hr => (hrb5 r).trans ((hrb4 r).trans ((hrb3 r).trans ((hrb2 r).trans ((hrb1 r).trans (hothw r hr))))))
              exact ⟨(f, 8, 8), by dsimp only; decide, by dsimp only; decide, (((((rw_.thenDo rb1).thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rf,
                hmf, hothf, by simp only [hnotlt, ↓reduceIte]; exact ⟨hpcf, hx29f⟩⟩
  obtain ⟨postFun, hPost⟩ := Classical.axiomOfChoice hpost
  have hR0 : RandCps image (some regions) st
      ((fun r0 => ((st.setReg .x10 r0).setPC (pcAt (base + 32)), 1, 1)) <$> ($ᵗ BitVec 64 : ProbComp (BitVec 64))) 1 1 :=
    RandCps.of_rand64 (hslice.idx_lt (k := 31) (by decide)) hpc hdec31 hx5
  have hR1 : ∀ r0 ∈ support ($ᵗ BitVec 64 : ProbComp (BitVec 64)),
      RandCps image (some regions) ((st.setReg .x10 r0).setPC (pcAt (base + 32)))
        ((fun r1 => (((u32 r0).setReg .x10 r1).setPC (pcAt (base + 34)), 2, 2)) <$> ($ᵗ BitVec 64 : ProbComp (BitVec 64))) 2 2 := by
    intro r0 _; have hA := hu32 r0
    exact randCps_det_pre hA.1 (RandCps.of_rand64 (hslice.idx_lt (k := 33) (by decide)) hA.2.1 hdec33 hA.2.2.2.1)
  have hR2 : ∀ q ∈ support (do let r0 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64)); let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64)); pure (r0, r1)),
      RandCps image (some regions) (((u32 q.1).setReg .x10 q.2).setPC (pcAt (base + 34)))
        ((fun r2 => (((v34 q.1 q.2).setReg .x10 r2).setPC (pcAt (base + 36)), 2, 2)) <$> ($ᵗ BitVec 64 : ProbComp (BitVec 64))) 2 2 := by
    rintro ⟨r0, r1⟩ _; have hV := hv34 r0 r1
    exact randCps_det_pre hV.1 (RandCps.of_rand64 (hslice.idx_lt (k := 35) (by decide)) hV.2.1 hdec35 hV.2.2.2.1)
  have h01 := randCps_bind_map hR0 hR1
  have h012 := randCps_bind_map (run1 := fun (q : BitVec 64 × BitVec 64) => (((u32 q.1).setReg .x10 q.2).setPC (pcAt (base + 34)), 3, 3))
    (by convert h01 using 2) hR2
  have hAll := randCps_det_post
    (by convert h012 using 2; simp only [bind_assoc, pure_bind, map_bind, map_pure]
        : RandCps image (some regions) st
            ((fun q : BitVec 64 × BitVec 64 × BitVec 64 =>
              (((v34 q.1 q.2.1).setReg .x10 q.2.2).setPC (pcAt (base + 36)), 5, 5)) <$>
              (do let r0 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
                  let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
                  let r2 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
                  pure (r0, r1, r2))) 5 5)
    (post := postFun) (st2 := 8) (cy2 := 8)
    (fun q _ => ⟨(hPost q).2.2.1, (hPost q).1, (hPost q).2.1⟩)
  refine ⟨_, hAll.mono (by decide) (by decide), fun r0 r1 r2 => ?_⟩
  have hP := hPost (r0, r1, r2)
  exact ⟨hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2⟩

/-- Helper 3: Inductive `tries`-attempt loop `[31..45]` → `46 (some x) | ret (none, a0 = 0)`
using a joint `ProbComp (Option Nat × State × Nat × Nat)` whose first projection equals `drawCoord p Lp tries`! -/
private theorem samplePsi_coordTries {regions : MemoryRegions} {image : Image}
    {base Lp ret : Nat} {p0 p1 p2 : BitVec 64}
    (hslice : SliceAt image base samplePsiCode)
    (hLp1 : 1 ≤ Lp) (hLp : Lp ≤ 191) (hret : 0x1000 + 4 * ret < 2 ^ 64) :
    ∀ (tries : Nat), 1 ≤ tries → tries ≤ 64 →
    ∀ (st : State), st.pc = pcAt (base + 31) → st.getReg .x1 = pcAt ret →
      st.getReg .x5 = 2#64 →
      st.getReg .x11 = p0 → st.getReg .x12 = p1 → st.getReg .x13 = p2 →
      st.getReg .x14 = (psiMaskTriple Lp).1 → st.getReg .x15 = (psiMaskTriple Lp).2.1 →
      st.getReg .x16 = (psiMaskTriple Lp).2.2 → st.getReg .x29 = BitVec.ofNat 64 tries →
      let p := p0.toNat + p1.toNat * 2 ^ 64 + p2.toNat * 2 ^ 128
      ∃ μ : ProbComp (Option Nat × State × Nat × Nat),
        (Prod.fst <$> μ) = drawCoord p Lp tries ∧
        RandCps image (some regions) st (Prod.snd <$> μ) (tries * 13 + 2) (tries * 13 + 2) ∧
        ∀ ox s' stN cyN, (ox, s', stN, cyN) ∈ support μ →
          s'.mem = st.mem ∧
          (∀ r, r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 → s'.getReg r = st.getReg r) ∧
          match ox with
          | none => s'.pc = pcAt ret ∧ s'.getReg .x10 = 0#64
          | some x =>
            s'.pc = pcAt (base + 46) ∧ x < p ∧
            (s'.getReg .x30).toNat + (s'.getReg .x31).toNat * 2 ^ 64 + (s'.getReg .x7).toNat * 2 ^ 128 = x := by
  intro tries
  induction tries with
  | zero => intro h; omega
  | succ k ih =>
    intro _ hkLe st hpc hra hx5 hx11 hx12 hx13 hx14 hx15 hx16 hx29
    set p := p0.toNat + p1.toNat * 2 ^ 64 + p2.toNat * 2 ^ 128
    obtain ⟨run1, hCps1, hSpec1⟩ :=
      samplePsi_oneTry (regions := regions) hslice hLp1 hLp (by omega) hkLe hpc hx5 hx11 hx12 hx13 hx14 hx15 hx16 hx29
    have hcont : ∀ q : BitVec 64 × BitVec 64 × BitVec 64,
        let x := (q.1.toNat + q.2.1.toNat * 2 ^ 64 + q.2.2.toNat * 2 ^ 128) % 2 ^ Lp
        ∃ ν : ProbComp (Option Nat × State × Nat × Nat),
          (Prod.fst <$> ν) = (if x < p then pure (some x) else drawCoord p Lp k) ∧
          RandCps image (some regions) (run1 q).1 (Prod.snd <$> ν) (k * 13 + 2) (k * 13 + 2) ∧
          ∀ ox s' stN cyN, (ox, s', stN, cyN) ∈ support ν →
            s'.mem = st.mem ∧
            (∀ r, r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 → s'.getReg r = st.getReg r) ∧
            match ox with
            | none => s'.pc = pcAt ret ∧ s'.getReg .x10 = 0#64
            | some v =>
              s'.pc = pcAt (base + 46) ∧ v < p ∧
              (s'.getReg .x30).toNat + (s'.getReg .x31).toNat * 2 ^ 64 + (s'.getReg .x7).toNat * 2 ^ 128 = v := by
      rintro ⟨r0, r1, r2⟩
      set x := (r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128) % 2 ^ Lp
      have h1 := hSpec1 r0 r1 r2
      set s1 := (run1 (r0, r1, r2)).1
      by_cases hlt : x < p
      · have hlt' : (r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128) % 2 ^ Lp <
            p0.toNat + p1.toNat * 2 ^ 64 + p2.toNat * 2 ^ 128 := hlt
        simp only [hlt', ↓reduceIte] at h1
        simp only [hlt, ↓reduceIte]
        refine ⟨pure (some x, s1, 0, 0), by simp only [map_pure], ?_, fun ox s' stN cyN hmem => ?_⟩
        · simp only [map_pure]
          exact (RandCps.of_guardedRuns (GuardedRuns.zero _ _ _)).mono (by omega) (by omega)
        · simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨h1.1, h1.2.1, h1.2.2.1, hlt, ?_⟩
          rw [h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2]
          exact psiMaskTriple_combine hLp1 hLp r0 r1 r2
      · have hlt' : ¬((r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128) % 2 ^ Lp <
            p0.toNat + p1.toNat * 2 ^ 64 + p2.toNat * 2 ^ 128) := hlt
        simp only [hlt', ↓reduceIte] at h1
        simp only [hlt, ↓reduceIte]
        cases k with
        | zero =>
          have hpc44 : s1.pc = pcAt (base + 44) := by simpa only [↓reduceIte] using h1.2.2.1
          obtain ⟨f1, rf1, hpc45, hmf1, hx10_1, hrf1⟩ :=
            step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 44) (by decide) hpc44) hpc44 (by decide)
          obtain ⟨f2, rf2, hpcf, hmf2, hrf2⟩ :=
            step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 45) (by decide) hpc45) hpc45
              ((hrf1 .x1 (by decide)).trans ((h1.2.1 .x1 (by decide)).trans hra)) hret
          refine ⟨pure (none, f2, 2, 2), by simp only [drawCoord, map_pure], ?_, fun ox s' stN cyN hmem => ?_⟩
          · simp only [map_pure]
            exact (RandCps.of_guardedRuns (rf1.thenDo rf2)).mono (by omega) (by omega)
          · simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
            rcases hmem with ⟨rfl, rfl, rfl, rfl⟩
            exact ⟨hmf2.trans (hmf1.trans h1.1),
              fun r hr => (hrf2 r).trans ((hrf1 r hr.2.1).trans (h1.2.1 r hr)),
              hpcf, (hrf2 .x10).trans (hx10_1.trans sext12_zero)⟩
        | succ k' =>
          have hpc31 : s1.pc = pcAt (base + 31) := by
            have hne1 : k' + 1 + 1 ≠ 1 := by omega
            simpa only [hne1, ↓reduceIte] using h1.2.2.1
          obtain ⟨ν, hfstν, hCpsν, hSpecν⟩ :=
            ih (by omega) (by omega) s1 hpc31 ((h1.2.1 .x1 (by decide)).trans hra)
              ((h1.2.1 .x5 (by decide)).trans hx5) ((h1.2.1 .x11 (by decide)).trans hx11)
              ((h1.2.1 .x12 (by decide)).trans hx12) ((h1.2.1 .x13 (by decide)).trans hx13)
              ((h1.2.1 .x14 (by decide)).trans hx14) ((h1.2.1 .x15 (by decide)).trans hx15)
              ((h1.2.1 .x16 (by decide)).trans hx16) (by simpa only [Nat.add_sub_cancel] using h1.2.2.2)
          refine ⟨ν, hfstν, hCpsν, fun ox s' stN cyN hmem => ?_⟩
          have hR := hSpecν ox s' stN cyN hmem
          exact ⟨hR.1.trans h1.1, fun r hr => (hR.2.1 r hr).trans (h1.2.1 r hr), hR.2.2⟩
    obtain ⟨νFun, hν⟩ := Classical.axiomOfChoice hcont
    let draw3 : ProbComp (BitVec 64 × BitVec 64 × BitVec 64) := do
      let r0 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
      let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
      let r2 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
      pure (r0, r1, r2)
    let μ : ProbComp (Option Nat × State × Nat × Nat) := do
      let q ← draw3
      let r := run1 q
      let (ox, sf, st2, cy2) ← νFun q
      pure (ox, sf, r.2.1 + st2, r.2.2 + cy2)
    refine ⟨μ, ?_, ?_, ?_⟩
    · -- First projection equals `drawCoord p Lp (k + 1)`:
      have hfst : (Prod.fst <$> μ) = (do let q ← draw3; Prod.fst <$> νFun q) := by
        dsimp only [μ]
        simp only [map_bind, map_pure]
        congr 1; funext q
        rw [map_eq_bind_pure_comp]; rfl
      rw [hfst]; unfold drawCoord; dsimp only [draw3]
      simp only [bind_assoc, pure_bind]
      congr 1; funext r0; congr 1; funext r1; congr 1; funext r2
      exact (hν (r0, r1, r2)).1
    · -- `RandCps` on second projection via `randCps_bind_map`:
      have hsnd : (Prod.snd <$> μ) =
          ((fun p : (BitVec 64 × BitVec 64 × BitVec 64) × (State × Nat × Nat) =>
            (p.2.1, (run1 p.1).2.1 + p.2.2.1, (run1 p.1).2.2 + p.2.2.2)) <$>
            (do let q ← draw3; let r2 ← Prod.snd <$> νFun q; pure (q, r2))) := by
        dsimp only [μ]; simp only [map_bind, map_pure]
        congr 1; funext q; rw [map_eq_bind_pure_comp, bind_assoc]; simp only [pure_bind, Function.comp_def]
      rw [hsnd]
      have hbm := randCps_bind_map (m2 := fun q => Prod.snd <$> νFun q)
        (run2 := fun _ (r : State × Nat × Nat) => r) hCps1
        (fun q _ => by
          rw [show (fun r : State × Nat × Nat => r) <$> (Prod.snd <$> νFun q) =
              Prod.snd <$> νFun q from id_map _]
          exact (hν q).2.1)
      exact hbm.mono (by omega) (by omega)
    · -- Support invariant:
      intro ox s' stN cyN hmem
      dsimp only [μ] at hmem
      simp only [support_bind, Set.mem_iUnion, exists_prop] at hmem
      rcases hmem with ⟨q, _, ⟨ox', sf', st2, cy2⟩, hmemν, hEq⟩
      simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
      exact (hν q).2.2 ox s' st2 cy2 hmemν

/-- Helper 4: Accept & store `[46..55] → 30 | 56` (`10` steps) after `samplePsi_coordTries` returns `some x`. -/
private theorem samplePsi_accept {regions : MemoryRegions} {image : Image}
    {base psiPtr done rem x : Nat} {w0 w1 w2 nzAcc : BitVec 64} {st : State}
    (hslice : SliceAt image base samplePsiCode)
    (hPsi : BufOk regions image (psiPtr + 32 * done) 4 true)
    (hremPos : 1 ≤ rem) (hremLt : rem < 2 ^ 20)
    (hxEq : w0.toNat + w1.toNat * 2 ^ 64 + w2.toNat * 2 ^ 128 = x)
    (hpc : st.pc = pcAt (base + 46))
    (hx6 : st.getReg .x6 = BitVec.ofNat 64 (psiPtr + 32 * done))
    (hx7 : st.getReg .x7 = w2) (hx17 : st.getReg .x17 = BitVec.ofNat 64 rem)
    (hx28 : st.getReg .x28 = nzAcc) (hx30 : st.getReg .x30 = w0) (hx31 : st.getReg .x31 = w1) :
    ∃ u : State, GuardedRuns regions image st u 10 10 ∧
      u.pc = (if rem = 1 then pcAt (base + 56) else pcAt (base + 30)) ∧
      MemOnlyIn st u (psiPtr + 32 * done) (psiPtr + 32 * (done + 1)) ∧
      getU u (psiPtr + 32 * done) 4 = x ∧
      rdW u (psiPtr + 32 * done + 24) = 0#64 ∧
      u.getReg .x6 = BitVec.ofNat 64 (psiPtr + 32 * (done + 1)) ∧
      u.getReg .x17 = BitVec.ofNat 64 (rem - 1) ∧
      u.getReg .x28 = ((nzAcc ||| w0) ||| w1) ||| w2 ∧
      (∀ r, r ≠ .x6 ∧ r ≠ .x17 ∧ r ≠ .x28 → u.getReg r = st.getReg r) := by
  have hPsiLt := hPsi.lt_pow64
  obtain ⟨u1, r1, hpc1, hrd1, hoth1, hr1⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 46) (by decide) hpc) hpc hPsi (i := 0) (by decide)
      (by rw [hx6, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero])
  obtain ⟨u2, r2, hpc2, hrd2, hoth2, hr2⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 47) (by decide) hpc1) hpc1 hPsi (i := 1) (by decide)
      (by rw [hr1 .x6, hx6, bv64_add_sext12_nat (by decide)])
  obtain ⟨u3, r3, hpc3, hrd3, hoth3, hr3⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 48) (by decide) hpc2) hpc2 hPsi (i := 2) (by decide)
      (by rw [hr2 .x6, hr1 .x6, hx6, bv64_add_sext12_nat (by decide)])
  obtain ⟨u4, r4, hpc4, hrd4, hoth4, hr4⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 49) (by decide) hpc3) hpc3 hPsi (i := 3) (by decide)
      (by rw [hr3 .x6, hr2 .x6, hr1 .x6, hx6, bv64_add_sext12_nat (by decide)])
  have hr4s : ∀ r, u4.getReg r = st.getReg r := fun r => (hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r)))
  obtain ⟨u5, r5, hpc5, hm5, hx28_5, hr5⟩ :=
    step_or_ex (regions := regions) (fetch_of_slice hslice (k := 50) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨u6, r6, hpc6, hm6, hx28_6, hr6⟩ :=
    step_or_ex (regions := regions) (fetch_of_slice hslice (k := 51) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨u7, r7, hpc7, hm7, hx28_7, hr7⟩ :=
    step_or_ex (regions := regions) (fetch_of_slice hslice (k := 52) (by decide) hpc6) hpc6 (by decide)
  obtain ⟨u8, r8, hpc8, hm8, hx6_8, hr8⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 53) (by decide) hpc7) hpc7 (by decide)
  obtain ⟨u9, r9, hpc9, hm9, hx17_9, hr9⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 54) (by decide) hpc8) hpc8 (by decide)
  have r1_9 := (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9
  have hm9_4 : u9.mem = u4.mem := hm9.trans (hm8.trans (hm7.trans (hm6.trans hm5)))
  have hmo9 : MemOnlyIn st u9 (psiPtr + 32 * done) (psiPtr + 32 * (done + 1)) := fun a ha hd => by
    have hrd : rdW u9 a = rdW u4 a := by unfold rdW MachineState.getMem; rw [hm9_4]
    rw [hrd, hoth4 a ha (by omega), hoth3 a ha (by omega), hoth2 a ha (by omega), hoth1 a ha (by omega)]
  have hgetU9 : getU u9 (psiPtr + 32 * done) 4 = x ∧ rdW u9 (psiPtr + 32 * done + 24) = 0#64 := by
    have hrd : ∀ a, rdW u9 a = rdW u4 a := fun a => by unfold rdW MachineState.getMem; rw [hm9_4]
    have h0 : rdW u4 (psiPtr + 32 * done + 0) = w0 := by
      rw [hoth4 _ (by omega) (by omega), hoth3 _ (by omega) (by omega), hoth2 _ (by omega) (by omega),
          show psiPtr + 32 * done + 0 = psiPtr + 32 * done + 8 * 0 by omega, hrd1, hx30]
    have h1 : rdW u4 (psiPtr + 32 * done + 8) = w1 := by
      rw [hoth4 _ (by omega) (by omega), hoth3 _ (by omega) (by omega),
          show psiPtr + 32 * done + 8 = psiPtr + 32 * done + 8 * 1 by omega, hrd2, hr1 .x31, hx31]
    have h2 : rdW u4 (psiPtr + 32 * done + 16) = w2 := by
      rw [hoth4 _ (by omega) (by omega), show psiPtr + 32 * done + 16 = psiPtr + 32 * done + 8 * 2 by omega,
          hrd3, hr2 .x7, hr1 .x7, hx7]
    have h3 : rdW u4 (psiPtr + 32 * done + 24) = 0#64 := by
      rw [show psiPtr + 32 * done + 24 = psiPtr + 32 * done + 8 * 3 by omega, hrd4, getReg_x0]
    refine ⟨?_, by rw [hrd, h3]⟩
    rw [getU_four_zero3 u9 (psiPtr + 32 * done) (by rw [hrd, h3]),
        hrd, hrd, hrd, h0, h1, h2]
    exact hxEq
  have hx6_9 : u9.getReg .x6 = BitVec.ofNat 64 (psiPtr + 32 * (done + 1)) := by
    rw [hr9 .x6 (by decide), hx6_8, hr7 .x6 (by decide), hr6 .x6 (by decide), hr5 .x6 (by decide),
        hr4s .x6, hx6, bv64_add_sext12_nat (by decide)]; congr 1
  have hx17_9eq : u9.getReg .x17 = BitVec.ofNat 64 (rem - 1) := by
    rw [hx17_9, hr8 .x17 (by decide), hr7 .x17 (by decide), hr6 .x17 (by decide), hr5 .x17 (by decide), hr4s .x17, hx17]
    apply BitVec.eq_of_toNat_eq
    have hse : signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.allOnes 64 := by decide
    rw [hse, BitVec.toNat_add, BitVec.toNat_allOnes, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
  have hx28_9 : u9.getReg .x28 = ((nzAcc ||| w0) ||| w1) ||| w2 := by
    rw [hr9 .x28 (by decide), hr8 .x28 (by decide), hx28_7, hx28_6, hx28_5, hr4s .x28, hx28,
        hr4s .x30, hx30, hr5 .x31 (by decide), hr4s .x31, hx31, hr6 .x7 (by decide), hr5 .x7 (by decide), hr4s .x7, hx7]
  have hkeep9 : ∀ r, r ≠ .x6 ∧ r ≠ .x17 ∧ r ≠ .x28 → u9.getReg r = st.getReg r := fun r hr =>
    (hr9 r hr.2.1).trans ((hr8 r hr.1).trans ((hr7 r hr.2.2).trans ((hr6 r hr.2.2).trans ((hr5 r hr.2.2).trans (hr4s r)))))
  by_cases hr1eq : rem = 1
  · obtain ⟨u10, r10, hpc10, hm10, hr10⟩ :=
      step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 55) (by decide) hpc9) hpc9
        (by rw [hx17_9eq, hr1eq, getReg_x0])
    exact ⟨u10, r1_9.thenDo r10, by simp only [hr1eq, ↓reduceIte]; exact hpc10,
      hmo9.trans (MemOnlyIn.of_mem_eq hm10 _ _),
      (getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm10]).trans hgetU9.1,
      by unfold rdW MachineState.getMem; rw [hm10]; exact hgetU9.2,
      (hr10 .x6).trans hx6_9, (hr10 .x17).trans hx17_9eq, (hr10 .x28).trans hx28_9,
      fun r hr => (hr10 r).trans (hkeep9 r hr)⟩
  · obtain ⟨u10, r10, hpc10, hm10, hr10⟩ :=
      step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 55) (by decide) hpc9) hpc9
        (by rw [hx17_9eq, getReg_x0]; intro h; have := congrArg BitVec.toNat h
            rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega)
        (pcAt_br base (by omega) (by decide) (by decide))
    exact ⟨u10, r1_9.thenDo r10, by simp only [hr1eq, ↓reduceIte]; exact hpc10,
      hmo9.trans (MemOnlyIn.of_mem_eq hm10 _ _),
      (getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm10]).trans hgetU9.1,
      by unfold rdW MachineState.getMem; rw [hm10]; exact hgetU9.2,
      (hr10 .x6).trans hx6_9, (hr10 .x17).trans hx17_9eq, (hr10 .x28).trans hx28_9,
      fun r hr => (hr10 r).trans (hkeep9 r hr)⟩

/-- Helper: `((nzAcc ||| w0) ||| w1) ||| w2 = 0#64 ↔ nzAcc = 0#64 ∧ w0 = 0#64 ∧ w1 = 0#64 ∧ w2 = 0#64`. -/
private theorem or4_eq_zero_iff (a b c d : BitVec 64) :
    (((a ||| b) ||| c) ||| d = 0#64) ↔ (a = 0#64 ∧ b = 0#64 ∧ c = 0#64 ∧ d = 0#64) := by
  have hor2 : ∀ x y : BitVec 64, (x ||| y = 0#64) ↔ (x = 0#64 ∧ y = 0#64) := fun x y => by
    constructor
    · intro h
      have hb : ∀ i, i < 64 → (x ||| y).getLsbD i = false := fun i _ => by rw [h, BitVec.getLsbD_zero]
      refine ⟨BitVec.eq_of_getLsbD_eq fun i hi => ?_, BitVec.eq_of_getLsbD_eq fun i hi => ?_⟩
      · have h1 := hb i hi; rw [BitVec.getLsbD_or, Bool.or_eq_false_iff] at h1
        rw [BitVec.getLsbD_zero]; exact h1.1
      · have h1 := hb i hi; rw [BitVec.getLsbD_or, Bool.or_eq_false_iff] at h1
        rw [BitVec.getLsbD_zero]; exact h1.2
    · rintro ⟨rfl, rfl⟩; rfl
  rw [hor2, hor2, hor2, and_assoc, and_assoc]

-- =====================================================================
-- Section 4: Master `RandCps` Specification of `samplePsiCode`
-- =====================================================================

/-- **Exact `RandCps` Specification of `samplePsiCode` (`58` Instrs, ZERO Stack):**
Executes `samplePsiCode` with exact `ProbComp` coupling to `drawPsiCoords p Lp m` in
`≤ m * 845 + 30` steps/cycles (`≤ 55,000` cycles at `m = 65`!):
- Preserves ALL `IsBabaiSaved` registers and writes ONLY `[psiPtr, psiPtr + 32 * m)`.
- Returns `a0 = 1#64` iff `drawPsiCoords p Lp m` yields `some xs` with `∃ x ∈ xs, x ≠ 0`,
  in which case `getU sf (psiPtr + 32 * j) 4 = xs[j] < p` and `rdW sf (psiPtr + 32 * j + 24) = 0#64`
  for every `j < m`!
- Otherwise returns `a0 = 0#64`. -/
theorem samplePsi_spec {regions : MemoryRegions} {image : Image}
    {base psiPtr pPtr m Lp ret : Nat} {s : State}
    (hslice : SliceAt image base samplePsiCode)
    (hPsi : BufOk regions image psiPtr (4 * m) true)
    (hP : BufOk regions image pPtr 4 false)
    (hDisj : psiPtr + 32 * m ≤ pPtr ∨ pPtr + 32 ≤ psiPtr)
    (hmLe : m ≤ 65) (hLp1 : 1 ≤ Lp) (hLp : Lp ≤ 191)
    (hp3 : rdW s (pPtr + 24) = 0#64)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 psiPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pPtr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 m)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 Lp) :
    let p := getU s pPtr 4
    ∃ μ : ProbComp (Option (List Nat) × State × Nat × Nat),
      (Prod.fst <$> μ) = drawPsiCoords p Lp m ∧
      RandCps image (some regions) s (Prod.snd <$> μ) (m * 845 + 30) (m * 845 + 30) ∧
      ∀ oxs sf stN cyN, (oxs, sf, stN, cyN) ∈ support μ →
        sf.pc = pcAt ret ∧
        MemOnlyIn s sf psiPtr (psiPtr + 32 * m) ∧
        (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) ∧
        match oxs with
        | none => sf.getReg .x10 = 0#64
        | some xs =>
          xs.length = m ∧
          (∀ j (hj : j < xs.length), getU sf (psiPtr + 32 * j) 4 = xs[j] ∧
            xs[j] < p ∧ rdW sf (psiPtr + 32 * j + 24) = 0#64) ∧
          sf.getReg .x10 = (if ∃ x ∈ xs, x ≠ 0 then 1#64 else 0#64) := by
  have hPsiLt := hPsi.lt_pow64
  set p0 := rdW s (pPtr + 0); set p1 := rdW s (pPtr + 8); set p2 := rdW s (pPtr + 16)
  have hp_eq : getU s pPtr 4 = p0.toNat + p1.toNat * 2 ^ 64 + p2.toNat * 2 ^ 128 :=
    getU_four_zero3 s pPtr hp3
  obtain ⟨s1, rPro, hpc29, hm1, hx5_1, hx6_1, hx11_1, hx12_1, hx13_1, hx14_1, hx15_1, hx16_1,
      hx17_1, hx28_1, hsav1⟩ :=
    samplePsi_prologue (regions := regions) hslice hP hLp1 hLp hpc hx10 hx11 hx12 hx13
  -- Inductive coordinate loop for `rem` coordinates starting at `pc = 30` (`rem > 0`) or `56` (`rem = 0`):
  have hloop : ∀ (rem done : Nat) (st : State) (nzAcc : BitVec 64),
      done + rem = m →
      st.pc = (if rem = 0 then pcAt (base + 56) else pcAt (base + 30)) →
      MemOnlyIn s st psiPtr (psiPtr + 32 * done) →
      (∀ r, IsBabaiSaved r → st.getReg r = s.getReg r) →
      st.getReg .x5 = 2#64 → st.getReg .x6 = BitVec.ofNat 64 (psiPtr + 32 * done) →
      st.getReg .x11 = p0 → st.getReg .x12 = p1 → st.getReg .x13 = p2 →
      st.getReg .x14 = (psiMaskTriple Lp).1 → st.getReg .x15 = (psiMaskTriple Lp).2.1 →
      st.getReg .x16 = (psiMaskTriple Lp).2.2 → st.getReg .x17 = BitVec.ofNat 64 rem →
      st.getReg .x28 = nzAcc →
      ∃ ν : ProbComp (Option (List Nat) × State × Nat × Nat),
        (Prod.fst <$> ν) = drawPsiCoords (getU s pPtr 4) Lp rem ∧
        RandCps image (some regions) st (Prod.snd <$> ν) (rem * 845 + 2) (rem * 845 + 2) ∧
        ∀ oxs sf stN cyN, (oxs, sf, stN, cyN) ∈ support ν →
          sf.pc = pcAt ret ∧
          MemOnlyIn s sf psiPtr (psiPtr + 32 * m) ∧
          (∀ j, j < done → ∀ l, l < 4 → rdW sf (psiPtr + 32 * j + 8 * l) = rdW st (psiPtr + 32 * j + 8 * l)) ∧
          (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) ∧
          match oxs with
          | none => sf.getReg .x10 = 0#64
          | some xs =>
            xs.length = rem ∧
            (∀ i (hi : i < xs.length), getU sf (psiPtr + 32 * (done + i)) 4 = xs[i] ∧
              xs[i] < getU s pPtr 4 ∧ rdW sf (psiPtr + 32 * (done + i) + 24) = 0#64) ∧
            sf.getReg .x10 = (if (nzAcc ≠ 0#64 ∨ ∃ x ∈ xs, x ≠ 0) then 1#64 else 0#64) := by
    intro rem
    induction rem with
    | zero =>
      intro done st nzAcc hsum hpcst hmost hsavst _ _ _ _ _ _ _ _ _ hx28st
      have hpc56 : st.pc = pcAt (base + 56) := by simpa only [↓reduceIte] using hpcst
      obtain ⟨f1, rf1, hpc57, hmf1, hx10_1, hrf1⟩ :=
        step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 56) (by decide) hpc56) hpc56 (by decide)
      obtain ⟨sf, rf2, hpcf, hmf2, hrf2⟩ :=
        step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 57) (by decide) hpc57) hpc57
          ((hrf1 .x1 (by decide)).trans ((hsavst .x1 (by decide)).trans hra)) hret
      have hmf_st : sf.mem = st.mem := hmf2.trans hmf1
      have hx10f : sf.getReg .x10 = if nzAcc ≠ 0#64 then 1#64 else 0#64 := by
        rw [hrf2 .x10, hx10_1, getReg_x0, hx28st]
        by_cases hnz : nzAcc ≠ 0#64
        · have hlt : (0#64).toNat < nzAcc.toNat := by
            rw [show (0#64).toNat = 0 from rfl]; by_contra h
            exact hnz (BitVec.eq_of_toNat_eq (by rw [show (0#64).toNat = 0 from rfl]; omega))
          rw [ite_eq_left_iff.mpr (fun h => absurd hnz h),
              ite_eq_left_iff.mpr (fun h => absurd (BitVec.ult_iff_toNat_lt.mpr hlt) h)]
        · have hz : nzAcc = 0#64 := Classical.not_not.mp hnz
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnz), hz,
              ite_eq_right_iff.mpr (by intro h; have := BitVec.ult_iff_toNat_lt.mp h; omega)]
      refine ⟨pure (some [], sf, 2, 2), by simp only [drawPsiCoords, map_pure], ?_, fun oxs sf' stN cyN hmem => ?_⟩
      · simp only [map_pure]; exact (RandCps.of_guardedRuns (rf1.thenDo rf2)).mono (by omega) (by omega)
      · simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨hpcf, (hmost.mono le_rfl (by omega)).trans (MemOnlyIn.of_mem_eq hmf_st _ _),
          fun _ _ _ _ => by unfold rdW MachineState.getMem; rw [hmf_st],
          fun r hr => (hrf2 r).trans ((hrf1 r (isBabaiSaved_ne_s3Temps hr).2.2.2.1).trans (hsavst r hr)),
          rfl, fun _ hi => absurd hi (Nat.not_lt_zero _), ?_⟩
        simp only [List.not_mem_nil, false_and, exists_false, or_false, hx10f]
    | succ r ih =>
      intro done st nzAcc hsum hpcst hmost hsavst hx5st hx6st hx11st hx12st hx13st hx14st hx15st hx16st hx17st hx28st
      have hpc30 : st.pc = pcAt (base + 30) := by simpa only [Nat.succ_ne_zero, ↓reduceIte] using hpcst
      obtain ⟨c0, rc0, hpc31, hmc0, hx29_0, hrc0⟩ :=
        step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 30) (by decide) hpc30) hpc30 (by decide)
      obtain ⟨μ1, hfst1, hCps1, hSpec1⟩ :=
        samplePsi_coordTries (regions := regions) hslice hLp1 hLp hret 64 (by decide) (by decide) c0 hpc31
          ((hrc0 .x1 (by decide)).trans ((hsavst .x1 (by decide)).trans hra))
          ((hrc0 .x5 (by decide)).trans hx5st) ((hrc0 .x11 (by decide)).trans hx11st)
          ((hrc0 .x12 (by decide)).trans hx12st) ((hrc0 .x13 (by decide)).trans hx13st)
          ((hrc0 .x14 (by decide)).trans hx14st) ((hrc0 .x15 (by decide)).trans hx15st)
          ((hrc0 .x16 (by decide)).trans hx16st) (hx29_0.trans (sext12_ofNat (by decide)))
      rw [← hp_eq] at hfst1
      have hPsiD : BufOk regions image (psiPtr + 32 * done) 4 true := by
        have h := hPsi.sub (off := 4 * done) (n := 4) (by omega)
        rwa [show psiPtr + 8 * (4 * done) = psiPtr + 32 * done by omega] at h
      have hcont : ∀ t : Option Nat × State × Nat × Nat, t ∈ support μ1 →
          ∃ ν2 : ProbComp (Option (List Nat) × State × Nat × Nat),
            (Prod.fst <$> ν2) =
              (match t.1 with
               | none => pure none
               | some x => do let orest ← drawPsiCoords (getU s pPtr 4) Lp r; pure (orest.map (x :: ·))) ∧
            RandCps image (some regions) t.2.1 (Prod.snd <$> ν2) (r * 845 + 12) (r * 845 + 12) ∧
            ∀ oxs sf stN cyN, (oxs, sf, stN, cyN) ∈ support ν2 →
              sf.pc = pcAt ret ∧ MemOnlyIn s sf psiPtr (psiPtr + 32 * m) ∧
              (∀ j, j < done → ∀ l, l < 4 → rdW sf (psiPtr + 32 * j + 8 * l) = rdW st (psiPtr + 32 * j + 8 * l)) ∧
              (∀ r', IsBabaiSaved r' → sf.getReg r' = s.getReg r') ∧
              match oxs with
              | none => sf.getReg .x10 = 0#64
              | some xs =>
                xs.length = r + 1 ∧
                (∀ i (hi : i < xs.length), getU sf (psiPtr + 32 * (done + i)) 4 = xs[i] ∧
                  xs[i] < getU s pPtr 4 ∧ rdW sf (psiPtr + 32 * (done + i) + 24) = 0#64) ∧
                sf.getReg .x10 = (if (nzAcc ≠ 0#64 ∨ ∃ y ∈ xs, y ≠ 0) then 1#64 else 0#64) := by
        rintro ⟨ox, s1, st1, cy1⟩ hmem1
        have h1 := hSpec1 ox s1 st1 cy1 hmem1
        have hms1 : s1.mem = st.mem := h1.1.trans hmc0
        have hsavs1 : ∀ r', IsBabaiSaved r' → s1.getReg r' = s.getReg r' := fun r' hr' => by
          have hne := isBabaiSaved_ne_s3Temps hr'
          exact (h1.2.1 r' ⟨hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hne.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩).trans
            ((hrc0 r' hne.2.2.2.2.2.2.2.2.2.2.2.2.1).trans (hsavst r' hr'))
        cases ox with
        | none =>
          refine ⟨pure (none, s1, 0, 0), by simp only [map_pure], ?_, fun oxs sf stN cyN hmem => ?_⟩
          · simp only [map_pure]; exact (RandCps.of_guardedRuns (GuardedRuns.zero _ _ _)).mono (by omega) (by omega)
          · simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
            rcases hmem with ⟨rfl, rfl, rfl, rfl⟩
            exact ⟨h1.2.2.1, (hmost.mono le_rfl (by omega)).trans (MemOnlyIn.of_mem_eq hms1 _ _),
              fun _ _ _ _ => by unfold rdW MachineState.getMem; rw [hms1], hsavs1, h1.2.2.2⟩
        | some x =>
          obtain ⟨hpc46, hxlt, hxcomb⟩ := h1.2.2
          rw [← hp_eq] at hxlt
          set w0 := s1.getReg .x30; set w1 := s1.getReg .x31; set w2 := s1.getReg .x7
          obtain ⟨u, ru, hpcu, hmou, hgetUu, hw3u, hx6u, hx17u, hx28u, hothu⟩ :=
            samplePsi_accept (regions := regions) hslice hPsiD (by omega) (by omega) hxcomb hpc46
              ((h1.2.1 .x6 (by decide)).trans ((hrc0 .x6 (by decide)).trans hx6st)) rfl
              ((h1.2.1 .x17 (by decide)).trans ((hrc0 .x17 (by decide)).trans hx17st))
              ((h1.2.1 .x28 (by decide)).trans ((hrc0 .x28 (by decide)).trans hx28st)) rfl rfl
          have hmou_s : MemOnlyIn s u psiPtr (psiPtr + 32 * (done + 1)) :=
            (hmost.mono le_rfl (by omega)).trans
              ((MemOnlyIn.of_mem_eq hms1 _ _).trans (hmou.mono (by omega) le_rfl))
          have hkeep_u : ∀ r', r' = .x5 ∨ r' = .x11 ∨ r' = .x12 ∨ r' = .x13 ∨ r' = .x14 ∨ r' = .x15 ∨ r' = .x16 →
              u.getReg r' = st.getReg r' := fun r' hr' => by
            have hne : r' ≠ .x6 ∧ r' ≠ .x17 ∧ r' ≠ .x28 ∧ r' ≠ .x7 ∧ r' ≠ .x10 ∧ r' ≠ .x29 ∧ r' ≠ .x30 ∧ r' ≠ .x31 := by
              rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            exact (hothu r' ⟨hne.1, hne.2.1, hne.2.2.1⟩).trans
              ((h1.2.1 r' ⟨hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2⟩).trans
                (hrc0 r' hne.2.2.2.2.2.1))
          set nz' := ((nzAcc ||| w0) ||| w1) ||| w2
          have hnz'_iff : (nz' ≠ 0#64) ↔ (nzAcc ≠ 0#64 ∨ x ≠ 0) := by
            have hx0_iff : x = 0 ↔ (w0 = 0#64 ∧ w1 = 0#64 ∧ w2 = 0#64) := by
              rw [← hxcomb]; constructor
              · intro h; refine ⟨BitVec.eq_of_toNat_eq (by rw [show (0#64).toNat = 0 from rfl]; omega),
                  BitVec.eq_of_toNat_eq (by rw [show (0#64).toNat = 0 from rfl]; omega),
                  BitVec.eq_of_toNat_eq (by rw [show (0#64).toNat = 0 from rfl]; omega)⟩
              · rintro ⟨h0, h1, h2⟩; rw [h0, h1, h2]; rfl
            rw [ne_eq, or4_eq_zero_iff]; tauto
          obtain ⟨νR, hfstR, hCpsR, hSpecR⟩ :=
            ih (done + 1) u nz' (by omega)
              (by simpa only [Nat.add_eq_right] using hpcu) hmou_s
              (fun r' hr' => by
                have hne := isBabaiSaved_ne_s3Temps hr'
                exact (hothu r' ⟨hne.2.1, hne.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.1⟩).trans (hsavs1 r' hr'))
              ((hkeep_u .x5 (by tauto)).trans hx5st) hx6u
              ((hkeep_u .x11 (by tauto)).trans hx11st) ((hkeep_u .x12 (by tauto)).trans hx12st)
              ((hkeep_u .x13 (by tauto)).trans hx13st) ((hkeep_u .x14 (by tauto)).trans hx14st)
              ((hkeep_u .x15 (by tauto)).trans hx15st) ((hkeep_u .x16 (by tauto)).trans hx16st)
              (by simpa only [Nat.add_sub_cancel] using hx17u) hx28u
          let ν2 : ProbComp (Option (List Nat) × State × Nat × Nat) :=
            (fun t => (t.1.map (x :: ·), t.2.1, 10 + t.2.2.1, 10 + t.2.2.2)) <$> νR
          refine ⟨ν2, ?_, ?_, ?_⟩
          · have hmap : Prod.fst <$> ν2 = Option.map (x :: ·) <$> (Prod.fst <$> νR) := by
              dsimp only [ν2]; rw [Functor.map_map, Functor.map_map]
            rw [hmap, hfstR]; simp only [map_eq_bind_pure_comp, Function.comp_def]
          · dsimp only [ν2]; rw [Functor.map_map]
            have hdet := randCps_det_pre ru hCpsR
            simpa only [Function.comp_def, Functor.map_map] using hdet.mono (by omega) (by omega)
          · intro oxs sf stN cyN hmem2
            dsimp only [ν2] at hmem2
            simp only [support_map, Set.mem_image] at hmem2
            rcases hmem2 with ⟨⟨orest, sf', stR, cyR⟩, hmemR, hEq⟩
            simp only [Prod.mk.injEq] at hEq
            rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
            have hR := hSpecR orest sf' stR cyR hmemR
            refine ⟨hR.1, hR.2.1, fun j hj l hl => ?_, hR.2.2.2.1, ?_⟩
            · rw [hR.2.2.1 j (by omega) l hl, hmou _ (by omega) (by omega)]
              unfold rdW MachineState.getMem; rw [hms1]
            · cases orest with
              | none => exact hR.2.2.2.2
              | some rest =>
                obtain ⟨hlenR, hallR, hretR⟩ := hR.2.2.2.2
                refine ⟨by simp only [List.length_cons, hlenR], fun i hi => ?_, ?_⟩
                · cases i with
                  | zero =>
                    simp only [Nat.add_zero, List.getElem_cons_zero]
                    have hcon : getU sf' (psiPtr + 32 * done) 4 = getU u (psiPtr + 32 * done) 4 :=
                      getU_congr fun l hl => hR.2.2.1 done (by omega) l hl
                    have hw3' : rdW sf' (psiPtr + 32 * done + 24) = rdW u (psiPtr + 32 * done + 24) :=
                      by simpa only [show 8 * 3 = 24 by decide] using hR.2.2.1 done (by omega) 3 (by decide)
                    exact ⟨hcon.trans hgetUu, hxlt, hw3'.trans hw3u⟩
                  | succ i' =>
                    simp only [List.length_cons] at hi
                    have hi' := hallR i' (by omega)
                    simpa only [show done + (i' + 1) = done + 1 + i' by omega, List.getElem_cons_succ] using hi'
                · rw [hretR]
                  have hiff : (nz' ≠ 0#64 ∨ ∃ y ∈ rest, y ≠ 0) ↔ (nzAcc ≠ 0#64 ∨ ∃ y ∈ x :: rest, y ≠ 0) := by
                    rw [hnz'_iff]; simp only [List.mem_cons]; constructor
                    · rintro ((h | h) | ⟨y, hy, hynz⟩)
                      · exact Or.inl h
                      · exact Or.inr ⟨x, Or.inl rfl, h⟩
                      · exact Or.inr ⟨y, Or.inr hy, hynz⟩
                    · rintro (h | ⟨y, rfl | hy, hynz⟩)
                      · exact Or.inl (Or.inl h)
                      · exact Or.inl (Or.inr hynz)
                      · exact Or.inr ⟨y, hy, hynz⟩
                  by_cases hcond : nz' ≠ 0#64 ∨ ∃ y ∈ rest, y ≠ 0
                  · simp only [hcond, hiff.mp hcond, ↓reduceIte]
                  · simp only [hcond, show ¬(nzAcc ≠ 0#64 ∨ ∃ y ∈ x :: rest, y ≠ 0) from fun h => hcond (hiff.mpr h), ↓reduceIte]
      have hcontAll : ∀ t : Option Nat × State × Nat × Nat,
          ∃ ν2 : ProbComp (Option (List Nat) × State × Nat × Nat),
            (Prod.fst <$> ν2) =
              (match t.1 with
               | none => pure none
               | some x => do let orest ← drawPsiCoords (getU s pPtr 4) Lp r; pure (orest.map (x :: ·))) ∧
            (t ∈ support μ1 →
              RandCps image (some regions) t.2.1 (Prod.snd <$> ν2) (r * 845 + 12) (r * 845 + 12) ∧
              ∀ oxs sf stN cyN, (oxs, sf, stN, cyN) ∈ support ν2 →
                sf.pc = pcAt ret ∧ MemOnlyIn s sf psiPtr (psiPtr + 32 * m) ∧
                (∀ j, j < done → ∀ l, l < 4 → rdW sf (psiPtr + 32 * j + 8 * l) = rdW st (psiPtr + 32 * j + 8 * l)) ∧
                (∀ r', IsBabaiSaved r' → sf.getReg r' = s.getReg r') ∧
                match oxs with
                | none => sf.getReg .x10 = 0#64
                | some xs =>
                  xs.length = r + 1 ∧
                  (∀ i (hi : i < xs.length), getU sf (psiPtr + 32 * (done + i)) 4 = xs[i] ∧
                    xs[i] < getU s pPtr 4 ∧ rdW sf (psiPtr + 32 * (done + i) + 24) = 0#64) ∧
                  sf.getReg .x10 = (if (nzAcc ≠ 0#64 ∨ ∃ y ∈ xs, y ≠ 0) then 1#64 else 0#64)) := fun t => by
        by_cases ht : t ∈ support μ1
        · obtain ⟨ν2, h1, h2, h3⟩ := hcont t ht; exact ⟨ν2, h1, fun _ => ⟨h2, h3⟩⟩
        · let m0 : ProbComp (Option (List Nat)) := match t.1 with
            | none => pure none
            | some x => do let orest ← drawPsiCoords (getU s pPtr 4) Lp r; pure (orest.map (x :: ·))
          refine ⟨(fun o => (o, st, 0, 0)) <$> m0, ?_, fun h => absurd h ht⟩
          rw [Functor.map_map]; exact id_map m0
      obtain ⟨νFun, hνFun⟩ := Classical.axiomOfChoice hcontAll
      let ν : ProbComp (Option (List Nat) × State × Nat × Nat) := do
        let t ← μ1
        let (oxs, sf, st2, cy2) ← νFun t
        pure (oxs, sf, 1 + t.2.2.1 + st2, 1 + t.2.2.2 + cy2)
      refine ⟨ν, ?_, ?_, ?_⟩
      · have hfst : (Prod.fst <$> ν) = (do let t ← μ1; Prod.fst <$> νFun t) := by
          dsimp only [ν]; simp only [map_bind, map_pure]
          congr 1; funext t; rw [map_eq_bind_pure_comp]; rfl
        rw [hfst]; unfold drawPsiCoords; rw [← hfst1, map_eq_bind_pure_comp, bind_assoc]
        congr 1; funext t; simp only [Function.comp_def, pure_bind]
        exact (hνFun t).1
      · have hpre1 : RandCps image (some regions) st
            ((fun t : Option Nat × State × Nat × Nat => (t.2.1, 1 + t.2.2.1, 1 + t.2.2.2)) <$> μ1)
            (1 + (64 * 13 + 2)) (1 + (64 * 13 + 2)) := by
          have h := randCps_det_pre rc0 hCps1
          simpa only [Function.comp_def, Functor.map_map] using h
        have hsnd : (Prod.snd <$> ν) =
            ((fun p : (Option Nat × State × Nat × Nat) × (State × Nat × Nat) =>
              (p.2.1, 1 + p.1.2.2.1 + p.2.2.1, 1 + p.1.2.2.2 + p.2.2.2)) <$>
              (do let t ← μ1; let r2 ← Prod.snd <$> νFun t; pure (t, r2))) := by
          dsimp only [ν]; simp only [map_bind, map_pure]
          congr 1; funext t; rw [map_eq_bind_pure_comp, bind_assoc]; simp only [pure_bind, Function.comp_def]
        rw [hsnd]
        have hbm := randCps_bind_map (m2 := fun t => Prod.snd <$> νFun t)
          (run2 := fun _ (r : State × Nat × Nat) => r) hpre1
          (fun t ht => by
            rw [show (fun r : State × Nat × Nat => r) <$> (Prod.snd <$> νFun t) =
                Prod.snd <$> νFun t from id_map _]
            exact ((hνFun t).2 ht).1)
        exact hbm.mono (by omega) (by omega)
      · intro oxs sf stN cyN hmem
        dsimp only [ν] at hmem
        simp only [support_bind, Set.mem_iUnion, exists_prop] at hmem
        rcases hmem with ⟨t, ht, ⟨oxs', sf', st2, cy2⟩, hmem2, hEq⟩
        simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hEq
        rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
        exact ((hνFun t).2 ht).2 oxs sf st2 cy2 hmem2
  -- Branch `29: BEQ x17, x0, 56` + `hloop`:
  have hstep29 : ∃ s2 : State, GuardedRunsLe regions image s s2 25 25 ∧
      s2.pc = (if m = 0 then pcAt (base + 56) else pcAt (base + 30)) ∧ s2.mem = s.mem ∧
      (∀ r, IsBabaiSaved r → s2.getReg r = s.getReg r) ∧ s2.getReg .x5 = 2#64 ∧
      s2.getReg .x6 = BitVec.ofNat 64 (psiPtr + 32 * 0) ∧ s2.getReg .x11 = p0 ∧ s2.getReg .x12 = p1 ∧
      s2.getReg .x13 = p2 ∧ s2.getReg .x14 = (psiMaskTriple Lp).1 ∧ s2.getReg .x15 = (psiMaskTriple Lp).2.1 ∧
      s2.getReg .x16 = (psiMaskTriple Lp).2.2 ∧ s2.getReg .x17 = BitVec.ofNat 64 m ∧ s2.getReg .x28 = 0#64 := by
    by_cases hm0 : m = 0
    · obtain ⟨s2, r2, hpc56, hm2, hr2⟩ :=
        step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by decide) hpc29) hpc29
          (by rw [hx17_1, hm0, getReg_x0]) (pcAt_br base (by omega) (by decide) (by decide))
      exact ⟨s2, rPro.thenDo (GuardedRunsLe.of_exact r2), by simp only [hm0, ↓reduceIte]; exact hpc56,
        hm2.trans hm1, fun r hr => (hr2 r).trans (hsav1 r hr), (hr2 .x5).trans hx5_1,
        by rw [hr2 .x6, hx6_1, Nat.mul_zero, Nat.add_zero], (hr2 .x11).trans hx11_1, (hr2 .x12).trans hx12_1,
        (hr2 .x13).trans hx13_1, (hr2 .x14).trans hx14_1, (hr2 .x15).trans hx15_1, (hr2 .x16).trans hx16_1,
        (hr2 .x17).trans hx17_1, (hr2 .x28).trans hx28_1⟩
    · obtain ⟨s2, r2, hpc30, hm2, hr2⟩ :=
        step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by decide) hpc29) hpc29
          (by rw [hx17_1, getReg_x0]; intro h; have := congrArg BitVec.toNat h
              rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; exact hm0 this)
      exact ⟨s2, rPro.thenDo (GuardedRunsLe.of_exact r2), by simp only [hm0, ↓reduceIte]; exact hpc30,
        hm2.trans hm1, fun r hr => (hr2 r).trans (hsav1 r hr), (hr2 .x5).trans hx5_1,
        by rw [hr2 .x6, hx6_1, Nat.mul_zero, Nat.add_zero], (hr2 .x11).trans hx11_1, (hr2 .x12).trans hx12_1,
        (hr2 .x13).trans hx13_1, (hr2 .x14).trans hx14_1, (hr2 .x15).trans hx15_1, (hr2 .x16).trans hx16_1,
        (hr2 .x17).trans hx17_1, (hr2 .x28).trans hx28_1⟩
  obtain ⟨s2, ⟨stP, cyP, hstP, hcyP, rP⟩, hpc2, hm2, hsav2, hx5_2, hx6_2, hx11_2, hx12_2, hx13_2,
      hx14_2, hx15_2, hx16_2, hx17_2, hx28_2⟩ := hstep29
  obtain ⟨ν, hfstν, hCpsν, hSpecν⟩ :=
    hloop m 0 s2 0#64 (Nat.zero_add _) hpc2 (MemOnlyIn.of_mem_eq hm2 _ _) hsav2
      hx5_2 hx6_2 hx11_2 hx12_2 hx13_2 hx14_2 hx15_2 hx16_2 hx17_2 hx28_2
  let μ : ProbComp (Option (List Nat) × State × Nat × Nat) :=
    (fun t => (t.1, t.2.1, stP + t.2.2.1, cyP + t.2.2.2)) <$> ν
  refine ⟨μ, ?_, ?_, ?_⟩
  · dsimp only [μ]; rw [Functor.map_map]; exact hfstν
  · dsimp only [μ]; rw [Functor.map_map]
    have hpre := randCps_det_pre rP hCpsν
    simpa only [Function.comp_def, Functor.map_map] using hpre.mono (by omega) (by omega)
  · intro oxs sf stN cyN hmem
    dsimp only [μ] at hmem
    simp only [support_map, Set.mem_image] at hmem
    rcases hmem with ⟨⟨oxs', sf', stR, cyR⟩, hmemR, hEq⟩
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
    have hR := hSpecν oxs' sf' stR cyR hmemR
    refine ⟨hR.1, hR.2.1, hR.2.2.2.1, ?_⟩
    cases oxs' with
    | none => exact hR.2.2.2.2
    | some xs =>
      obtain ⟨hlen, hall, hret⟩ := hR.2.2.2.2
      refine ⟨hlen, fun j hj => by simpa only [Nat.zero_add] using hall j hj, ?_⟩
      simpa only [ne_eq, not_true_eq_false, false_or] using hret

end Submission.Tower
