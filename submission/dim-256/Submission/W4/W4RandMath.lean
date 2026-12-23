import Submission.W4.W4BabaiMath
import Submission.W4Math.W4BirthdayVCVio
import Submission.W4Math.W4BitonicSort
import Submission.W4Math.W4CleanD
import Submission.W4Math.W4FastCert

/-!
# Wave-4 Randomized Engine Pure Math (`Submission/W4/W4RandMath.lean`)

Pure mathematical foundations for `W4ExecutionRand.lean`:
1. **`RandCps` compositional combinators** (`randCps_bind_map`, `randCps_det_pre`, `randCps_det_post`,
   `randCps_congr_comp`, `drawSeed6_support_masked`).
2. **5-Word Key Lexicographic Order (`key5Cmp`)**: exact equivalence with `key5ToNat`.
3. **Iterative Bitonic Sort Equivalence (`iterBitonicSort_eq_bitonicSort`)**: exact proof that the
   in-place `(k = 2^s, j = 2^r, i = 0..2^m-1)` RV64IM loop equals `W4BitonicSort.bitonicSort`.
4. **256-Bit Query Counter (`qcnt256Val`)**: initialization, zero-test (`OR`), and 4-limb borrow decrement.
5. **Birthday Probability & `W4PrefixCert` → `HermiteShortVector` Glue**:
   - `w4_birthday_prob_ge_99_100` (`Pr[detectCollision ≠ none] ≥ 99/100`)
   - `w4_collision_implies_hermite` (`W4PrefixCert` + Babai collision → `HermiteShortVector`).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace HermiteSVP.W4.RandMath

open scoped ENNReal BigOperators
open OracleComp
open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll ControlLoop64
open HermiteSVP.Bkz HermiteSVP.Bkz.DualSvp HermiteSVP.Bkz.SlideDualBridge HermiteSVP.Bkz.W3MathBridge
open HermiteSVP.W4.Encode HermiteSVP.W4.Layout HermiteSVP.W4.Program HermiteSVP.W4.ExecutionEscape
open HermiteSVP.W4.Log2DrawMath HermiteSVP.W4.BirthdayVCVio HermiteSVP.W4.BitonicSort
open HermiteSVP.W4.BabaiSoundness HermiteSVP.W4.RandBkzBridge HermiteSVP.W4.CleanD HermiteSVP.W4.FastCert
open HermiteSVP.W4.FarkasVerifier HermiteSVP.W4.PolyBridge HermiteSVP.W4.StrassenCertCheck
open HermiteSVP.W4.ExecutionPrep HermiteSVP.W4.BabaiMath

/-! ## Section 1: `RandCps` Compositional Combinators & `drawSeed6` Support -/

/-- Monadic composition of `RandCps` over arbitrary `ProbComp α` and `ProbComp β` without requiring
state injectivity! -/
theorem randCps_bind_map {α β : Type} {img : Image} {regs : Option MemoryRegions}
    {s0 : State} {m1 : ProbComp α} {run1 : α → State × Nat × Nat} {st1 cy1 : Nat}
    (h1 : RandCps img regs s0 (run1 <$> m1) st1 cy1)
    {m2 : ProbComp β} {run2 : α → β → State × Nat × Nat} {st2 cy2 : Nat}
    (h2 : ∀ a ∈ support m1, RandCps img regs (run1 a).1 (run2 a <$> m2) st2 cy2) :
    RandCps img regs s0
      ((fun ab : α × β =>
          ((run2 ab.1 ab.2).1, (run1 ab.1).2.1 + (run2 ab.1 ab.2).2.1, (run1 ab.1).2.2 + (run2 ab.1 ab.2).2.2)) <$>
        (do let a ← m1; let b ← m2; pure (a, b)))
      (st1 + st2) (cy1 + cy2) := by
  refine ⟨?_, ?_⟩
  · intro res hres
    simp only [support_map, support_bind, support_pure, Set.mem_image, Set.mem_iUnion, Set.mem_singleton_iff] at hres
    rcases hres with ⟨⟨a, b⟩, ⟨a', ha', b', hb', heq⟩, rfl⟩
    injection heq with hA hB; subst hA; subst hB
    have hb1 := h1.1 (run1 a) (by simp only [support_map, Set.mem_image]; exact ⟨a, ha', rfl⟩)
    have hb2 := (h2 a ha').1 (run2 a b) (by simp only [support_map, Set.mem_image]; exact ⟨b, hb', rfl⟩)
    exact ⟨Nat.add_le_add hb1.1 hb2.1, Nat.add_le_add hb1.2 hb2.2⟩
  · intro totalSteps hle
    refine (h1.2 totalSteps (by omega)).trans ?_
    simp only [bind_map_left, bind_assoc, pure_bind]
    refine ProbEq.bind_congr_right m1 _ _ fun a ha => ?_
    have hb1 := h1.1 (run1 a) (by simp only [support_map, Set.mem_image]; exact ⟨a, ha, rfl⟩)
    have hstep2 := (h2 a ha).2 (totalSteps - (run1 a).2.1) (by omega)
    have hmap := hstep2.map (fun r : Execution => r.charge (run1 a).2.2)
    simp only [map_eq_bind_pure_comp, bind_map_left, bind_assoc, pure_bind, Function.comp_apply] at hmap ⊢
    refine hmap.trans ?_
    refine ProbEq.bind_congr_right m2 _ _ fun b _ => ?_
    apply ProbEq.of_eq
    have hsub : totalSteps - (run1 a).2.1 - (run2 a b).2.1 = totalSteps - ((run1 a).2.1 + (run2 a b).2.1) := by omega
    rw [hsub]
    congr 1; funext r
    simp only [Function.comp_apply, Riscv.Execution.charge]
    congr 1; congr 1; omega

/-- Prepend a deterministic `Cps` prefix before a `RandCps` computation! -/
theorem randCps_det_pre {α : Type} {img : Image} {regs : Option MemoryRegions}
    {s0 s1 : State} {st0 cy0 st1 cy1 : Nat} {m : ProbComp α} {run : α → State × Nat × Nat}
    (hpre : Cps img regs s0 s1 st0 cy0)
    (h1 : RandCps img regs s1 (run <$> m) st1 cy1) :
    RandCps img regs s0
      ((fun a => ((run a).1, st0 + (run a).2.1, cy0 + (run a).2.2)) <$> m) (st0 + st1) (cy0 + cy1) := by
  refine ⟨?_, ?_⟩
  · intro res hres
    simp only [support_map, Set.mem_image] at hres
    rcases hres with ⟨a, ha, rfl⟩
    have hb := h1.1 (run a) (by simp only [support_map, Set.mem_image]; exact ⟨a, ha, rfl⟩)
    exact ⟨Nat.add_le_add_left hb.1 st0, Nat.add_le_add_left hb.2 cy0⟩
  · intro totalSteps hle
    have hsplit : totalSteps = st0 + (totalSteps - st0) := by omega
    have hdet : ProbEq (executeRandomized img totalSteps s0 regs)
        ((fun r : Execution => r.charge cy0) <$> executeRandomized img (totalSteps - st0) s1 regs) := by
      apply ProbEq.of_eq
      conv_lhs => rw [hsplit]
      exact executeRandomized_of_cps hpre
    refine hdet.trans ?_
    have hmap := (h1.2 (totalSteps - st0) (by omega)).map (fun r : Execution => r.charge cy0)
    simp only [map_eq_bind_pure_comp, bind_map_left, bind_assoc, pure_bind, Function.comp_apply] at hmap ⊢
    refine hmap.trans ?_
    refine ProbEq.bind_congr_right m _ _ fun a _ => ?_
    apply ProbEq.of_eq
    have hsub : totalSteps - st0 - (run a).2.1 = totalSteps - (st0 + (run a).2.1) := by omega
    rw [hsub]
    congr 1; funext r
    simp only [Function.comp_apply, Riscv.Execution.charge]
    congr 1; congr 1; omega

/-- Append a deterministic `Cps` suffix (possibly depending on `a`) after a `RandCps` computation! -/
theorem randCps_det_post {α : Type} {img : Image} {regs : Option MemoryRegions}
    {s0 : State} {m : ProbComp α} {run : α → State × Nat × Nat} {st1 cy1 st2 cy2 : Nat}
    (h1 : RandCps img regs s0 (run <$> m) st1 cy1)
    {post : α → State × Nat × Nat}
    (hpost : ∀ a ∈ support m, Cps img regs (run a).1 (post a).1 (post a).2.1 (post a).2.2 ∧
      (post a).2.1 ≤ st2 ∧ (post a).2.2 ≤ cy2) :
    RandCps img regs s0
      ((fun a => ((post a).1, (run a).2.1 + (post a).2.1, (run a).2.2 + (post a).2.2)) <$> m)
      (st1 + st2) (cy1 + cy2) := by
  refine ⟨?_, ?_⟩
  · intro res hres
    simp only [support_map, Set.mem_image] at hres
    rcases hres with ⟨a, ha, rfl⟩
    have hb1 := h1.1 (run a) (by simp only [support_map, Set.mem_image]; exact ⟨a, ha, rfl⟩)
    have hb2 := hpost a ha
    exact ⟨Nat.add_le_add hb1.1 hb2.2.1, Nat.add_le_add hb1.2 hb2.2.2⟩
  · intro totalSteps hle
    refine (h1.2 totalSteps (by omega)).trans ?_
    simp only [bind_map_left]
    refine ProbEq.bind_congr_right m _ _ fun a ha => ?_
    have hb1 := h1.1 (run a) (by simp only [support_map, Set.mem_image]; exact ⟨a, ha, rfl⟩)
    have hb2 := hpost a ha
    apply ProbEq.of_eq
    have hsplit : totalSteps - (run a).2.1 = (post a).2.1 + (totalSteps - ((run a).2.1 + (post a).2.1)) := by omega
    conv_lhs => rw [hsplit, executeRandomized_of_cps hb2.1]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    congr 1; funext r
    simp only [Function.comp_apply, Riscv.Execution.charge]
    congr 1; congr 1; omega

/-- Every 6-word seed in the support of `drawSeed6 eBits` is masked (`seedMasked eBits z`). -/
theorem drawSeed6_support_masked (eBits : Nat) :
    ∀ z ∈ support (drawSeed6 eBits), seedMasked eBits z := by
  intro z hz
  unfold drawSeed6 at hz
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
  rcases hz with ⟨w0, _, w1, _, w2, _, w3, _, w4, _, w5, _, rfl⟩
  intro u
  fin_cases u <;> simp only [BitVec.and_assoc, BitVec.and_self]

/-- Support of `m.replicate n`: every list in support has length `n` and all elements in `support m`. -/
theorem mem_support_replicate {α : Type} (m : ProbComp α) (n : Nat) {l : List α}
    (hl : l ∈ support (m.replicate n)) : l.length = n ∧ ∀ x ∈ l, x ∈ support m := by
  induction n generalizing l with
  | zero =>
    simp only [OracleComp.replicate, List.replicate, support_pure, Set.mem_singleton_iff] at hl
    subst hl; exact ⟨rfl, fun _ hx => by cases hx⟩
  | succ n ih =>
    simp only [OracleComp.replicate, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hl
    rcases hl with ⟨x, hx, xs, hxs, rfl⟩
    obtain ⟨hlen, hall⟩ := ih hxs
    refine ⟨by simp [hlen], fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hx
    · exact hall y hy'

/-! ## Section 2: 5-Word Key Lexicographic Comparison (`key5Cmp`) -/

/-- Exact 5-word lexicographic comparator (word 4 down to word 0):
`0` = equal, `1` = strictly less, `2` = strictly greater. -/
def key5Cmp (a b : Fin 5 → Word) : Nat :=
  if (a 4) ≠ (b 4) then if (a 4).toNat < (b 4).toNat then 1 else 2
  else if (a 3) ≠ (b 3) then if (a 3).toNat < (b 3).toNat then 1 else 2
  else if (a 2) ≠ (b 2) then if (a 2).toNat < (b 2).toNat then 1 else 2
  else if (a 1) ≠ (b 1) then if (a 1).toNat < (b 1).toNat then 1 else 2
  else if (a 0) ≠ (b 0) then if (a 0).toNat < (b 0).toNat then 1 else 2
  else 0

private theorem nat_lex_lt {a1 b1 a2 b2 M : Nat} (ha1 : a1 < M) (ha2 : a2 < M) :
    a1 + b1 * M < a2 + b2 * M ↔ b1 < b2 ∨ (b1 = b2 ∧ a1 < a2) := by
  constructor
  · intro h
    by_cases hlt : b1 < b2
    · exact Or.inl hlt
    · by_cases heq : b1 = b2
      · subst heq; exact Or.inr ⟨rfl, by omega⟩
      · exfalso
        have hge : b2 + 1 ≤ b1 := by omega
        have hmul : (b2 + 1) * M ≤ b1 * M := Nat.mul_le_mul_right M hge
        have hring : (b2 + 1) * M = b2 * M + M := by ring
        omega
  · rintro (hlt | ⟨rfl, hlt⟩)
    · have hge : b1 + 1 ≤ b2 := by omega
      have hmul : (b1 + 1) * M ≤ b2 * M := Nat.mul_le_mul_right M hge
      have hring : (b1 + 1) * M = b1 * M + M := by ring
      omega
    · omega

private theorem key5ToNat_horner (k : Fin 5 → Word) :
    key5ToNat k = (k 0).toNat + ((k 1).toNat + ((k 2).toNat + ((k 3).toNat + (k 4).toNat * 2 ^ 64) * 2 ^ 64) * 2 ^ 64) * 2 ^ 64 := by
  unfold key5ToNat; rw [Fin.sum_univ_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 by rfl, show (4 : Fin 5).val = 4 by rfl,
    Nat.mul_zero, Nat.pow_zero, Nat.mul_one, show 64 * 1 = 64 by rfl,
    show 2 ^ (64 * 2) = 2 ^ 64 * 2 ^ 64 by rw [← Nat.pow_add],
    show 2 ^ (64 * 3) = 2 ^ 64 * 2 ^ 64 * 2 ^ 64 by rw [← Nat.pow_add, ← Nat.pow_add],
    show 2 ^ (64 * 4) = 2 ^ 64 * 2 ^ 64 * 2 ^ 64 * 2 ^ 64 by rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]]
  ring

private theorem key5ToNat_lt_iff_lex (a b : Fin 5 → Word) :
    key5ToNat a < key5ToNat b ↔
      (a 4).toNat < (b 4).toNat ∨
      ((a 4) = (b 4) ∧ ((a 3).toNat < (b 3).toNat ∨
      ((a 3) = (b 3) ∧ ((a 2).toNat < (b 2).toNat ∨
      ((a 2) = (b 2) ∧ ((a 1).toNat < (b 1).toNat ∨
      ((a 1) = (b 1) ∧ (a 0).toNat < (b 0).toNat))))))) := by
  rw [key5ToNat_horner a, key5ToNat_horner b]
  have hM : 0 < 2 ^ 64 := Nat.two_pow_pos 64
  have hi4 : ∀ x y, x + y * 2 ^ 64 = (b 3).toNat + (b 4).toNat * 2 ^ 64 →
      x < 2 ^ 64 → x = (b 3).toNat ∧ y = (b 4).toNat := fun x y heq hx => by
    have hm := congrArg (· % 2 ^ 64) heq
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (b 3).isLt] at hm
    subst hm; exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hM (by omega)⟩
  rw [nat_lex_lt (a 0).isLt (b 0).isLt, nat_lex_lt (a 1).isLt (b 1).isLt,
      nat_lex_lt (a 2).isLt (b 2).isLt, nat_lex_lt (a 3).isLt (b 3).isLt]
  have heq_iff : ∀ u v : Word, u.toNat = v.toNat ↔ u = v := fun u v =>
    ⟨BitVec.eq_of_toNat_eq, congrArg BitVec.toNat⟩
  have h4_eq : ((a 3).toNat + (a 4).toNat * 2 ^ 64 = (b 3).toNat + (b 4).toNat * 2 ^ 64) ↔ (a 4 = b 4 ∧ a 3 = b 3) := by
    constructor
    · intro h; obtain ⟨e3, e4⟩ := hi4 _ _ h (a 3).isLt; exact ⟨BitVec.eq_of_toNat_eq e4, BitVec.eq_of_toNat_eq e3⟩
    · rintro ⟨h4', h3'⟩; rw [h4', h3']
  have h3_eq : ((a 2).toNat + ((a 3).toNat + (a 4).toNat * 2 ^ 64) * 2 ^ 64 =
      (b 2).toNat + ((b 3).toNat + (b 4).toNat * 2 ^ 64) * 2 ^ 64) ↔ (a 4 = b 4 ∧ a 3 = b 3 ∧ a 2 = b 2) := by
    constructor
    · intro h
      have hm := congrArg (· % 2 ^ 64) h
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (a 2).isLt, Nat.mod_eq_of_lt (b 2).isLt] at hm
      have e2 := BitVec.eq_of_toNat_eq hm
      have hrest := Nat.eq_of_mul_eq_mul_right hM (Nat.add_left_cancel (hm ▸ h))
      obtain ⟨e4, e3⟩ := h4_eq.mp hrest
      exact ⟨e4, e3, e2⟩
    · rintro ⟨e4, e3, e2⟩; rw [e4, e3, e2]
  have h2_eq : ((a 1).toNat + ((a 2).toNat + ((a 3).toNat + (a 4).toNat * 2 ^ 64) * 2 ^ 64) * 2 ^ 64 =
      (b 1).toNat + ((b 2).toNat + ((b 3).toNat + (b 4).toNat * 2 ^ 64) * 2 ^ 64) * 2 ^ 64) ↔
      (a 4 = b 4 ∧ a 3 = b 3 ∧ a 2 = b 2 ∧ a 1 = b 1) := by
    constructor
    · intro h
      have hm := congrArg (· % 2 ^ 64) h
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (a 1).isLt, Nat.mod_eq_of_lt (b 1).isLt] at hm
      have e1 := BitVec.eq_of_toNat_eq hm
      have hrest := Nat.eq_of_mul_eq_mul_right hM (Nat.add_left_cancel (hm ▸ h))
      obtain ⟨e4, e3, e2⟩ := h3_eq.mp hrest
      exact ⟨e4, e3, e2, e1⟩
    · rintro ⟨e4, e3, e2, e1⟩; rw [e4, e3, e2, e1]
  rw [h4_eq, h3_eq, h2_eq, heq_iff (a 4) (b 4)]
  constructor
  · rintro ((((h4 | ⟨e4, h3⟩) | ⟨⟨e4, e3⟩, h2⟩) | ⟨⟨e4, e3, e2⟩, h1⟩) | ⟨⟨e4, e3, e2, e1⟩, h0⟩)
    · exact Or.inl h4
    · exact Or.inr ⟨e4, Or.inl h3⟩
    · exact Or.inr ⟨e4, Or.inr ⟨e3, Or.inl h2⟩⟩
    · exact Or.inr ⟨e4, Or.inr ⟨e3, Or.inr ⟨e2, Or.inl h1⟩⟩⟩
    · exact Or.inr ⟨e4, Or.inr ⟨e3, Or.inr ⟨e2, Or.inr ⟨e1, h0⟩⟩⟩⟩
  · rintro (h4 | ⟨e4, h3 | ⟨e3, h2 | ⟨e2, h1 | ⟨e1, h0⟩⟩⟩⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl h4)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨e4, h3⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨⟨e4, e3⟩, h2⟩))
    · exact Or.inl (Or.inr ⟨⟨e4, e3, e2⟩, h1⟩)
    · exact Or.inr ⟨⟨e4, e3, e2, e1⟩, h0⟩

theorem key5Cmp_spec (a b : Fin 5 → Word) :
    (key5Cmp a b = 0 ↔ key5ToNat a = key5ToNat b) ∧
    (key5Cmp a b = 1 ↔ key5ToNat a < key5ToNat b) ∧
    (key5Cmp a b = 2 ↔ key5ToNat b < key5ToNat a) := by
  have hlt := key5ToNat_lt_iff_lex a b
  have hgt := key5ToNat_lt_iff_lex b a
  have hne_iff : ∀ u v : Word, u ≠ v ↔ u.toNat < v.toNat ∨ v.toNat < u.toNat := fun u v => by
    constructor
    · intro h; rcases Nat.lt_trichotomy u.toNat v.toNat with h1 | h2 | h3
      · exact Or.inl h1
      · exact absurd (BitVec.eq_of_toNat_eq h2) h
      · exact Or.inr h3
    · rintro (h1 | h2) heq <;> subst heq <;> omega
  unfold key5Cmp
  by_cases h4 : a 4 ≠ b 4
  · rw [ite_eq_left h4]; by_cases l4 : (a 4).toNat < (b 4).toNat
    · rw [ite_eq_left l4]; have h := hlt.mpr (Or.inl l4); exact ⟨by omega, by omega, by omega⟩
    · rw [ite_eq_right l4]
      have g4 : (b 4).toNat < (a 4).toNat := ((hne_iff _ _).mp h4).resolve_left l4
      have h := hgt.mpr (Or.inl g4); exact ⟨by omega, by omega, by omega⟩
  · push Not at h4; rw [ite_eq_right (not_not.mpr h4)]
    by_cases h3 : a 3 ≠ b 3
    · rw [ite_eq_left h3]; by_cases l3 : (a 3).toNat < (b 3).toNat
      · rw [ite_eq_left l3]; have h := hlt.mpr (Or.inr ⟨h4, Or.inl l3⟩); exact ⟨by omega, by omega, by omega⟩
      · rw [ite_eq_right l3]
        have g3 : (b 3).toNat < (a 3).toNat := ((hne_iff _ _).mp h3).resolve_left l3
        have h := hgt.mpr (Or.inr ⟨h4.symm, Or.inl g3⟩); exact ⟨by omega, by omega, by omega⟩
    · push Not at h3; rw [ite_eq_right (not_not.mpr h3)]
      by_cases h2 : a 2 ≠ b 2
      · rw [ite_eq_left h2]; by_cases l2 : (a 2).toNat < (b 2).toNat
        · rw [ite_eq_left l2]; have h := hlt.mpr (Or.inr ⟨h4, Or.inr ⟨h3, Or.inl l2⟩⟩); exact ⟨by omega, by omega, by omega⟩
        · rw [ite_eq_right l2]
          have g2 : (b 2).toNat < (a 2).toNat := ((hne_iff _ _).mp h2).resolve_left l2
          have h := hgt.mpr (Or.inr ⟨h4.symm, Or.inr ⟨h3.symm, Or.inl g2⟩⟩); exact ⟨by omega, by omega, by omega⟩
      · push Not at h2; rw [ite_eq_right (not_not.mpr h2)]
        by_cases h1 : a 1 ≠ b 1
        · rw [ite_eq_left h1]; by_cases l1 : (a 1).toNat < (b 1).toNat
          · rw [ite_eq_left l1]; have h := hlt.mpr (Or.inr ⟨h4, Or.inr ⟨h3, Or.inr ⟨h2, Or.inl l1⟩⟩⟩); exact ⟨by omega, by omega, by omega⟩
          · rw [ite_eq_right l1]
            have g1 : (b 1).toNat < (a 1).toNat := ((hne_iff _ _).mp h1).resolve_left l1
            have h := hgt.mpr (Or.inr ⟨h4.symm, Or.inr ⟨h3.symm, Or.inr ⟨h2.symm, Or.inl g1⟩⟩⟩); exact ⟨by omega, by omega, by omega⟩
        · push Not at h1; rw [ite_eq_right (not_not.mpr h1)]
          by_cases h0 : a 0 ≠ b 0
          · rw [ite_eq_left h0]; by_cases l0 : (a 0).toNat < (b 0).toNat
            · rw [ite_eq_left l0]; have h := hlt.mpr (Or.inr ⟨h4, Or.inr ⟨h3, Or.inr ⟨h2, Or.inr ⟨h1, l0⟩⟩⟩⟩); exact ⟨by omega, by omega, by omega⟩
            · rw [ite_eq_right l0]
              have g0 : (b 0).toNat < (a 0).toNat := ((hne_iff _ _).mp h0).resolve_left l0
              have h := hgt.mpr (Or.inr ⟨h4.symm, Or.inr ⟨h3.symm, Or.inr ⟨h2.symm, Or.inr ⟨h1.symm, g0⟩⟩⟩⟩); exact ⟨by omega, by omega, by omega⟩
          · push Not at h0; rw [ite_eq_right (not_not.mpr h0)]
            have hab : a = b := by funext w; fin_cases w <;> assumption
            subst hab; exact ⟨by simp, by simp, by simp⟩

/-! ## Section 3: Iterative Bitonic Sort Equivalence (`iterBitonicSort_eq_bitonicSort`) -/

/-- Exact partner index `t ^^^ 2^r` staying within `Fin (2^m)` for `r < m`. -/
private theorem xor_two_pow_lt {m r t : Nat} (hr : r < m) (ht : t < 2 ^ m) : t ^^^ 2 ^ r < 2 ^ m :=
  Nat.xor_lt_two_pow ht (Nat.pow_lt_pow_right (by decide) hr)

private theorem testBit_two_pow_and_eq_zero {t s : Nat} :
    ((t &&& 2 ^ s) == 0) = !t.testBit s := by
  have h1 : (t &&& 2 ^ s) = if t.testBit s then 2 ^ s else 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hi : s = i
    · subst hi; cases ht : t.testBit s <;> simp [Nat.testBit_two_pow]
    · cases ht : t.testBit s <;> simp [Nat.testBit_two_pow, hi]
  rw [h1]
  cases ht : t.testBit s
  · simp
  · simp [Nat.ne_of_gt (Nat.two_pow_pos s)]

private theorem two_pow_succ_eq (m : Nat) : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
  rw [Nat.pow_succ, Nat.mul_two]

private theorem nat_xor_eq_add_of_and_eq_zero : ∀ a b : Nat, a &&& b = 0 → a ^^^ b = a + b := by
  intro a b
  have hmain : ∀ n a b : Nat, a + b ≤ n → a &&& b = 0 → a ^^^ b = a + b := by
    intro n; induction n with
    | zero =>
      intro a b h _
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0; rfl
    | succ n ih =>
      intro a b hle hand
      by_cases ha : a = 0
      · subst ha; simp
      · by_cases hb : b = 0
        · subst hb; simp
        · have hand0 : (a &&& b).testBit 0 = false := by rw [hand, Nat.zero_testBit]
          rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at hand0
          have hmod_lt : a % 2 + b % 2 < 2 := by
            rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
            rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1 <;> simp_all
          have hand_div : (a / 2) &&& (b / 2) = 0 := by
            apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two, Nat.zero_testBit]
            have := congrArg (fun x => x.testBit (k + 1)) hand
            rwa [Nat.testBit_and, Nat.zero_testBit] at this
          have hih := ih (a / 2) (b / 2) (by omega) hand_div
          have hdiv_xor : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
            apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_div_two, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_div_two, Nat.testBit_div_two]
          have hmod_xor : (a ^^^ b) % 2 = a % 2 + b % 2 := by
            have h0 : (a ^^^ b).testBit 0 = (a.testBit 0 ^^ b.testBit 0) := Nat.testBit_xor a b 0
            rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at h0
            rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
            rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1 <;>
            rcases Nat.mod_two_eq_zero_or_one (a ^^^ b) with hx0 | hx1 <;> simp_all
          have hdm := Nat.div_add_mod (a ^^^ b) 2
          have hdma := Nat.div_add_mod a 2
          have hdmb := Nat.div_add_mod b 2
          omega
  exact hmain (a + b) a b le_rfl

private theorem xor_two_pow_eq_add_or_sub {t r : Nat} :
    (t.testBit r = false → t ^^^ 2 ^ r = t + 2 ^ r) ∧
    (t.testBit r = true → 2 ^ r ≤ t ∧ t ^^^ 2 ^ r = t - 2 ^ r) := by
  have hband := nat_xor_eq_add_of_and_eq_zero
  constructor
  · intro hf
    have h0 : t &&& 2 ^ r = 0 := by
      have := testBit_two_pow_and_eq_zero (t := t) (s := r); rw [hf] at this; simpa using this
    exact hband t (2 ^ r) h0
  · intro ht
    have h1 : (t / 2 ^ r) % 2 = 1 := by
      have := Nat.testBit_eq_decide_div_mod_eq (x := t) (i := r); rw [ht] at this; simpa using this
    have hpos : 1 ≤ t / 2 ^ r := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at h1; norm_num at h1)
    have hge : 2 ^ r ≤ t := by
      have := Nat.mul_le_mul_right (2 ^ r) hpos
      have hdm := Nat.div_add_mod t (2 ^ r)
      rw [Nat.one_mul, Nat.mul_comm] at this; omega
    have hf : (t - 2 ^ r).testBit r = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hsub : (t - 2 ^ r) / 2 ^ r = t / 2 ^ r - 1 := by
        have hdm := Nat.div_add_mod t (2 ^ r)
        have heq : t - 2 ^ r = (t / 2 ^ r - 1) * 2 ^ r + t % 2 ^ r := by
          have : (t / 2 ^ r - 1) * 2 ^ r + 2 ^ r = t / 2 ^ r * 2 ^ r := by
            rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (by have := Nat.mul_le_mul_right (2 ^ r) hpos; omega)]
          rw [Nat.mul_comm] at hdm; omega
        rw [heq, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos r), Nat.div_eq_of_lt (Nat.mod_lt t (Nat.two_pow_pos r)), Nat.add_zero]
      rw [hsub]; simp [show (t / 2 ^ r - 1) % 2 ≠ 1 by omega]
    have h0 : (t - 2 ^ r) &&& 2 ^ r = 0 := by
      have := testBit_two_pow_and_eq_zero (t := t - 2 ^ r) (s := r); rw [hf] at this; simpa using this
    have hxor := hband (t - 2 ^ r) (2 ^ r) h0
    rw [Nat.sub_add_cancel hge] at hxor
    refine ⟨hge, ?_⟩
    conv_lhs => rw [← hxor]
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- Single parallel compare-exchange pass at block size `2^s` and stride `2^r` (`r < s ≤ m`),
with optional outer direction inversion `flip` (used to handle `bitonicSort _ _ false` uniformly!). -/
def bitonicPass {α : Type} (le : α → α → Bool) (m s r : Nat) (hr : r < m) (flip : Bool)
    (a : Fin (2 ^ m) → α) : Fin (2 ^ m) → α := fun t =>
  let p : Fin (2 ^ m) := ⟨t.val ^^^ 2 ^ r, xor_two_pow_lt hr t.isLt⟩
  let asc := if flip then ((t.val &&& 2 ^ s) != 0) else ((t.val &&& 2 ^ s) == 0)
  if t.val < p.val then
    if (if asc then !le (a t) (a p) else !le (a p) (a t)) then a p else a t
  else
    if (if asc then !le (a p) (a t) else !le (a t) (a p)) then a p else a t

/-- Inner `j`-loop of Bitonic Sort: applies `bitonicPass` for `r = jLog - 1, ..., 0`. -/
def bitonicStage {α : Type} (le : α → α → Bool) (m s : Nat) (flip : Bool) :
    (jLog : Nat) → (jLog ≤ m) → (Fin (2 ^ m) → α) → (Fin (2 ^ m) → α)
  | 0, _, a => a
  | r + 1, hr, a => bitonicStage le m s flip r (by omega) (bitonicPass le m s r (by omega) flip a)

/-- Outer `k`-loop of Bitonic Sort: applies `bitonicStage` for `s = 1, ..., kMax`. -/
def iterBitonicPrefix {α : Type} (le : α → α → Bool) (m : Nat) :
    (kMax : Nat) → (kMax ≤ m) → (Fin (2 ^ m) → α) → (Fin (2 ^ m) → α)
  | 0, _, a => a
  | s + 1, hs, a => bitonicStage le m (s + 1) false (s + 1) hs (iterBitonicPrefix le m s (by omega) a)

/-- Full iterative Bitonic Sort matching `segW4_BIT_K_LOOP` / `J_LOOP` / `I_LOOP`! -/
def iterBitonicSort {α : Type} (le : α → α → Bool) (m : Nat) (a : Fin (2 ^ m) → α) : Fin (2 ^ m) → α :=
  iterBitonicPrefix le m m le_rfl a

private theorem bitonicPass_split_halves {α : Type} (le : α → α → Bool) {m s r : Nat}
    (hs : s ≤ m) (hr : r < m) (a : Fin (2 ^ (m + 1)) → α) :
    leftHalf (bitonicPass le (m + 1) s r (by omega) false a) =
      bitonicPass le m s r hr false (leftHalf a) ∧
    rightHalf (bitonicPass le (m + 1) s r (by omega) false a) =
      bitonicPass le m s r hr (decide (s = m)) (rightHalf a) := by
  have h2m := two_pow_succ_eq m
  have hlt2m : 2 ^ r < 2 ^ m := Nat.pow_lt_pow_right (by decide) hr
  have hxor_add : ∀ u < 2 ^ m, (2 ^ m + u) ^^^ 2 ^ r = 2 ^ m + (u ^^^ 2 ^ r) := fun u hu => by
    apply Nat.eq_of_testBit_eq; intro b
    rw [Nat.testBit_xor]
    have hsum1 : (2 ^ m + u).testBit b = ((2 ^ m).testBit b ^^ u.testBit b) := by
      have h0 : 2 ^ m &&& u = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
        by_cases hi : m = i
        · subst hi; simp [Nat.testBit_lt_two_pow hu]
        · simp [hi]
      rw [← nat_xor_eq_add_of_and_eq_zero (2 ^ m) u h0, Nat.testBit_xor]
    have hu' : u ^^^ 2 ^ r < 2 ^ m := xor_two_pow_lt hr hu
    have hsum2 : (2 ^ m + (u ^^^ 2 ^ r)).testBit b = ((2 ^ m).testBit b ^^ (u ^^^ 2 ^ r).testBit b) := by
      have h0 : 2 ^ m &&& (u ^^^ 2 ^ r) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
        by_cases hi : m = i
        · subst hi; simp [Nat.testBit_lt_two_pow hu']
        · simp [hi]
      rw [← nat_xor_eq_add_of_and_eq_zero (2 ^ m) (u ^^^ 2 ^ r) h0, Nat.testBit_xor]
    rw [hsum1, hsum2, Nat.testBit_xor, Bool.xor_assoc]
  constructor
  · funext u
    unfold leftHalf bitonicPass
    simp only [Bool.false_eq_true, ↓reduceIte]
  · funext u
    unfold rightHalf bitonicPass
    dsimp only
    have hp_eq : (u.val + 2 ^ m) ^^^ 2 ^ r = (u.val ^^^ 2 ^ r) + 2 ^ m := by
      rw [Nat.add_comm u.val (2 ^ m), Nat.add_comm (u.val ^^^ 2 ^ r) (2 ^ m)]; exact hxor_add u.val u.isLt
    have hlt_iff : (u.val + 2 ^ m < (u.val + 2 ^ m) ^^^ 2 ^ r) ↔ (u.val < u.val ^^^ 2 ^ r) := by
      rw [hp_eq]; omega
    have hand_eq : (((u.val + 2 ^ m) &&& 2 ^ s) == 0) =
        if decide (s = m) then ((u.val &&& 2 ^ s) != 0) else ((u.val &&& 2 ^ s) == 0) := by
      rw [testBit_two_pow_and_eq_zero]
      have h0 : 2 ^ m &&& u.val = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
        by_cases hi : m = i
        · subst hi; simp [Nat.testBit_lt_two_pow u.isLt]
        · simp [hi]
      have hsum : u.val + 2 ^ m = 2 ^ m ^^^ u.val := (Nat.add_comm u.val (2 ^ m)).trans (nat_xor_eq_add_of_and_eq_zero (2 ^ m) u.val h0).symm
      rw [hsum, Nat.testBit_xor, Nat.testBit_two_pow]
      by_cases hsm : s = m
      · subst hsm; simp [bne, testBit_two_pow_and_eq_zero, Nat.testBit_lt_two_pow u.isLt]
      · simp [hsm, show m ≠ s by omega, testBit_two_pow_and_eq_zero]
    have hu2 : u.val + 2 ^ m < 2 ^ (m + 1) := by have := u.isLt; omega
    have hp_fin : (⟨(u.val + 2 ^ m) ^^^ 2 ^ r, xor_two_pow_lt (by omega) hu2⟩ : Fin (2 ^ (m + 1))) =
        ⟨(u.val ^^^ 2 ^ r) + 2 ^ m, by have := xor_two_pow_lt hr u.isLt; omega⟩ := Fin.ext hp_eq
    simp only [Bool.false_eq_true, ↓reduceIte, hp_fin, hand_eq]
    by_cases hlt : u.val < u.val ^^^ 2 ^ r
    · rw [ite_eq_left (hlt_iff.mpr hlt), ite_eq_left hlt]
    · rw [ite_eq_right (fun h => hlt (hlt_iff.mp h)), ite_eq_right hlt]

private theorem bitonicStage_eq_bitonicMerge {α : Type} (le : α → α → Bool) (m : Nat) (asc : Bool)
    (a : Fin (2 ^ m) → α) :
    bitonicStage le m m (!asc) m le_rfl a = bitonicMerge le m asc a := by
  induction m generalizing asc with
  | zero => rfl
  | succ m ih =>
    unfold bitonicStage bitonicMerge
    -- First pass (`r = m`) is `bitonicSplit le asc a`!
    have hpass0 : bitonicPass le (m + 1) (m + 1) m (Nat.lt_succ_self m) (!asc) a = bitonicSplit le asc a := by
      funext t
      unfold bitonicPass bitonicSplit
      have hand0 : (t.val &&& 2 ^ (m + 1)) == 0 := by
        rw [testBit_two_pow_and_eq_zero, Nat.testBit_lt_two_pow t.isLt]; rfl
      have hasc : (if !asc then ((t.val &&& 2 ^ (m + 1)) != 0) else ((t.val &&& 2 ^ (m + 1)) == 0)) = asc := by
        have h0 : t.val &&& 2 ^ (m + 1) = 0 := by simpa using hand0
        cases asc <;> simp [h0]
      rw [hasc]
      by_cases ht : t.val < 2 ^ m
      · rw [dif_pos ht]
        have hf : t.val.testBit m = false := Nat.testBit_lt_two_pow ht
        have hxor := (xor_two_pow_eq_add_or_sub (t := t.val) (r := m)).1 hf
        have hlt : t.val < t.val ^^^ 2 ^ m := by rw [hxor]; have := Nat.two_pow_pos m; omega
        rw [ite_eq_left hlt]
        have hp : (⟨t.val ^^^ 2 ^ m, xor_two_pow_lt (Nat.lt_succ_self m) t.isLt⟩ : Fin (2 ^ (m + 1))) =
            ⟨t.val + 2 ^ m, by have := two_pow_succ_eq m; omega⟩ := Fin.ext hxor
        simp only [hp]
      · rw [dif_neg ht]
        have htb : t.val.testBit m = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have h2m := two_pow_succ_eq m; have htl := t.isLt
          have hdiv : t.val / 2 ^ m = 1 := by
            have h1 : 1 ≤ t.val / 2 ^ m := by
              rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos m)]; omega
            have h2 : t.val / 2 ^ m < 2 := Nat.div_lt_of_lt_mul (by omega)
            omega
          simp [hdiv]
        have hxor := ((xor_two_pow_eq_add_or_sub (t := t.val) (r := m)).2 htb).2
        have hnotlt : ¬ t.val < t.val ^^^ 2 ^ m := by rw [hxor]; omega
        rw [ite_eq_right hnotlt]
        have hp : (⟨t.val ^^^ 2 ^ m, xor_two_pow_lt (Nat.lt_succ_self m) t.isLt⟩ : Fin (2 ^ (m + 1))) =
            ⟨t.val - 2 ^ m, by have := two_pow_succ_eq m; have := t.isLt; omega⟩ := Fin.ext hxor
        simp only [hp]
    rw [hpass0]
    -- Remaining passes (`r = m - 1 .. 0`) operate independently on `leftHalf` and `rightHalf` with constant `asc`!
    have hstage_halves : ∀ (jLog : Nat) (hj : jLog ≤ m) (x : Fin (2 ^ (m + 1)) → α),
        bitonicStage le (m + 1) (m + 1) (!asc) jLog (by omega) x =
        combineHalves (bitonicStage le m m (!asc) jLog hj (leftHalf x))
                      (bitonicStage le m m (!asc) jLog hj (rightHalf x)) := by
      intro jLog
      induction jLog with
      | zero =>
        intro _ x; funext t; unfold bitonicStage combineHalves leftHalf rightHalf
        split_ifs with h
        · rfl
        · congr 1; ext; dsimp only; omega
      | succ r ihr =>
        intro hr x
        unfold bitonicStage
        rw [ihr (by omega)]
        -- Show `leftHalf (bitonicPass (m+1) (m+1) r (!asc) x) = bitonicPass m m r (!asc) (leftHalf x)` and same for `rightHalf`!
        have hsplit : leftHalf (bitonicPass le (m + 1) (m + 1) r (by omega) (!asc) x) =
            bitonicPass le m m r (by omega) (!asc) (leftHalf x) ∧
            rightHalf (bitonicPass le (m + 1) (m + 1) r (by omega) (!asc) x) =
            bitonicPass le m m r (by omega) (!asc) (rightHalf x) := by
          have hconst : ∀ (n : Nat) (t : Fin (2 ^ n)),
              (if !asc then ((t.val &&& 2 ^ n) != 0) else ((t.val &&& 2 ^ n) == 0)) = asc := fun n t => by
            have h0 : t.val &&& 2 ^ n = 0 := by
              have := testBit_two_pow_and_eq_zero (t := t.val) (s := n)
              rw [Nat.testBit_lt_two_pow t.isLt] at this; simpa using this
            cases asc <;> simp [h0]
          have hxor_add : ∀ u < 2 ^ m, (u + 2 ^ m) ^^^ 2 ^ r = (u ^^^ 2 ^ r) + 2 ^ m := fun u hu => by
            apply Nat.eq_of_testBit_eq; intro b
            rw [Nat.testBit_xor]
            have h0 : 2 ^ m &&& u = 0 := by
              apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
              by_cases hi : m = i
              · subst hi; simp [Nat.testBit_lt_two_pow hu]
              · simp [hi]
            have hrm : r < m := by omega
            have h0' : 2 ^ m &&& (u ^^^ 2 ^ r) = 0 := by
              apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
              by_cases hi : m = i
              · subst hi; simp [Nat.testBit_lt_two_pow (xor_two_pow_lt hrm hu)]
              · simp [hi]
            have s1 : u + 2 ^ m = 2 ^ m ^^^ u := (Nat.add_comm u (2 ^ m)).trans (nat_xor_eq_add_of_and_eq_zero (2 ^ m) u h0).symm
            have s2 : (u ^^^ 2 ^ r) + 2 ^ m = 2 ^ m ^^^ (u ^^^ 2 ^ r) := (Nat.add_comm _ (2 ^ m)).trans (nat_xor_eq_add_of_and_eq_zero (2 ^ m) (u ^^^ 2 ^ r) h0').symm
            rw [s1, s2, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor, Bool.xor_assoc]
          constructor
          · funext u; unfold leftHalf bitonicPass
            dsimp only
            have hu1 : u.val < 2 ^ (m + 1) := lt_trans u.isLt (by have := two_pow_succ_eq m; have := Nat.two_pow_pos m; omega)
            rw [hconst (m + 1) ⟨u.val, hu1⟩, hconst m u]
          · funext u; unfold rightHalf bitonicPass
            dsimp only
            have hu2 : u.val + 2 ^ m < 2 ^ (m + 1) := by have := u.isLt; have := two_pow_succ_eq m; omega
            rw [hconst (m + 1) ⟨u.val + 2 ^ m, hu2⟩, hconst m u]
            have hp_eq := hxor_add u.val u.isLt
            have hlt_iff : (u.val + 2 ^ m < (u.val + 2 ^ m) ^^^ 2 ^ r) ↔ (u.val < u.val ^^^ 2 ^ r) := by rw [hp_eq]; omega
            have hp_fin : (⟨(u.val + 2 ^ m) ^^^ 2 ^ r, xor_two_pow_lt (by omega) hu2⟩ : Fin (2 ^ (m + 1))) =
                ⟨(u.val ^^^ 2 ^ r) + 2 ^ m, by have := xor_two_pow_lt (by omega : r < m) u.isLt; have := two_pow_succ_eq m; omega⟩ := Fin.ext hp_eq
            simp only [hp_fin]
            by_cases hlt : u.val < u.val ^^^ 2 ^ r
            · rw [ite_eq_left (hlt_iff.mpr hlt), ite_eq_left hlt]
            · rw [ite_eq_right (fun h => hlt (hlt_iff.mp h)), ite_eq_right hlt]
        rw [hsplit.1, hsplit.2]
    rw [hstage_halves m le_rfl, ih asc, ih asc]

/-- **Master Iterative Bitonic Sort Theorem**: `iterBitonicSort le m a = bitonicSort le m true a`! -/
theorem iterBitonicSort_eq_bitonicSort {α : Type} (le : α → α → Bool) (m : Nat)
    (a : Fin (2 ^ m) → α) :
    iterBitonicSort le m a = bitonicSort le m true a := by
  -- Prove a stronger statement for `iterBitonicPrefix`:
  -- `iterBitonicPrefix le m m a = bitonicSort le m true a` AND for `s ≤ m`, `iterBitonicPrefix` splits cleanly across halves!
  have hpref_split : ∀ (m s : Nat) (hs : s ≤ m) (x : Fin (2 ^ (m + 1)) → α),
      leftHalf (iterBitonicPrefix le (m + 1) s (by omega) x) = iterBitonicPrefix le m s hs (leftHalf x) ∧
      rightHalf (iterBitonicPrefix le (m + 1) s (by omega) x) =
        if s = m then
          bitonicStage le m m true m le_rfl (iterBitonicPrefix le m (m - 1) (by omega) (rightHalf x))
        else iterBitonicPrefix le m s hs (rightHalf x) := by
    intro m s
    induction s with
    | zero =>
      intro _ x; refine ⟨rfl, ?_⟩
      by_cases hm0 : 0 = m
      · subst hm0; rfl
      · rw [ite_eq_right hm0]; rfl
    | succ s ih =>
      intro hs x
      have hst_split : ∀ (jLog : Nat) (hj : jLog ≤ m) (y : Fin (2 ^ (m + 1)) → α),
          leftHalf (bitonicStage le (m + 1) (s + 1) false jLog (by omega) y) =
            bitonicStage le m (s + 1) false jLog hj (leftHalf y) ∧
          rightHalf (bitonicStage le (m + 1) (s + 1) false jLog (by omega) y) =
            bitonicStage le m (s + 1) (decide (s + 1 = m)) jLog hj (rightHalf y) := by
        intro jLog; induction jLog with
        | zero => intro _ _; exact ⟨rfl, rfl⟩
        | succ r ihr =>
          intro hr y; unfold bitonicStage
          have hp := bitonicPass_split_halves le hs (by omega : r < m) y
          have h1 := ihr (by omega) (bitonicPass le (m + 1) (s + 1) r (by omega) false y)
          rw [hp.1, hp.2] at h1; exact h1
      have hprev := ih (by omega) x
      have hne : s ≠ m := by omega
      rw [ite_eq_right hne] at hprev
      have hst := hst_split (s + 1) hs (iterBitonicPrefix le (m + 1) s (by omega) x)
      rw [hprev.1, hprev.2] at hst
      refine ⟨by unfold iterBitonicPrefix; exact hst.1, ?_⟩
      by_cases hsm : s + 1 = m
      · rw [ite_eq_left hsm]
        have hdec : decide (s + 1 = m) = true := decide_eq_true hsm
        rw [hdec] at hst
        subst hsm
        show rightHalf (bitonicStage le (s + 1 + 1) (s + 1) false (s + 1) _ (iterBitonicPrefix le (s + 1 + 1) s _ x)) =
          bitonicStage le (s + 1) (s + 1) true (s + 1) le_rfl (iterBitonicPrefix le (s + 1) (s + 1 - 1) _ (rightHalf x))
        exact hst.2
      · rw [ite_eq_right hsm]
        have hdec : decide (s + 1 = m) = false := decide_eq_false hsm
        rw [hdec] at hst; exact hst.2
  have hmain : ∀ (m : Nat) (x : Fin (2 ^ m) → α),
      iterBitonicPrefix le m m le_rfl x = bitonicSort le m true x ∧
      (0 < m → bitonicStage le m m true m le_rfl (iterBitonicPrefix le m (m - 1) (by omega) x) = bitonicSort le m false x) := by
    intro m
    induction m with
    | zero => intro x; exact ⟨rfl, fun h => by omega⟩
    | succ m ih =>
      intro x
      have hsp := hpref_split m m le_rfl x
      rw [ite_eq_left rfl] at hsp
      have hcomb : iterBitonicPrefix le (m + 1) m (by omega) x =
          combineHalves (bitonicSort le m true (leftHalf x)) (bitonicSort le m false (rightHalf x)) := by
        funext t
        have hlr : combineHalves (leftHalf (iterBitonicPrefix le (m + 1) m (by omega) x))
            (rightHalf (iterBitonicPrefix le (m + 1) m (by omega) x)) =
            iterBitonicPrefix le (m + 1) m (by omega) x := by
          funext u; unfold combineHalves leftHalf rightHalf; split_ifs with h
          · rfl
          · congr 1; ext; dsimp only; omega
        rw [← hlr, hsp.1, hsp.2, (ih (leftHalf x)).1]
        by_cases hm0 : m = 0
        · subst hm0; rfl
        · rw [(ih (rightHalf x)).2 (by omega)]
      constructor
      · unfold iterBitonicPrefix bitonicSort
        rw [hcomb]
        simpa using bitonicStage_eq_bitonicMerge le (m + 1) true _
      · intro _
        unfold bitonicSort
        change bitonicStage le (m + 1) (m + 1) true (m + 1) le_rfl (iterBitonicPrefix le (m + 1) m (by omega) x) = _
        rw [hcomb]
        simpa using bitonicStage_eq_bitonicMerge le (m + 1) false _
  exact (hmain m a).1

/-! ## Section 4: 256-Bit Query Counter (`qcnt256Val`) -/

def qcnt256Val (w0 w1 w2 w3 : Word) : Nat :=
  w0.toNat + w1.toNat * 2 ^ 64 + w2.toNat * 2 ^ 128 + w3.toNat * 2 ^ 192

theorem qcnt256_init {T : Nat} (hT : T < 2 ^ 256) :
    qcnt256Val (BitVec.ofNat 64 ((T / 2 ^ 0) % 2 ^ 64))
               (BitVec.ofNat 64 ((T / 2 ^ 64) % 2 ^ 64))
               (BitVec.ofNat 64 ((T / 2 ^ 128) % 2 ^ 64))
               (BitVec.ofNat 64 ((T / 2 ^ 192) % 2 ^ 64)) = T := by
  unfold qcnt256Val
  simp only [BitVec.toNat_ofNat, Nat.pow_zero, Nat.div_one, Nat.mod_mod]
  have h1 := Nat.div_add_mod T (2 ^ 64)
  have h2 := Nat.div_add_mod (T / 2 ^ 64) (2 ^ 64)
  have h3 := Nat.div_add_mod (T / 2 ^ 128) (2 ^ 64)
  have hd2 : T / 2 ^ 64 / 2 ^ 64 = T / 2 ^ 128 := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have hd3 : T / 2 ^ 128 / 2 ^ 64 = T / 2 ^ 192 := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have hlt3 : T / 2 ^ 192 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hT)
  rw [Nat.mod_eq_of_lt hlt3]
  rw [hd2] at h2; rw [hd3] at h3
  have p128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← Nat.pow_add]
  have p192 : (2 : Nat) ^ 192 = 2 ^ 64 * 2 ^ 64 * 2 ^ 64 := by rw [← Nat.pow_add, ← Nat.pow_add]
  nlinarith

theorem qcnt256_or_eq_zero (w0 w1 w2 w3 : Word) :
    ((w0 ||| w1) ||| w2) ||| w3 = 0#64 ↔ qcnt256Val w0 w1 w2 w3 = 0 := by
  have hor0 : ∀ a b : Word, a ||| b = 0#64 ↔ a = 0#64 ∧ b = 0#64 := fun a b => by
    constructor
    · intro h; constructor
      · ext i hi; have := congrArg (fun x => x[i]'hi) h; simp at this; simp [this.1]
      · ext i hi; have := congrArg (fun x => x[i]'hi) h; simp at this; simp [this.2]
    · rintro ⟨rfl, rfl⟩; decide
  rw [hor0, hor0, hor0]
  unfold qcnt256Val
  constructor
  · rintro ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; decide
  · intro h
    have h0 : w0.toNat = 0 := by omega
    have h1 : w1.toNat = 0 := by omega
    have h2 : w2.toNat = 0 := by omega
    have h3 : w3.toNat = 0 := by omega
    exact ⟨⟨⟨BitVec.eq_of_toNat_eq h0, BitVec.eq_of_toNat_eq h1⟩, BitVec.eq_of_toNat_eq h2⟩, BitVec.eq_of_toNat_eq h3⟩

theorem bv_sub1_of_zero : (0#64 : Word) + signExtend12 (-1 : BitVec 12) = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide

theorem bv_sub1_of_ne_zero {w : Word} (h : w ≠ 0#64) :
    (w + signExtend12 (-1 : BitVec 12)).toNat = w.toNat - 1 := by
  have hpos : 1 ≤ w.toNat := by
    by_contra h0; push Not at h0
    exact h (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat, Nat.zero_mod]; omega))
  have hm1 : signExtend12 (-1 : BitVec 12) = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
  rw [hm1, BitVec.toNat_add, BitVec.toNat_ofNat, show (2 ^ 64 - 1) % 2 ^ 64 = 2 ^ 64 - 1 by norm_num]
  have := w.isLt; omega

theorem qcnt256_dec {w0 w1 w2 w3 : Word} (hpos : 0 < qcnt256Val w0 w1 w2 w3) :
    (w0 ≠ 0#64 → qcnt256Val (w0 + signExtend12 (-1)) w1 w2 w3 = qcnt256Val w0 w1 w2 w3 - 1) ∧
    (w0 = 0#64 → w1 ≠ 0#64 → qcnt256Val (w0 + signExtend12 (-1)) (w1 + signExtend12 (-1)) w2 w3 = qcnt256Val w0 w1 w2 w3 - 1) ∧
    (w0 = 0#64 → w1 = 0#64 → w2 ≠ 0#64 →
      qcnt256Val (w0 + signExtend12 (-1)) (w1 + signExtend12 (-1)) (w2 + signExtend12 (-1)) w3 = qcnt256Val w0 w1 w2 w3 - 1) ∧
    (w0 = 0#64 → w1 = 0#64 → w2 = 0#64 → w3 ≠ 0#64 ∧
      qcnt256Val (w0 + signExtend12 (-1)) (w1 + signExtend12 (-1)) (w2 + signExtend12 (-1)) (w3 + signExtend12 (-1)) =
        qcnt256Val w0 w1 w2 w3 - 1) := by
  unfold qcnt256Val at hpos ⊢
  have hM : (BitVec.ofNat 64 (2 ^ 64 - 1)).toNat = 2 ^ 64 - 1 := by simp only [BitVec.toNat_ofNat]; norm_num
  refine ⟨fun h0 => ?_, fun h0 h1 => ?_, fun h0 h1 h2 => ?_, fun h0 h1 h2 => ?_⟩
  · rw [bv_sub1_of_ne_zero h0]
    have : 1 ≤ w0.toNat := by by_contra ha; exact h0 (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat, Nat.zero_mod]; omega))
    omega
  · subst h0; rw [bv_sub1_of_zero, bv_sub1_of_ne_zero h1, hM]
    have : 1 ≤ w1.toNat := by by_contra ha; exact h1 (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat, Nat.zero_mod]; omega))
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add]
    have hmul : (w1.toNat - 1) * 2 ^ 64 = w1.toNat * 2 ^ 64 - 2 ^ 64 := Nat.sub_mul _ _ _
    have hle : 2 ^ 64 ≤ w1.toNat * 2 ^ 64 := Nat.le_mul_of_pos_left _ this
    omega
  · subst h0; subst h1; rw [bv_sub1_of_zero, bv_sub1_of_ne_zero h2, hM]
    have : 1 ≤ w2.toNat := by by_contra ha; exact h2 (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat, Nat.zero_mod]; omega))
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.zero_add]
    have hmul : (w2.toNat - 1) * 2 ^ 128 = w2.toNat * 2 ^ 128 - 2 ^ 128 := Nat.sub_mul _ _ _
    have hle : 2 ^ 128 ≤ w2.toNat * 2 ^ 128 := Nat.le_mul_of_pos_left _ this
    have hsum : (2 ^ 64 - 1) + (2 ^ 64 - 1) * 2 ^ 64 = 2 ^ 128 - 1 := by norm_num
    omega
  · subst h0; subst h1; subst h2
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.zero_add] at hpos ⊢
    have h3 : w3 ≠ 0#64 := by intro h; subst h; simp at hpos
    refine ⟨h3, ?_⟩
    rw [bv_sub1_of_zero, bv_sub1_of_ne_zero h3, hM]
    have : 1 ≤ w3.toNat := by by_contra ha; exact h3 (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat, Nat.zero_mod]; omega))
    have hmul : (w3.toNat - 1) * 2 ^ 192 = w3.toNat * 2 ^ 192 - 2 ^ 192 := Nat.sub_mul _ _ _
    have hle : 2 ^ 192 ≤ w3.toNat * 2 ^ 192 := Nat.le_mul_of_pos_left _ this
    have hsum : (2 ^ 64 - 1) + (2 ^ 64 - 1) * 2 ^ 64 + (2 ^ 64 - 1) * 2 ^ 128 = 2 ^ 192 - 1 := by norm_num
    omega

/-! ## Section 5: Birthday Probability (`≥ 99/100`) & `W4PrefixCert` → `HermiteShortVector` Glue -/

/-- Exact integer birthday failure-rate witness ensuring `Pr[detectCollision ≠ none] ≥ 99/100`. -/
structure W4BirthdayWitness (w4 : W4Config) where
  hmLog2_pos : 1 ≤ w4.mLog2
  hmLog2_le  : w4.mLog2 ≤ 62
  hbBits_le  : w4.bBits ≤ 320
  heBits_le  : w4.eBits ≤ 384
  htQ_lt     : w4.tQueries < 2 ^ 256
  mP         : Nat
  kP         : Nat
  rP         : Nat
  hmM        : 4 * mP ≤ 2 ^ w4.mLog2
  hkm        : 2 * 2 ^ w4.bBits ≤ kP * mP
  hkrT       : kP * rP ≤ w4.tQueries
  hfail      : (81 / 128 : ℝ≥0∞) ^ mP + (1 / 2 : ℝ≥0∞) ^ rP +
               ((2 ^ w4.mLog2 : Nat) * (2 ^ w4.mLog2 : Nat) : ℝ≥0∞) / (2 ^ w4.eBits : ℝ≥0∞) +
               ((2 ^ w4.mLog2 : Nat) * (w4.tQueries : Nat) : ℝ≥0∞) / (2 ^ w4.eBits : ℝ≥0∞) ≤ 1 / 100

/-- Converts a `List Z` of length `2^mLog2` into `Fin (2^mLog2) → Z`. -/
def listToFinTbl {Z : Type} [Inhabited Z] (mLog2 : Nat) (l : List Z) : Fin (2 ^ mLog2) → Z :=
  fun i => l.getD i.val default

theorem ofFn_listToFinTbl {Z : Type} [Inhabited Z] {mLog2 : Nat} {l : List Z} (hl : l.length = 2 ^ mLog2) :
    List.ofFn (listToFinTbl mLog2 l) = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    simp only [List.getElem_ofFn, listToFinTbl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

/-- Abstract birthday probability lift so `isDefEq` never unfolds concrete `drawSeed6` / `babaiSeedKeyNat`. -/
private theorem birthday_prob_general {Z : Type} [DecidableEq Z] [Inhabited Z]
    (drawZ : ProbComp Z) (mLog2 bBits tQ : Nat) (Q : ℝ≥0∞)
    (hQ : ∀ z0 : Z, Pr{let z ← drawZ}[z = z0] ≤ 1 / Q)
    (keyNat : Z → Nat) (hlt : ∀ z : Z, keyNat z < 2 ^ bBits)
    {mP kP rP : Nat} (hmM : 4 * mP ≤ 2 ^ mLog2) (hkm : 2 * 2 ^ bBits ≤ kP * mP) (hkrT : kP * rP ≤ tQ)
    (hfail : (81 / 128 : ℝ≥0∞) ^ mP + (1 / 2 : ℝ≥0∞) ^ rP +
        ((2 ^ mLog2 : Nat) * (2 ^ mLog2 : Nat) : ℝ≥0∞) / Q +
        ((2 ^ mLog2 : Nat) * (tQ : Nat) : ℝ≥0∞) / Q ≤ 1 / 100) :
    (99 / 100 : ℝ≥0∞) ≤
      Pr{let tbl ← drawZ.replicate (2 ^ mLog2); let qs ← drawZ.replicate tQ}[(detectCollision mLog2 keyNat (listToFinTbl mLog2 tbl) qs).isSome = true] := by
  let keyFin : Z → Fin (2 ^ bBits) := fun z => ⟨keyNat z, hlt z⟩
  have hcol_le : Pr{let tbl ← drawZ.replicate (2 ^ mLog2); let qs ← drawZ.replicate tQ}[¬ HasNonTrivialCollision keyFin tbl qs] ≤ 1 / 100 := by
    have h1 := prEvent_not_hasNonTrivialCollision_le drawZ keyFin
      (by rw [Fintype.card_fin]; exact Nat.two_pow_pos _)
      (Q := Q) hQ hmM (by rw [Fintype.card_fin]; exact hkm) hkrT
    exact h1.trans hfail
  let prog : ProbComp (List Z × List Z) := do
    let tbl ← drawZ.replicate (2 ^ mLog2)
    let qs ← drawZ.replicate tQ
    pure (tbl, qs)
  have hmono : Pr{let p ← prog}[¬ ((detectCollision mLog2 keyNat (listToFinTbl mLog2 p.1) p.2).isSome = true)] ≤
      Pr{let p ← prog}[¬ HasNonTrivialCollision keyFin p.1 p.2] := by
    let _ : MeasurableSpace (List Z × List Z) := ⊤
    simp only [prEvent_eq_evalDist_of_discrete]
    refine MeasureTheory.measure_mono_ae ?_
    refine evalDist.ae_of_forall_mem_support prog _ MeasurableSet.of_discrete (fun p hp => ?_)
    simp only [prog, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hp
    rcases hp with ⟨tbl, htbl, qs, _, rfl⟩
    have hlen := (mem_support_replicate _ _ htbl).1
    intro hndet hcol
    apply hndet
    apply detectCollision_isSome_of_hasNonTrivialCollision
    rw [ofFn_listToFinTbl hlen]
    rcases hcol with ⟨i1, i2, hne, hk, hz⟩ | ⟨z1, hz1, z2, hz2, hk, hz⟩
    · exact Or.inl ⟨i1, i2, hne, congrArg Fin.val hk, hz⟩
    · exact Or.inr ⟨z1, hz1, z2, hz2, congrArg Fin.val hk, hz⟩
  have heq2 : Pr{let tbl ← drawZ.replicate (2 ^ mLog2); let qs ← drawZ.replicate tQ}[¬ HasNonTrivialCollision keyFin tbl qs] =
      Pr{let p ← prog}[¬ HasNonTrivialCollision keyFin p.1 p.2] := by simp [prog]
  have hnot_det_prog : Pr{let p ← prog}[¬ ((detectCollision mLog2 keyNat (listToFinTbl mLog2 p.1) p.2).isSome = true)] ≤ 1 / 100 :=
    hmono.trans (heq2 ▸ hcol_le)
  have hge_prog := prEvent_ge_99_100_of_not_le prog (fun p => (detectCollision mLog2 keyNat (listToFinTbl mLog2 p.1) p.2).isSome = true) hnot_det_prog
  have heq_pos : Pr{let tbl ← drawZ.replicate (2 ^ mLog2); let qs ← drawZ.replicate tQ}[(detectCollision mLog2 keyNat (listToFinTbl mLog2 tbl) qs).isSome = true] =
      Pr{let p ← prog}[(detectCollision mLog2 keyNat (listToFinTbl mLog2 p.1) p.2).isSome = true] := by simp [prog]
  rw [heq_pos]; exact hge_prog

/-- **Master Birthday Probability Theorem**:
`99 / 100 ≤ Pr[detectCollision w4.mLog2 (babaiSeedKeyNat ...) (listToFinTbl ... tbl) qs ≠ none]`! -/
theorem w4_birthday_prob_ge_99_100 {m : Nat} {w4 : W4Config} (bw : W4BirthdayWitness w4)
    (pAlloc eAlloc : Fin m → Nat) (muInt : Fin m → Fin m → Int)
    (hsumP : (∑ j : Fin m, pAlloc j) = w4.bBits) :
    let keyNat : (Fin 6 → Word) → Nat := babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt
    (99 / 100 : ℝ≥0∞) ≤
      Pr{let tbl ← (drawSeed6 w4.eBits).replicate (2 ^ w4.mLog2); let qs ← (drawSeed6 w4.eBits).replicate w4.tQueries}[(detectCollision w4.mLog2 keyNat (listToFinTbl w4.mLog2 tbl) qs).isSome = true] :=
  birthday_prob_general (drawSeed6 w4.eBits) w4.mLog2 w4.bBits w4.tQueries (2 ^ w4.eBits : ℝ≥0∞)
    (evalDist_drawSeed6_le w4.eBits bw.heBits_le)
    (babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt)
    (fun _ => key5ToNat_packKey5_lt hsumP bw.hbBits_le)
    bw.hmM bw.hkm bw.hkrT (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using bw.hfail)

/-- **Master Cert → `HermiteShortVector` Theorem**:
Given a verified `W4PrefixCert` for `(k, mStar)` with `50 ≤ w4.wMuDigits` (so fixed-point rounding
error is unconditionally `< 1 / S_NAT`) and `dlMaxNum`, `dxMaxNum` satisfying the exact
`w4_norm_triangle_bound` budget against `gammaNum / gammaDen`, ANY reconstructed vector `w`
from `blkW4_reconstruct_at` on a colliding pair `(seed1, seed2)` satisfies `HermiteShortVector`! -/
private theorem w4_collision_implies_hermite_core {k mStar gammaNum gammaDen : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hk1 : 1 ≤ k) (hk1024 : k ≤ 1024) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    (hwMu50 : 50 ≤ w4.wMuDigits) (he384 : w4.eBits ≤ 384) (hgammaDen : 0 < gammaDen)
    (basis : Basis k) (bMat : Hex.Matrix Int k k)
    (hfull : Hex.GramSchmidt.Int.gramDet bMat k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl)
    (hclean : HasW4SlideCleanD bMat w4.w4SlideBeta w4.w4SlideB1)
    {pAlloc eAlloc : Fin mStar → Nat} {muInt : Fin mStar → Fin mStar → Int}
    {w4Live : W4Cell → Prop} {w4Cells : W4Cell → Int} {w4Words : W4Word → Word}
    (prep : W4PrepState w4 esc bMat mStar hm1 hmk w4Live w4Cells w4Words pAlloc eAlloc muInt)
    (dlMaxNum dxMaxNum : Nat)
    {T0 : ℝ} (hT0 : 0 < T0)
    (hDlDx : T0 ^ 2 * (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) ^ ((1 : ℝ) / (mStar : ℝ)) ≤ gsoNormR bMat 0 →
      (∑ i : Fin mStar, Real.exp (dVec bMat mStar hmk i) / (4 : ℝ) ^ (pAlloc i)) ≤ ((dlMaxNum : ℝ) / (S_NAT : ℝ)) ^ 2 ∧
      (∑ i : Fin mStar, if 0 < eAlloc i then ((2 : ℝ) ^ (eAlloc i)) ^ 2 * Real.exp (dVec bMat mStar hmk i) else 0) ≤
        ((dxMaxNum : ℝ) / (S_NAT : ℝ)) ^ 2)
    (hT0_le : T0 ^ 2 * (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2)
    (hcol_le :
      (((dlMaxNum : ℝ) + (dxMaxNum : ℝ) + 1) / (S_NAT : ℝ)) ^ 2 *
        (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) ≤
      ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2)
    (seed1 seed2 : Fin 6 → Word) (w : Fin k → Int)
    (hmem : Hex.Matrix.memLattice (bkzFromBasis basis) (_root_.Vector.ofFn w))
    (hnz : ∃ c : Fin k, w c ≠ 0)
    (hle_b0 : (∑ c : Fin k, (w c) ^ 2 : Int) ≤ (Hex.GramSchmidt.Int.gramDet bMat 1 hk1 : Int))
    (hcellEq : babaiCell pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed1) =
               babaiCell pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed2))
    (hle_v : ((∑ c : Fin k, (w c) ^ 2 : Int) : ℝ) ≤
      ∑ i : Fin mStar,
        (((babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed1) i -
           babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed2) i : Int) : ℝ) +
          ∑ j : Fin mStar, if i.val < j.val then
            ((babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed1) j -
              babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed2) j : Int) : ℝ) *
              ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bMat) ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ : ℚ) : ℝ)
            else 0) ^ 2 * gsoNormR bMat i.val) :
    HermiteShortVector gammaNum gammaDen basis w := by
  have hDetKPos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) := by
    exact_mod_cast gramDet_pos_all bMat hclean.ind k le_rfl
  have hDetMPos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) := by
    exact_mod_cast gramDet_pos_all bMat hclean.ind mStar hmk
  have hnorm_goal : ((∑ c : Fin k, (w c) ^ 2 : Int) : ℝ) ≤
      ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 * (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
    by_cases hb0 : T0 ^ 2 * (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) ^ ((1 : ℝ) / (mStar : ℝ)) ≤ gsoNormR bMat 0
    · obtain ⟨hDL, hDX⟩ := hDlDx hb0
      set Dm := (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) ^ ((1 : ℝ) / (mStar : ℝ))
      have hDmPos : 0 < Dm := Real.rpow_pos_of_pos hDetMPos _
      have hgso_eq : ∀ i : Fin mStar, gsoNormR bMat i.val = Real.exp (dVec bMat mStar hmk i) * Dm := fun i => by
        have hgpos : 0 < gsoNormR bMat i.val := by
          unfold gsoNormR; simp only [show i.val < k by omega, ↓reduceDIte]
          rw [gso_normSq_eq_div_gramDet bMat hclean.ind ⟨i.val, by omega⟩]
          exact_mod_cast div_pos (by exact_mod_cast gramDet_pos_all bMat hclean.ind (i.val + 1) (by omega) : (0 : ℚ) < _)
            (by exact_mod_cast gramDet_pos_all bMat hclean.ind i.val (by omega))
        unfold dVec Dm
        rw [Real.exp_sub, Real.exp_log hgpos, Real.rpow_def_of_pos hDetMPos]
        rw [show (1 : ℝ) / (mStar : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) =
            Real.log (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) / (mStar : ℝ) by ring,
          show Real.log (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) * ((1 : ℝ) / (mStar : ℝ)) =
            Real.log (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) / (mStar : ℝ) by ring]
        rw [div_mul_cancel₀ _ (Real.exp_ne_zero _)]
      -- Step 1: Bound `d_i ≤ 1 + (mStar - 1 - i) * log 2` from `prefSlack` at `m - 1` + LLL!
      have hd_last : dVec bMat mStar hmk ⟨mStar - 1, by omega⟩ ≤ 1 := by
        have hps := prep.prefSlack (mStar - 1) (by omega)
        have hDlast : (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) =
            gsoNormR bMat (mStar - 1) * (Hex.GramSchmidt.Int.gramDet bMat (mStar - 1) (by omega) : ℝ) := by
          unfold gsoNormR; simp only [show mStar - 1 < k by omega, ↓reduceDIte]
          rw [gso_normSq_eq_div_gramDet bMat hclean.ind ⟨mStar - 1, by omega⟩]
          have hpos' : (Hex.GramSchmidt.Int.gramDet bMat (mStar - 1) (by omega) : ℝ) ≠ 0 := by
            have : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bMat (mStar - 1) (by omega) : ℝ) := by
              exact_mod_cast gramDet_pos_all bMat hclean.ind (mStar - 1) (by omega)
            exact this.ne'
          have hdet_eq : Hex.GramSchmidt.Int.gramDet bMat (mStar - 1 + 1) (by omega) =
              Hex.GramSchmidt.Int.gramDet bMat mStar hmk := by congr 1; omega
          push_cast; rw [div_mul_cancel₀ _ hpos', hdet_eq]
        have hDm1Pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bMat (mStar - 1) (by omega) : ℝ) := by
          exact_mod_cast gramDet_pos_all bMat hclean.ind (mStar - 1) (by omega)
        have hglPos : 0 < gsoNormR bMat (mStar - 1) := by
          have : 0 < gsoNormR bMat (mStar - 1) * (Hex.GramSchmidt.Int.gramDet bMat (mStar - 1) (by omega) : ℝ) := hDlast ▸ hDetMPos
          exact pos_of_mul_pos_left this hDm1Pos.le
        have hlogD : Real.log (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) =
            Real.log (gsoNormR bMat (mStar - 1)) + Real.log (Hex.GramSchmidt.Int.gramDet bMat (mStar - 1) (by omega) : ℝ) := by
          rw [hDlast, Real.log_mul hglPos.ne' hDm1Pos.ne']
        have hmR : ((mStar - 1 : Nat) : ℝ) = (mStar : ℝ) - 1 := by rw [Nat.cast_sub hm1]; simp
        have hd_eq : dVec bMat mStar hmk ⟨mStar - 1, by omega⟩ =
            ((mStar - 1 : Nat) : ℝ) / (mStar : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) -
              Real.log (Hex.GramSchmidt.Int.gramDet bMat (mStar - 1) (by omega) : ℝ) := by
          unfold dVec; dsimp only; rw [hmR, hlogD]; field_simp [show (mStar : ℝ) ≠ 0 by positivity]; ring
        rw [hd_eq]
        have h1 : (512 : ℝ) / (W4_SCALE : ℝ) ≤ 1 := by unfold W4_SCALE; norm_num
        linarith
      have hlll_step : ∀ j : Nat, (hj : j + 1 < mStar) →
          dVec bMat mStar hmk ⟨j, by omega⟩ ≤ dVec bMat mStar hmk ⟨j + 1, hj⟩ + Real.log 2 := by
        intro j hj
        have h1 := w4_lllStep_satisfied bMat hclean.ind hclean.lll hmk hj
        unfold W4Constraint.satisfied W4Constraint.lhs W4Constraint.rhsInt ptVal at h1
        simp only [show j < mStar by omega, hj, ↓reduceDIte] at h1
        have h2 : (W4_LLL_RHS : ℝ) / (W4_SCALE : ℝ) ≤ Real.log 2 := by
          unfold W4_LLL_RHS W4_SCALE
          have hln := Real.log_two_gt_d9
          linarith
        linarith
      have hd_upper : ∀ i : Fin mStar, dVec bMat mStar hmk i ≤ 1 + (mStar - 1 - i.val : Nat) * Real.log 2 := by
        have haux : ∀ r : Nat, (hr : r < mStar) →
            dVec bMat mStar hmk ⟨mStar - 1 - r, by omega⟩ ≤ 1 + (r : ℝ) * Real.log 2 := by
          intro r; induction r with
          | zero => intro _; simpa using hd_last
          | succ r ih =>
            intro hr
            have hstep := hlll_step (mStar - 1 - (r + 1)) (by omega)
            have hprev := ih (by omega)
            have heq : (⟨mStar - 1 - (r + 1) + 1, by omega⟩ : Fin mStar) = ⟨mStar - 1 - r, by omega⟩ := by ext; dsimp only; omega
            rw [heq] at hstep; push_cast; linarith
        intro i
        have h := haux (mStar - 1 - i.val) (by omega)
        have heq : (⟨mStar - 1 - (mStar - 1 - i.val), by omega⟩ : Fin mStar) = i := by ext; dsimp only; omega
        rwa [heq] at h
      have hexp_d_le : ∀ i : Fin mStar, Real.exp (dVec bMat mStar hmk i) ≤ (2 : ℝ) ^ (1026 : Nat) := fun i => by
        have h1 : dVec bMat mStar hmk i ≤ 1 + (1024 : ℝ) * Real.log 2 := by
          have := hd_upper i
          have h2 : ((mStar - 1 - i.val : Nat) : ℝ) ≤ 1024 := by exact_mod_cast (by omega : mStar - 1 - i.val ≤ 1024)
          have hln2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          nlinarith
        calc Real.exp (dVec bMat mStar hmk i)
            ≤ Real.exp (1 + (1024 : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h1
          _ = Real.exp 1 * Real.exp ((1024 : Nat) * Real.log 2) := by rw [Real.exp_add]; push_cast; rfl
          _ = Real.exp 1 * (2 : ℝ) ^ (1024 : Nat) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
          _ ≤ 4 * (2 : ℝ) ^ (1024 : Nat) := by
              have he4 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
              exact mul_le_mul_of_nonneg_right he4 (pow_nonneg (by norm_num) 1024)
          _ = (2 : ℝ) ^ (1026 : Nat) := by
              have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : Nat) := by norm_num
              rw [h4]; exact (pow_add (2 : ℝ) 2 1024).symm.trans (congrArg ((2 : ℝ) ^ ·) (by decide : 2 + 1024 = 1026))
      -- Step 2: Apply `babai_collision_coord_abs_le` + `w4_norm_triangle_bound`!
      set a : Fin mStar → ℝ := fun i => ((1 : ℝ) / (2 : ℝ) ^ (pAlloc i)) * Real.sqrt (Real.exp (dVec bMat mStar hmk i))
      set b : Fin mStar → ℝ := fun i => (if 0 < eAlloc i then (2 : ℝ) ^ (eAlloc i) else 0) * Real.sqrt (Real.exp (dVec bMat mStar hmk i))
      set c : Fin mStar → ℝ := fun i =>
        (((1 : ℝ) / (2 : ℝ) ^ (32 * w4.wMuDigits)) *
          ∑ j : Fin mStar, if i.val < j.val then
            |((babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed1) j -
               babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed2) j : Int) : ℝ)| else 0) *
        Real.sqrt (Real.exp (dVec bMat mStar hmk i))
      have ha_nn : ∀ i, 0 ≤ a i := fun i => by positivity
      have hb_nn : ∀ i, 0 ≤ b i := fun i => mul_nonneg (by split_ifs <;> positivity) (Real.sqrt_nonneg _)
      have hc_nn : ∀ i, 0 ≤ c i := fun i => mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity))) (Real.sqrt_nonneg _)
      have hcoord : ∀ i : Fin mStar,
          |((babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed1) i -
             babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed2) i : Int) : ℝ) +
            ∑ j : Fin mStar, if i.val < j.val then
              ((babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed1) j -
                babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed2) j : Int) : ℝ) *
                ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bMat) ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ : ℚ) : ℝ)
              else 0| * Real.sqrt (Real.exp (dVec bMat mStar hmk i)) ≤ a i + b i + c i := by
        intro i
        have hbc := babai_gs_coord_bound
          (μ := fun j i => ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bMat) ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ : ℚ) : ℝ))
          (μTilde := muTildeReal w4.wMuDigits muInt) (ε_μ := (1 : ℝ) / (2 : ℝ) ^ (32 * w4.wMuDigits))
          (fun x y hxy => prep.muErr x y hxy) (congrFun hcellEq) i
        have hzd : |((unpackZScaled pAlloc eAlloc seed1 i - unpackZScaled pAlloc eAlloc seed2 i : Int) : ℝ)| / (2 : ℝ) ^ (pAlloc i) ≤
            if 0 < eAlloc i then (2 : ℝ) ^ (eAlloc i) else 0 := by
          unfold unpackZScaled; push_cast
          rw [← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (pAlloc i)),
            mul_div_cancel_right₀ _ (by positivity)]
          have h1 := unpackZRaw_lt eAlloc seed1 i
          have h2 := unpackZRaw_lt eAlloc seed2 i
          split_ifs with he
          · have ha1 : (unpackZRaw eAlloc seed1 i : ℝ) < (2 : ℝ) ^ (eAlloc i) := by exact_mod_cast h1
            have ha2 : (unpackZRaw eAlloc seed2 i : ℝ) < (2 : ℝ) ^ (eAlloc i) := by exact_mod_cast h2
            rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (unpackZRaw eAlloc seed1 i), Nat.cast_nonneg (α := ℝ) (unpackZRaw eAlloc seed2 i)]
          · have he0 : eAlloc i = 0 := by omega
            rw [he0, pow_zero] at h1 h2
            have hz1 : unpackZRaw eAlloc seed1 i = 0 := by omega
            have hz2 : unpackZRaw eAlloc seed2 i = 0 := by omega
            simp [hz1, hz2]
        have hstep : |((babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed1) i -
             babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed2) i : Int) : ℝ) +
            ∑ j : Fin mStar, if i.val < j.val then
              ((babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed1) j -
                babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed2) j : Int) : ℝ) *
                ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bMat) ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ : ℚ) : ℝ)
              else 0| ≤
            (1 : ℝ) / (2 : ℝ) ^ (pAlloc i) + (if 0 < eAlloc i then (2 : ℝ) ^ (eAlloc i) else 0) +
              ((1 : ℝ) / (2 : ℝ) ^ (32 * w4.wMuDigits)) *
                ∑ j : Fin mStar, if i.val < j.val then
                  |((babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed1) j -
                     babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed2) j : Int) : ℝ)| else 0 := by
          refine le_trans hbc ?_
          rw [add_comm (|((unpackZScaled pAlloc eAlloc seed1 i - unpackZScaled pAlloc eAlloc seed2 i : Int) : ℝ)| / (2 : ℝ) ^ (pAlloc i))]
          exact add_le_add (add_le_add le_rfl hzd) le_rfl
        have hmul := mul_le_mul_of_nonneg_right hstep (Real.sqrt_nonneg (Real.exp (dVec bMat mStar hmk i)))
        dsimp only [a, b, c]; linarith
      have hsum_le : (∑ i : Fin mStar,
          (((babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed1) i -
             babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed2) i : Int) : ℝ) +
            ∑ j : Fin mStar, if i.val < j.val then
              ((babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed1) j -
                babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed2) j : Int) : ℝ) *
                ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bMat) ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ : ℚ) : ℝ)
              else 0) ^ 2 * gsoNormR bMat i.val) ≤ (∑ i : Fin mStar, (a i + b i + c i) ^ 2) * Dm := by
        rw [Finset.sum_mul]; apply Finset.sum_le_sum; intro i _
        rw [hgso_eq i, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ hDmPos.le
        have h1 := hcoord i
        have hsq := mul_self_le_mul_self (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) h1
        rw [← sq, ← sq, mul_pow, sq_abs, Real.sq_sqrt (Real.exp_nonneg _)] at hsq
        exact hsq
      have hsqrtA : Real.sqrt (∑ i : Fin mStar, (a i) ^ 2) ≤ (dlMaxNum : ℝ) / (S_NAT : ℝ) := by
        have hAeq : (∑ i : Fin mStar, (a i) ^ 2) = ∑ i : Fin mStar, Real.exp (dVec bMat mStar hmk i) / (4 : ℝ) ^ (pAlloc i) := by
          apply Finset.sum_congr rfl; intro i _; dsimp only [a]
          rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (Real.exp_nonneg _), ← pow_mul, mul_comm (pAlloc i) 2, pow_mul]
          norm_num; ring
        rw [hAeq]; exact Real.sqrt_le_iff.mpr ⟨by positivity, hDL⟩
      have hsqrtB : Real.sqrt (∑ i : Fin mStar, (b i) ^ 2) ≤ (dxMaxNum : ℝ) / (S_NAT : ℝ) := by
        have hBeq : (∑ i : Fin mStar, (b i) ^ 2) =
            ∑ i : Fin mStar, if 0 < eAlloc i then ((2 : ℝ) ^ (eAlloc i)) ^ 2 * Real.exp (dVec bMat mStar hmk i) else 0 := by
          apply Finset.sum_congr rfl; intro i _; dsimp only [b]
          rw [mul_pow, Real.sq_sqrt (Real.exp_nonneg _)]; split_ifs <;> simp
        rw [hBeq]; exact Real.sqrt_le_iff.mpr ⟨by positivity, hDX⟩
      have hsqrtC : Real.sqrt (∑ i : Fin mStar, (c i) ^ 2) ≤ (1 : ℝ) / (S_NAT : ℝ) := by
        have hci : ∀ i : Fin mStar, c i ≤ (1 : ℝ) / ((2 : ℝ) ^ (32 : Nat)) := fun i => by
          have hdu_le : ∀ j : Fin mStar,
              |((babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed1) j -
                 babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed2) j : Int) : ℝ)| ≤ (2 : ℝ) ^ (1025 : Nat) := fun j => by
            have hu1 : |babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed1) j| < (2 : Int) ^ (32 * 32) :=
              babaiU_abs_lt_pow32 (by omega) (by omega) he384 prep.hsumE prep.muAbsLe seed1 j
            have hu2 : |babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed2) j| < (2 : Int) ^ (32 * 32) :=
              babaiU_abs_lt_pow32 (by omega) (by omega) he384 prep.hsumE prep.muAbsLe seed2 j
            have h1 : |(babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed1) j : ℝ)| ≤ (2 : ℝ) ^ (1024 : Nat) := by
              have hc : ((|babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed1) j| : Int) : ℝ) ≤ (((2 : Int) ^ (32 * 32) : Int) : ℝ) := Int.cast_le.mpr hu1.le
              simpa only [Int.cast_abs, Int.cast_pow, Int.cast_ofNat] using hc
            have h2 : |(babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed2) j : ℝ)| ≤ (2 : ℝ) ^ (1024 : Nat) := by
              have hc : ((|babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed2) j| : Int) : ℝ) ≤ (((2 : Int) ^ (32 * 32) : Int) : ℝ) := Int.cast_le.mpr hu2.le
              simpa only [Int.cast_abs, Int.cast_pow, Int.cast_ofNat] using hc
            push_cast
            have h3 := abs_sub (babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed1) j : ℝ)
              (babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed2) j : ℝ)
            have h4 : (2 : ℝ) ^ (1024 : Nat) + (2 : ℝ) ^ (1024 : Nat) = (2 : ℝ) ^ (1025 : Nat) :=
              (two_mul _).symm.trans ((pow_succ' (2 : ℝ) 1024).symm.trans (congrArg ((2 : ℝ) ^ ·) (by decide : 1024 + 1 = 1025)))
            exact le_trans h3 (le_of_le_of_eq (add_le_add h1 h2) h4)
          have hsum_du : (∑ j : Fin mStar, if i.val < j.val then
              |((babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed1) j -
                 babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed2) j : Int) : ℝ)| else 0) ≤
              (2 : ℝ) ^ (1035 : Nat) := by
            have h1 : (∑ j : Fin mStar, if i.val < j.val then
                |((babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed1) j -
                   babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed2) j : Int) : ℝ)| else 0) ≤
                ∑ _j : Fin mStar, (2 : ℝ) ^ (1025 : Nat) :=
              Finset.sum_le_sum (fun j _ => by split_ifs; exact hdu_le j; exact pow_nonneg (by norm_num) 1025)
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
            have hm10 : (mStar : ℝ) ≤ (2 : ℝ) ^ (10 : Nat) := by exact_mod_cast (by omega : mStar ≤ 2 ^ 10)
            have h2 := mul_le_mul_of_nonneg_right hm10 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) 1025)
            have h3 : (2 : ℝ) ^ (10 : Nat) * (2 : ℝ) ^ (1025 : Nat) = (2 : ℝ) ^ (1035 : Nat) :=
              (pow_add (2 : ℝ) 10 1025).symm.trans (congrArg ((2 : ℝ) ^ ·) (by decide : 10 + 1025 = 1035))
            exact le_trans h1 (le_of_le_of_eq h2 h3)
          have hsqE : Real.sqrt (Real.exp (dVec bMat mStar hmk i)) ≤ (2 : ℝ) ^ (513 : Nat) :=
            Real.sqrt_le_iff.mpr ⟨pow_nonneg (by norm_num) 513,
              le_of_le_of_eq (hexp_d_le i) ((congrArg ((2 : ℝ) ^ ·) (by decide : 1026 = 513 * 2)).trans (pow_mul (2 : ℝ) 513 2))⟩
          have hpowW : (2 : ℝ) ^ (1600 : Nat) ≤ (2 : ℝ) ^ (32 * w4.wMuDigits) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hp1600 : (0 : ℝ) < (2 : ℝ) ^ (1600 : Nat) := pow_pos (by norm_num) 1600
          have hp1035 : (0 : ℝ) ≤ (2 : ℝ) ^ (1035 : Nat) := pow_nonneg (by norm_num) 1035
          have hp513 : (0 : ℝ) ≤ (2 : ℝ) ^ (513 : Nat) := pow_nonneg (by norm_num) 513
          have hp52 : (0 : ℝ) < (2 : ℝ) ^ (52 : Nat) := pow_pos (by norm_num) 52
          have hp32 : (0 : ℝ) < (2 : ℝ) ^ (32 : Nat) := pow_pos (by norm_num) 32
          dsimp only [c]
          calc ((1 : ℝ) / (2 : ℝ) ^ (32 * w4.wMuDigits)) * _ * Real.sqrt (Real.exp (dVec bMat mStar hmk i))
              ≤ ((1 : ℝ) / (2 : ℝ) ^ (1600 : Nat)) * (2 : ℝ) ^ (1035 : Nat) * (2 : ℝ) ^ (513 : Nat) := by
                have hinv : (1 : ℝ) / (2 : ℝ) ^ (32 * w4.wMuDigits) ≤ (1 : ℝ) / (2 : ℝ) ^ (1600 : Nat) :=
                  one_div_le_one_div_of_le hp1600 hpowW
                have h1 := mul_le_mul hinv hsum_du (Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)) (div_nonneg (by norm_num) hp1600.le)
                exact mul_le_mul h1 hsqE (Real.sqrt_nonneg _) (mul_nonneg (div_nonneg (by norm_num) hp1600.le) hp1035)
            _ = (1 : ℝ) / (2 : ℝ) ^ (52 : Nat) := by
                have hnum : (2 : ℝ) ^ (1035 : Nat) * (2 : ℝ) ^ (513 : Nat) = (2 : ℝ) ^ (1548 : Nat) :=
                  (pow_add (2 : ℝ) 1035 513).symm.trans (congrArg ((2 : ℝ) ^ ·) (by decide : 1035 + 513 = 1548))
                have hden : (2 : ℝ) ^ (1600 : Nat) = (2 : ℝ) ^ (1548 : Nat) * (2 : ℝ) ^ (52 : Nat) :=
                  (congrArg ((2 : ℝ) ^ ·) (by decide : 1600 = 1548 + 52)).trans (pow_add (2 : ℝ) 1548 52)
                have hne : (2 : ℝ) ^ (1548 : Nat) ≠ 0 := (pow_pos (by norm_num) 1548).ne'
                rw [mul_assoc, hnum, hden, one_div_mul_eq_div, div_mul_eq_div_div, div_self hne]
            _ ≤ (1 : ℝ) / (2 : ℝ) ^ (32 : Nat) :=
                one_div_le_one_div_of_le hp32 (pow_le_pow_right₀ (by norm_num) (by decide))
        apply Real.sqrt_le_iff.mpr; refine ⟨by positivity, ?_⟩
        have hsumC : (∑ i : Fin mStar, (c i) ^ 2) ≤ ∑ _i : Fin mStar, ((1 : ℝ) / (2 : ℝ) ^ (32 : Nat)) ^ 2 :=
          Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (hc_nn i) (hci i) 2)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsumC
        have hm10 : (mStar : ℝ) ≤ (2 : ℝ) ^ (10 : Nat) := by exact_mod_cast (by omega : mStar ≤ 2 ^ 10)
        have h1 : (mStar : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (32 : Nat)) ^ 2 ≤ ((1 : ℝ) / (S_NAT : ℝ)) ^ 2 := by
          unfold S_NAT
          calc (mStar : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (32 : Nat)) ^ 2
              ≤ (2 : ℝ) ^ (10 : Nat) * ((1 : ℝ) / (2 : ℝ) ^ (32 : Nat)) ^ 2 := mul_le_mul_of_nonneg_right hm10 (by positivity)
            _ ≤ ((1 : ℝ) / (16777216 : ℝ)) ^ 2 := by norm_num
        linarith
      have htri := w4_norm_triangle_bound a b c ha_nn hb_nn hc_nn
      have htot_sqrt : Real.sqrt (∑ i : Fin mStar, (a i + b i + c i) ^ 2) ≤
          ((dlMaxNum : ℝ) + (dxMaxNum : ℝ) + 1) / (S_NAT : ℝ) := by
        have : ((dlMaxNum : ℝ) + (dxMaxNum : ℝ) + 1) / (S_NAT : ℝ) =
            (dlMaxNum : ℝ) / (S_NAT : ℝ) + (dxMaxNum : ℝ) / (S_NAT : ℝ) + (1 : ℝ) / (S_NAT : ℝ) := by ring
        linarith
      have htot_sq : (∑ i : Fin mStar, (a i + b i + c i) ^ 2) ≤
          (((dlMaxNum : ℝ) + (dxMaxNum : ℝ) + 1) / (S_NAT : ℝ)) ^ 2 := by
        have hnn : 0 ≤ ∑ i : Fin mStar, (a i + b i + c i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        have h := mul_self_le_mul_self (Real.sqrt_nonneg _) htot_sqrt
        rwa [← sq, ← sq, Real.sq_sqrt hnn] at h
      calc ((∑ c : Fin k, (w c) ^ 2 : Int) : ℝ)
          ≤ (∑ i : Fin mStar, (a i + b i + c i) ^ 2) * Dm := le_trans hle_v hsum_le
        _ ≤ (((dlMaxNum : ℝ) + (dxMaxNum : ℝ) + 1) / (S_NAT : ℝ)) ^ 2 * Dm :=
            mul_le_mul_of_nonneg_right htot_sq hDmPos.le
        _ ≤ (((dlMaxNum : ℝ) + (dxMaxNum : ℝ) + 1) / (S_NAT : ℝ)) ^ 2 *
              ((2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) * (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ))) :=
            mul_le_mul_of_nonneg_left prep.detRatio (by positivity)
        _ = ((((dlMaxNum : ℝ) + (dxMaxNum : ℝ) + 1) / (S_NAT : ℝ)) ^ 2 *
              (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ)))) *
              (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by ring
        _ ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 *
              (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hcol_le (Real.rpow_nonneg hDetKPos.le _)
    · -- Easy case: `‖b_0‖² < T_0^2 D[m*]^{1/m*}` → `b_0` ALREADY beats `gammaNum / gammaDen`!
      push Not at hb0
      have hg0 : gsoNormR bMat 0 = (Hex.GramSchmidt.Int.gramDet bMat 1 hk1 : ℝ) := by
        unfold gsoNormR; simp only [show 0 < k by omega, ↓reduceDIte]
        rw [gso_normSq_eq_div_gramDet bMat hclean.ind ⟨0, hk1⟩, Hex.GramSchmidt.Int.gramDet_zero]
        simp
      have hw_le_g0 : ((∑ c : Fin k, (w c) ^ 2 : Int) : ℝ) ≤ gsoNormR bMat 0 := by
        rw [hg0]; exact_mod_cast hle_b0
      calc ((∑ c : Fin k, (w c) ^ 2 : Int) : ℝ)
          ≤ T0 ^ 2 * (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) ^ ((1 : ℝ) / (mStar : ℝ)) := le_trans hw_le_g0 hb0.le
        _ ≤ T0 ^ 2 * ((2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) * (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ))) :=
            mul_le_mul_of_nonneg_left prep.detRatio (sq_nonneg T0)
        _ = (T0 ^ 2 * (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ)))) * (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by ring
        _ ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 * (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hT0_le (Real.rpow_nonneg hDetKPos.le _)
  -- Convert `hnorm_goal` + `hmem` + `hnz` into `HermiteShortVector gammaNum gammaDen basis w`!
  refine ⟨fun h0 => let ⟨c, hc⟩ := hnz; hc (congrFun h0 c), ?_, ?_⟩
  · have hlat := bkzMemLattice_to_input basis (_root_.Vector.ofFn w) hmem
    have hfe : (fun i : Fin k => (_root_.Vector.ofFn w)[i]) = w := funext (fun i => by simp)
    rwa [hfe] at hlat
  · have hdk_eq : (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) = (|basis.det| : ℝ) ^ 2 := by
      rw [hfull]
      have hfrom : (Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl : ℝ) = (basis.det : ℝ) ^ 2 := by
        exact_mod_cast bkzFromBasis_gramDet basis
      rw [hfrom]; simp only [sq_abs]
    have hD_nn : (0 : ℝ) ≤ (|basis.det| : ℝ) := by positivity
    have hrpow_eq : ((|basis.det| : ℝ) ^ 2) ^ ((1 : ℝ) / (k : ℝ)) = ((|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 := by
      rw [← Real.rpow_natCast (|basis.det| : ℝ) 2, ← Real.rpow_mul hD_nn,
        ← Real.rpow_natCast ((|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) 2, ← Real.rpow_mul hD_nn]
      congr 1; rw [one_div]; ring
    have hsq_eq : (squaredNorm w : ℝ) = ((∑ c : Fin k, (w c) ^ 2 : Int) : ℝ) := by
      unfold squaredNorm; push_cast; rfl
    have hv_le : (squaredNorm w : ℝ) ≤ (((gammaNum : ℝ) / (gammaDen : ℝ)) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 := by
      rw [hsq_eq]
      calc ((∑ c : Fin k, (w c) ^ 2 : Int) : ℝ)
          ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 * (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := hnorm_goal
        _ = ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 * ((|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 := by rw [hdk_eq, hrpow_eq]
        _ = (((gammaNum : ℝ) / (gammaDen : ℝ)) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 := by ring
    unfold HermiteLengthBound
    have hrhs_nn : 0 ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹) := by positivity
    calc Real.sqrt (squaredNorm w : ℝ)
        ≤ Real.sqrt ((((gammaNum : ℝ) / (gammaDen : ℝ)) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2) := Real.sqrt_le_sqrt hv_le
      _ = ((gammaNum : ℝ) / (gammaDen : ℝ)) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹) := Real.sqrt_sq hrhs_nn


theorem w4_collision_implies_hermite {k mStar gammaNum gammaDen : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hk1 : 1 ≤ k) (hk1024 : k ≤ 1024) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    (hwMu50 : 50 ≤ w4.wMuDigits) (he384 : w4.eBits ≤ 384) (hgammaDen : 0 < gammaDen)
    (basis : Basis k) (bMat : Hex.Matrix Int k k)
    (hfull : Hex.GramSchmidt.Int.gramDet bMat k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl)
    (hclean : HasW4SlideCleanD bMat w4.w4SlideBeta w4.w4SlideB1)
    {pAlloc eAlloc : Fin mStar → Nat} {muInt : Fin mStar → Fin mStar → Int}
    {w4Live : W4Cell → Prop} {w4Cells : W4Cell → Int} {w4Words : W4Word → Word}
    (prep : W4PrepState w4 esc bMat mStar hm1 hmk w4Live w4Cells w4Words pAlloc eAlloc muInt)
    (cert : W4PrefixCert) (hchk : checkW4PrefixCert cert = true)
    (hck : cert.k = k) (hcm : cert.m = mStar)
    (hcβ : cert.β = w4.w4SlideBeta) (hcb1 : cert.b1 = w4.w4SlideB1)
    (hcB : cert.B = w4.bBits) (hcE : cert.E = w4.eBits)
    (hcPref : 512 ≤ cert.prefixSlackRhs) (hcEps : 1024 ≤ cert.epsNum)
    {T0 : ℝ} (hT0 : 0 < T0)
    (hd0Rhs : (cert.d0Rhs : ℝ) / (W4_SCALE : ℝ) ≤ 2 * Real.log T0)
    (hT0_le : T0 ^ 2 * (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2)
    (hcol_le :
      (((cert.dlMaxNum : ℝ) + (cert.dxMaxNum : ℝ) + 1) / (S_NAT : ℝ)) ^ 2 *
        (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) ≤
      ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2)
    (seed1 seed2 : Fin 6 → Word) (w : Fin k → Int)
    (hmem : Hex.Matrix.memLattice (bkzFromBasis basis) (_root_.Vector.ofFn w))
    (hnz : ∃ c : Fin k, w c ≠ 0)
    (hle_b0 : (∑ c : Fin k, (w c) ^ 2 : Int) ≤ (Hex.GramSchmidt.Int.gramDet bMat 1 hk1 : Int))
    (hcellEq : babaiCell pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed1) =
               babaiCell pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed2))
    (hle_v : ((∑ c : Fin k, (w c) ^ 2 : Int) : ℝ) ≤
      ∑ i : Fin mStar,
        (((babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed1) i -
           babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed2) i : Int) : ℝ) +
          ∑ j : Fin mStar, if i.val < j.val then
            ((babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed1) j -
              babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed2) j : Int) : ℝ) *
              ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bMat) ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ : ℚ) : ℝ)
            else 0) ^ 2 * gsoNormR bMat i.val) :
    HermiteShortVector gammaNum gammaDen basis w :=
  w4_collision_implies_hermite_core hk1 hk1024 hm1 hmk hwMu50 he384 hgammaDen basis bMat hfull hclean prep
    cert.dlMaxNum cert.dxMaxNum hT0 (fun hb0 => by
      subst hck; subst hcm
      obtain ⟨t, ht, hpHi, hpLo⟩ := prep.greedyP
      obtain ⟨s, hs, heLo, heHi⟩ := prep.greedyE
      have hcleanC : HasW4SlideCleanD bMat cert.β cert.b1 := by rw [hcβ, hcb1]; exact hclean
      have hsumPC : (∑ i : Fin cert.m, pAlloc i) = cert.B := prep.hsumP.trans hcB.symm
      have hsumEC : (∑ i : Fin cert.m, eAlloc i) = cert.E := prep.hsumE.trans hcE.symm
      have hpref : ∀ r : Nat, (hr : r ≤ cert.m) →
          ((r : ℝ) / (cert.m : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bMat cert.m hmk : ℝ) -
            Real.log (Hex.GramSchmidt.Int.gramDet bMat r (by omega) : ℝ) ≤ (cert.prefixSlackRhs : ℝ) / (W4_SCALE : ℝ) := fun r hr =>
        le_trans (prep.prefSlack r hr) (div_le_div_of_nonneg_right (by exact_mod_cast hcPref) (by unfold W4_SCALE; norm_num))
      have hpLo2 : ∀ i : Fin cert.m, 0 < pAlloc i →
          2 * Real.log t - 2 * ((cert.epsNum : ℝ) / (S_NAT : ℝ)) * Real.log 2 ≤ dVec bMat cert.m hmk i - 2 * ((pAlloc i : ℝ) - 1) * Real.log 2 := fun i hi => by
        have h1 := hpLo i hi
        have h2 : (1024 : ℝ) / (S_NAT : ℝ) ≤ (cert.epsNum : ℝ) / (S_NAT : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hcEps) (by unfold S_NAT; norm_num)
        have hln2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); nlinarith
      have heLo2 : ∀ i : Fin cert.m,
          2 * Real.log s - 2 * ((cert.epsNum : ℝ) / (S_NAT : ℝ)) * Real.log 2 ≤ dVec bMat cert.m hmk i + 2 * ((eAlloc i : ℝ) + 1) * Real.log 2 := fun i => by
        have h1 := heLo i
        have h2 : (1024 : ℝ) / (S_NAT : ℝ) ≤ (cert.epsNum : ℝ) / (S_NAT : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hcEps) (by unfold S_NAT; norm_num)
        have hln2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); nlinarith
      exact checkW4PrefixCert_sound cert hchk bMat hcleanC hmk hpref hT0 hd0Rhs hb0 pAlloc eAlloc hsumPC hsumEC ht hs hpHi hpLo2 heLo2 heHi)
    hT0_le hcol_le seed1 seed2 w hmem hnz hle_b0 hcellEq hle_v

theorem w4_collision_implies_hermite_fast {k mStar gammaNum gammaDen : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hk1 : 1 ≤ k) (hk1024 : k ≤ 1024) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    (hwMu50 : 50 ≤ w4.wMuDigits) (he384 : w4.eBits ≤ 384) (hgammaDen : 0 < gammaDen)
    (basis : Basis k) (bMat : Hex.Matrix Int k k)
    (hfull : Hex.GramSchmidt.Int.gramDet bMat k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl)
    (hclean : HasW4SlideCleanD bMat w4.w4SlideBeta w4.w4SlideB1)
    {pAlloc eAlloc : Fin mStar → Nat} {muInt : Fin mStar → Fin mStar → Int}
    {w4Live : W4Cell → Prop} {w4Cells : W4Cell → Int} {w4Words : W4Word → Word}
    (prep : W4PrepState w4 esc bMat mStar hm1 hmk w4Live w4Cells w4Words pAlloc eAlloc muInt)
    (cert : W4FastPrefixCert) (hchk : checkW4FastPrefixCert cert = true)
    (hcm : cert.m = mStar)
    (hcβ : cert.β = w4.w4SlideBeta) (hcb1 : cert.b1 = w4.w4SlideB1)
    (hcB : cert.B = w4.bBits) (hcE : cert.E = w4.eBits)
    (hcPref : 512 ≤ cert.prefixSlackRhs) (hcEps : 1024 ≤ cert.epsNum)
    {T0 : ℝ} (hT0 : 0 < T0)
    (hd0Rhs : (cert.d0Rhs : ℝ) / (W4_SCALE : ℝ) ≤ 2 * Real.log T0)
    (hT0_le : T0 ^ 2 * (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2)
    (hcol_le :
      (((cert.dlMaxNum : ℝ) + (cert.dxMaxNum : ℝ) + 1) / (S_NAT : ℝ)) ^ 2 *
        (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) ≤
      ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2)
    (seed1 seed2 : Fin 6 → Word) (w : Fin k → Int)
    (hmem : Hex.Matrix.memLattice (bkzFromBasis basis) (_root_.Vector.ofFn w))
    (hnz : ∃ c : Fin k, w c ≠ 0)
    (hle_b0 : (∑ c : Fin k, (w c) ^ 2 : Int) ≤ (Hex.GramSchmidt.Int.gramDet bMat 1 hk1 : Int))
    (hcellEq : babaiCell pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed1) =
               babaiCell pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed2))
    (hle_v : ((∑ c : Fin k, (w c) ^ 2 : Int) : ℝ) ≤
      ∑ i : Fin mStar,
        (((babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed1) i -
           babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed2) i : Int) : ℝ) +
          ∑ j : Fin mStar, if i.val < j.val then
            ((babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed1) j -
              babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed2) j : Int) : ℝ) *
              ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bMat) ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ : ℚ) : ℝ)
            else 0) ^ 2 * gsoNormR bMat i.val) :
    HermiteShortVector gammaNum gammaDen basis w :=
  w4_collision_implies_hermite_core hk1 hk1024 hm1 hmk hwMu50 he384 hgammaDen basis bMat hfull hclean prep
    cert.dlMaxNum cert.dxMaxNum hT0 (fun hb0 => by
      subst hcm
      obtain ⟨t, ht, hpHi, hpLo⟩ := prep.greedyP
      obtain ⟨s, hs, heLo, heHi⟩ := prep.greedyE
      have hcleanC : HasW4SlideCleanD bMat cert.β cert.b1 := by rw [hcβ, hcb1]; exact hclean
      have hsumPC : (∑ i : Fin cert.m, pAlloc i) = cert.B := prep.hsumP.trans hcB.symm
      have hsumEC : (∑ i : Fin cert.m, eAlloc i) = cert.E := prep.hsumE.trans hcE.symm
      have hpref : ∀ r : Nat, (hr : r ≤ cert.m) →
          ((r : ℝ) / (cert.m : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bMat cert.m hmk : ℝ) -
            Real.log (Hex.GramSchmidt.Int.gramDet bMat r (by omega) : ℝ) ≤ (cert.prefixSlackRhs : ℝ) / (W4_SCALE : ℝ) := fun r hr =>
        le_trans (prep.prefSlack r hr) (div_le_div_of_nonneg_right (by exact_mod_cast hcPref) (by unfold W4_SCALE; norm_num))
      have hpLo2 : ∀ i : Fin cert.m, 0 < pAlloc i →
          2 * Real.log t - 2 * ((cert.epsNum : ℝ) / (S_NAT : ℝ)) * Real.log 2 ≤ dVec bMat cert.m hmk i - 2 * ((pAlloc i : ℝ) - 1) * Real.log 2 := fun i hi => by
        have h1 := hpLo i hi
        have h2 : (1024 : ℝ) / (S_NAT : ℝ) ≤ (cert.epsNum : ℝ) / (S_NAT : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hcEps) (by unfold S_NAT; norm_num)
        have hln2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); nlinarith
      have heLo2 : ∀ i : Fin cert.m,
          2 * Real.log s - 2 * ((cert.epsNum : ℝ) / (S_NAT : ℝ)) * Real.log 2 ≤ dVec bMat cert.m hmk i + 2 * ((eAlloc i : ℝ) + 1) * Real.log 2 := fun i => by
        have h1 := heLo i
        have h2 : (1024 : ℝ) / (S_NAT : ℝ) ≤ (cert.epsNum : ℝ) / (S_NAT : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hcEps) (by unfold S_NAT; norm_num)
        have hln2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num); nlinarith
      exact checkW4FastPrefixCert_sound cert hchk bMat hcleanC hmk hpref hT0 hd0Rhs hb0 pAlloc eAlloc hsumPC hsumEC ht hs hpHi hpLo2 heLo2 heHi)
    hT0_le hcol_le seed1 seed2 w hmem hnz hle_b0 hcellEq hle_v
end HermiteSVP.W4.RandMath

#print axioms HermiteSVP.W4.RandMath.randCps_bind_map
#print axioms HermiteSVP.W4.RandMath.key5Cmp_spec
#print axioms HermiteSVP.W4.RandMath.iterBitonicSort_eq_bitonicSort
#print axioms HermiteSVP.W4.RandMath.qcnt256_dec
#print axioms HermiteSVP.W4.RandMath.w4_birthday_prob_ge_99_100
#print axioms HermiteSVP.W4.RandMath.w4_collision_implies_hermite
#print axioms HermiteSVP.W4.RandMath.w4_collision_implies_hermite_fast
