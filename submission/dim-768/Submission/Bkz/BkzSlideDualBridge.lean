import Submission.BkzMath.DualInsertMath
import Submission.Bkz.BkzChernoffFarkas

/-!
# Self-Dual `P0 + Dual-HKZ + Single-Cut Bridge` (`SlideDual` & Mirror `DualSlide`) Bridge

Pure-math bridge and pure-`Nat` `O(s)` Farkas LP dual verifier for Wave-3 Phase 3.3 Self-Dual BKZ:
1. **`SlideDualProfile s β₁ slackNat d`**:
   Log-GSO polytope of `P0([0, β₁))` + `Left Dual-HKZ([1, β₁))` + `Right Dual-HKZ([β₁, s))` +
   `Single-Cut Bridges` (`Lovász(β₁-1, β₁)`, `Dual([1, β₁+1))`, `Primal([β₁-1, min(2*β₁-1, s)))`) +
   `Tail-Trim (d (s - 1) ≤ 0)`.
2. **Pure-`Nat` `O(s)` `slideTeleCheckNat` & `mkSlideDualChernoffProfile`**:
   Zero `Int`, zero `Rat`, zero `gcd`, zero lag-pointers — certifies `ChernoffProfile s gsRatio`
   for every `s ∈ (β₁, 2 * β₁]` (`β₁ = 40`: `s = 41..80` up to `2^{200.74}`; `β₁ = 64`: `s = 65..96`
   up to `2^{236.52}`).
3. **Automatic `(37/50)` LLL Derivations**:
   - `primalClean99_lll_first`: `(99/100)`-Primal-SVP on `[a, b)` automatically implies
     `(37/50) * ‖b*_a‖² ≤ ‖b*_{a+1}‖²` (zero extra LLL at `(0, 1)`!).
   - `dualClean99_lll_last`: `(99/100)`-Dual-SVP on `[a, b)` automatically implies
     `(37/50) * ‖b*_{b-2}‖² ≤ ‖b*_{b-1}‖²` (zero extra LLL inside `Dual-HKZ`!).
4. **Subblock Monotonicity under Tail-Trim**:
   - `primalClean99_subblock`: `[a, b)` primal-clean implies `[a, b')` primal-clean (`a < b' ≤ b`).
   - `dualClean99_subblock`: `[a, b)` dual-clean implies `[a', b)` dual-clean (`a ≤ a' < b`).
5. **Direct `SlideDual` & Mirror-Symmetric `DualSlide` Lattice Bridges**:
   - `slideDualProfile_of_clean_lattice`: certifies Primal-Enum on `SlideDual` blocks.
   - `slideDualProfile_of_clean_dualSlide_lattice`: under index reversal `u ↦ s - 1 - u`,
     certifies Dual-Enum on mirror `DualSlide` blocks (`D0 + Primal-HKZ + Single-Cut Bridge`)
     using the EXACT SAME `SlideDualProfile` certificates (`≤ 2^{141.36}` for `s = 41..64`!).
6. **Single-Integer `D[base + m_cut]` Monotone Termination**:
   Every `P0` / `Dual-HKZ` step preserves `D[base + m_cut]` identically, while every Single-Cut
   Bridge step strictly drops `D[base + m_cut]` by `< 99/100`, eliminating cycling completely.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

namespace HermiteSVP.Bkz.SlideDualBridge

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.Bkz.DualSvp HermiteSVP.Bkz.DualInsert

/-! ## Section 1: `SlideDualProfile` & Pure-`Nat` `O(s)` Telescoping Verifier -/

/-- Log-Gram–Schmidt polytope for `P0 + Dual-HKZ + Single-Cut Bridge + Tail-Trim` on `s` vectors
with cut `m_cut = β₁` (`β₁ < s ≤ 2 * β₁`). -/
structure SlideDualProfile (s β₁ slackNat : Nat) (d : Nat → ℝ) : Prop where
  hβ : 2 ≤ β₁
  hβ96 : β₁ ≤ 96
  hs_lo : β₁ < s
  hs_hi : s ≤ 2 * β₁
  hd0 : d 0 = 0
  hlll : ∀ j < s - 1, d j - d (j + 1) ≤ (5051776 : ℝ) / 16777216
  htrim : d (s - 1) ≤ 0
  hp0 : -(∑ j ∈ Finset.Ico 1 β₁, d j) ≤
    ((β₁ * (lnGbCENat96 β₁ + slackNat) : Nat) : ℝ) / 16777216
  hpb :
    let stop := min (2 * β₁ - 1) s
    let Lb := stop - (β₁ - 1)
    ((Lb - 1 : Nat) : ℝ) * d (β₁ - 1) - (∑ j ∈ Finset.Ico β₁ stop, d j) ≤
      ((Lb * (lnGbCENat96 Lb + slackNat) : Nat) : ℝ) / 16777216
  hdual : ∀ i, 2 ≤ i → i < s →
    let start := if i ≤ β₁ then 1 else β₁
    let L := i + 1 - start
    (∑ j ∈ Finset.Ico start i, d j) - ((L - 1 : Nat) : ℝ) * d i ≤
      ((L * (lnGbCENat96 L + slackNat) : Nat) : ℝ) / 16777216

/-- Exact `Nat` sum of left (`2 ≤ i ≤ β₁`) and right (`β₁ < i < s`) dual multipliers. -/
def sumLeftD (β₁ : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, u) :: rest => (if Nat.ble i β₁ then u else 0) + sumLeftD β₁ rest

def sumRightD (β₁ s : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, u) :: rest => (if Nat.blt β₁ i && Nat.blt i s then u else 0) + sumRightD β₁ s rest

/-- Exact `Nat` RHS sum of dual constraints in `SlideDualProfile`. -/
def rhsDualSlide (β₁ slackNat : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, u) :: rest =>
      let L := if Nat.ble i β₁ then i else i + 1 - β₁
      u * L * (lnGbCENat96 L + slackNat) + rhsDualSlide β₁ slackNat rest

/-- Check all keys `(i, u)` in `mD` satisfy `2 ≤ i < s` and are strictly sorted. -/
def isValidSlideD (s : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (i, _) :: rest => Nat.ble 2 i && Nat.blt i s && isSortedFrom (i + 1) rest && allLtS s rest
where
  allLtS (s : Nat) : List (Nat × Nat) → Bool
    | [] => true
    | (i, _) :: rest => Nat.blt i s && allLtS s rest

/-- Pure-`Nat` `O(s)` telescoping loop for `SlideDualProfile` using `O(1)` `weightAt` popping
(with `stop` and `Lb` precomputed once outside the loop for fast kernel reduction). -/
def slideTeleLoop (s β₁ stop Lb D vP0 vPb : Nat) :
    Nat → Nat → WeightSpec → Nat → Nat → Nat → Nat → List (Nat × Nat) → Option Nat
  | 0, _, _, _, _, _, sumQ, _ => some sumQ
  | rem + 1, j, ws, qCur, winL, winR, sumQ, curD =>
      let (wP, wN, ws') := weightAt ws j
      let (uj, curD') := popAt j curD
      if Nat.ble 2 j then
        if Nat.ble j β₁ then
          if Nat.ble uj winL then
            let winL' := winL - uj
            let posPb := if Nat.beq j (β₁ - 1) then (Lb - 1) * vPb else 0
            let posD := if Nat.blt j β₁ then winL' else winR
            let negP0 := if Nat.blt j β₁ then vP0 else 0
            let negPb := if Nat.ble β₁ j && Nat.blt j stop then vPb else 0
            let negD := (j - 1) * uj
            let addTerm := D * wP + negP0 + negPb + negD
            let subTerm := D * wN + posPb + posD
            if Nat.ble subTerm (qCur + addTerm) then
              slideTeleLoop s β₁ stop Lb D vP0 vPb rem (j + 1) ws' (qCur + addTerm - subTerm) winL' winR (sumQ + qCur) curD'
            else none
          else none
        else
          if Nat.ble uj winR then
            let winR' := winR - uj
            let posPb := if Nat.beq j (β₁ - 1) then (Lb - 1) * vPb else 0
            let posD := winR'
            let negPb := if Nat.ble β₁ j && Nat.blt j stop then vPb else 0
            let negD := (j - β₁) * uj
            let addTerm := D * wP + negPb + negD
            let subTerm := D * wN + posPb + posD
            if Nat.ble subTerm (qCur + addTerm) then
              slideTeleLoop s β₁ stop Lb D vP0 vPb rem (j + 1) ws' (qCur + addTerm - subTerm) winL winR' (sumQ + qCur) curD'
            else none
          else none
      else
        -- `j = 1`
        let posPb := if Nat.beq j (β₁ - 1) then (Lb - 1) * vPb else 0
        let posD := winL
        let negP0 := vP0
        let addTerm := D * wP + negP0
        let subTerm := D * wN + posPb + posD
        if Nat.ble subTerm (qCur + addTerm) then
          slideTeleLoop s β₁ stop Lb D vP0 vPb rem (j + 1) ws' (qCur + addTerm - subTerm) winL winR (sumQ + qCur) curD'
        else none

/-- Pure-`Nat` check certifying `D * ∑_{j=1}^{s-1} w(j) * d(j) ≤ rhsUB / 2^24` on `SlideDualProfile`. -/
def slideTeleCheckNat (s β₁ slackNat D : Nat) (w : WeightSpec)
    (t0 vP0 vPb : Nat) (mD : List (Nat × Nat)) (rhsUB : Nat) : Bool :=
  if Nat.ble 2 β₁ && Nat.ble β₁ 96 && Nat.blt β₁ s && Nat.ble s (2 * β₁) && isValidSlideD s mD then
    let stop := if Nat.ble (2 * β₁ - 1) s then 2 * β₁ - 1 else s
    let Lb := stop - (β₁ - 1)
    let winL0 := sumLeftD β₁ mD
    let winR0 := sumRightD β₁ s mD
    match slideTeleLoop s β₁ stop Lb D vP0 vPb (s - 1) 1 w t0 winL0 winR0 0 mD with
    | some sumQ =>
        let rhsP0 := vP0 * β₁ * (lnGbCENat96 β₁ + slackNat)
        let rhsPb := vPb * Lb * (lnGbCENat96 Lb + slackNat)
        let rhsD := rhsDualSlide β₁ slackNat mD
        Nat.ble (sumQ * 5051776 + rhsP0 + rhsPb + rhsD) rhsUB
    | none => false
  else false

private lemma ble_ite_eq_min' (a b : Nat) : (if Nat.ble a b then a else b) = min a b := by
  by_cases h : a ≤ b
  · rw [Nat.ble_eq_true_of_le h, ite_eq_left rfl, Nat.min_eq_left h]
  · have hf : Nat.ble a b = false := by
      cases hc : Nat.ble a b
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hc) h
    rw [hf, ite_eq_right (by decide), Nat.min_eq_right (by omega)]

/-! ### Helper Lemmas for `slideTeleCheckNat_sound` -/

private lemma nat_beq_false' {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

private lemma nat_blt_true' {a b : Nat} (h : a < b) : Nat.blt a b = true := by
  simp [Nat.blt, Nat.ble_eq_true_of_le h]

private lemma nat_blt_false' {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases hb : Nat.blt a b
  · rfl
  · have : a < b := Nat.le_of_ble_eq_true hb; omega

private lemma weightAt_spec' (ws : WeightSpec) (j : Nat) :
    let (wP, wN, ws') := weightAt ws j
    weightValR ws j j = (wP : ℝ) - (wN : ℝ) ∧
      ∀ r, j < r → weightValR ws' (j + 1) r = weightValR ws j r := by
  cases ws with
  | unitNeg t =>
    refine ⟨?_, fun _ _ => rfl⟩
    simp only [weightAt, weightValR]
    by_cases h : j = t
    · subst h; simp [Nat.beq_refl]
    · simp [h, nat_beq_false' h]
  | unitPos t =>
    refine ⟨?_, fun _ _ => rfl⟩
    simp only [weightAt, weightValR]
    by_cases h : j = t
    · subst h; simp [Nat.beq_refl]
    · simp [h, nat_beq_false' h]
  | negList alphas =>
    cases alphas with
    | nil =>
      refine ⟨by simp [weightAt, weightValR], fun r _ => by simp [weightAt, weightValR]⟩
    | cons a rest =>
      refine ⟨by simp [weightAt, weightValR], fun r hr => ?_⟩
      simp only [weightAt, weightValR]
      have hsub : r - j = (r - (j + 1)) + 1 := by omega
      rw [hsub]
      simp [List.getD]

private lemma isSortedFrom_mono' {lo₁ lo₂ : Nat} {l : List (Nat × Nat)}
    (hle : lo₁ ≤ lo₂) (hs : isSortedFrom lo₂ l = true) : isSortedFrom lo₁ l = true := by
  cases l with
  | nil => rfl
  | cons p rest =>
    rcases p with ⟨i, v⟩
    unfold isSortedFrom at hs ⊢
    simp only [Bool.and_eq_true] at hs ⊢
    exact ⟨Nat.ble_eq_true_of_le (hle.trans (Nat.le_of_ble_eq_true hs.1)), hs.2⟩

private lemma lookupNat_eq_zero_of_lt' {lo k : Nat} {l : List (Nat × Nat)}
    (hs : isSortedFrom lo l = true) (hk : k < lo) : lookupNat k l = 0 := by
  induction l generalizing lo with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨i, v⟩
    unfold isSortedFrom at hs
    simp only [Bool.and_eq_true] at hs
    have hli : lo ≤ i := Nat.le_of_ble_eq_true hs.1
    have hne : Nat.beq i k = false := nat_beq_false' (by omega)
    unfold lookupNat; rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact ih hs.2 (by omega)

private lemma popAt_spec' {j : Nat} {l : List (Nat × Nat)} (hs : isSortedFrom j l = true) :
    (popAt j l).1 = lookupNat j l ∧
      isSortedFrom (j + 1) (popAt j l).2 = true ∧
      (∀ k, j < k → lookupNat k (popAt j l).2 = lookupNat k l) := by
  cases l with
  | nil => exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | cons p rest =>
    rcases p with ⟨i, v⟩
    unfold isSortedFrom at hs
    simp only [Bool.and_eq_true] at hs
    have hji : j ≤ i := Nat.le_of_ble_eq_true hs.1
    by_cases heq : i = j
    · subst heq
      have hbeq : Nat.beq i i = true := Nat.beq_refl i
      refine ⟨by simp [popAt, lookupNat], by simpa [popAt, hbeq] using hs.2, fun k hk => ?_⟩
      have hne : Nat.beq i k = false := nat_beq_false' (by omega)
      simp [popAt, lookupNat, hne]
    · have hbeq : Nat.beq i j = false := nat_beq_false' heq
      have hgt : j + 1 ≤ i := by omega
      refine ⟨?_, ?_, fun k _ => by simp [popAt, hbeq]⟩
      · simp only [popAt, lookupNat, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact (lookupNat_eq_zero_of_lt' hs.2 (by omega)).symm
      · simp only [popAt, hbeq, Bool.false_eq_true, ↓reduceIte]
        unfold isSortedFrom; simp only [Bool.and_eq_true]
        exact ⟨Nat.ble_eq_true_of_le hgt, hs.2⟩

private lemma isValidSlideD_spec {s : Nat} {mD : List (Nat × Nat)} (hv : isValidSlideD s mD = true) :
    isSortedFrom 2 mD = true ∧ ∀ k, s ≤ k → lookupNat k mD = 0 := by
  cases mD with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons p rest =>
    rcases p with ⟨i, u⟩
    unfold isValidSlideD at hv
    simp only [Bool.and_eq_true] at hv
    rcases hv with ⟨⟨⟨h2, his⟩, hsort⟩, hall⟩
    have hsort2 : isSortedFrom 2 ((i, u) :: rest) = true := by
      unfold isSortedFrom; simp [h2, hsort]
    have hlt_all : ∀ (l : List (Nat × Nat)), isValidSlideD.allLtS s l = true → ∀ k, s ≤ k → lookupNat k l = 0 := by
      intro l
      induction l with
      | nil => intros; rfl
      | cons q tl ih =>
        rcases q with ⟨j, v⟩
        intro ha k hk
        unfold isValidSlideD.allLtS at ha
        simp only [Bool.and_eq_true] at ha
        have hj : j < s := Nat.le_of_ble_eq_true ha.1
        have hne : Nat.beq j k = false := nat_beq_false' (by omega)
        unfold lookupNat; rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih ha.2 k hk
    refine ⟨hsort2, fun k hk => ?_⟩
    have hi_lt : i < s := Nat.le_of_ble_eq_true his
    have hne : Nat.beq i k = false := nat_beq_false' (by omega)
    unfold lookupNat; rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact hlt_all rest hall k hk

private lemma sumLeftD_eq {β₁ : Nat} :
    ∀ (l : List (Nat × Nat)) (lo : Nat), isSortedFrom lo l = true →
      sumLeftD β₁ l = ∑ i ∈ Finset.Icc lo β₁, lookupNat i l
  | [], lo, _ => by simp [sumLeftD, lookupNat]
  | (i, u) :: rest, lo, hs => by
    unfold isSortedFrom at hs; simp only [Bool.and_eq_true] at hs
    have hloi : lo ≤ i := Nat.le_of_ble_eq_true hs.1
    unfold sumLeftD
    rw [sumLeftD_eq rest (i + 1) hs.2]
    by_cases hib : i ≤ β₁
    · rw [Nat.ble_eq_true_of_le hib]; simp only [↓reduceIte]
      have hsplit : Finset.Icc lo β₁ = Finset.Ico lo i ∪ insert i (Finset.Icc (i + 1) β₁) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_insert]; omega
      have hdisj : Disjoint (Finset.Ico lo i) (insert i (Finset.Icc (i + 1) β₁)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Ico] at hx1; simp only [Finset.mem_insert, Finset.mem_Icc] at hx2; omega
      have hnot : i ∉ Finset.Icc (i + 1) β₁ := by simp
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert hnot]
      have hleft0 : ∑ x ∈ Finset.Ico lo i, lookupNat x ((i, u) :: rest) = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        have hsi : isSortedFrom i ((i, u) :: rest) = true := by
          unfold isSortedFrom; simp [Nat.ble_eq_true_of_le le_rfl, hs.2]
        exact lookupNat_eq_zero_of_lt' hsi (Finset.mem_Ico.mp hx).2
      have hmid : lookupNat i ((i, u) :: rest) = u := by simp [lookupNat]
      have hright : ∑ x ∈ Finset.Icc (i + 1) β₁, lookupNat x ((i, u) :: rest) =
          ∑ x ∈ Finset.Icc (i + 1) β₁, lookupNat x rest := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : Nat.beq i x = false := nat_beq_false' (by have := (Finset.mem_Icc.mp hx).1; omega)
        simp [lookupNat, hne]
      rw [hleft0, hmid, hright]; omega
    · have hble : Nat.ble i β₁ = false := by
        cases h : Nat.ble i β₁
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true h) hib
      rw [hble]; simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      have hempty : Finset.Icc (i + 1) β₁ = ∅ := by ext x; simp; omega
      rw [hempty, Finset.sum_empty]
      symm; apply Finset.sum_eq_zero; intro x hx
      have hsi : isSortedFrom i ((i, u) :: rest) = true := by
        unfold isSortedFrom; simp [Nat.ble_eq_true_of_le le_rfl, hs.2]
      exact lookupNat_eq_zero_of_lt' hsi (by have := (Finset.mem_Icc.mp hx).2; omega)

private lemma sumRightD_eq {β₁ s : Nat} :
    ∀ (l : List (Nat × Nat)) (lo : Nat), isSortedFrom lo l = true →
      sumRightD β₁ s l = ∑ i ∈ Finset.Ico (max lo (β₁ + 1)) s, lookupNat i l
  | [], lo, _ => by simp [sumRightD, lookupNat]
  | (i, u) :: rest, lo, hs => by
    unfold isSortedFrom at hs; simp only [Bool.and_eq_true] at hs
    have hloi : lo ≤ i := Nat.le_of_ble_eq_true hs.1
    unfold sumRightD
    rw [sumRightD_eq rest (i + 1) hs.2]
    by_cases hi : β₁ < i ∧ i < s
    · rw [nat_blt_true' hi.1, nat_blt_true' hi.2]; simp only [Bool.and_self, ↓reduceIte]
      have hmax_next : max (i + 1) (β₁ + 1) = i + 1 := by omega
      rw [hmax_next]
      have hsplit : Finset.Ico (max lo (β₁ + 1)) s =
          Finset.Ico (max lo (β₁ + 1)) i ∪ insert i (Finset.Ico (i + 1) s) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert]; omega
      have hdisj : Disjoint (Finset.Ico (max lo (β₁ + 1)) i) (insert i (Finset.Ico (i + 1) s)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Ico] at hx1; simp only [Finset.mem_insert, Finset.mem_Ico] at hx2; omega
      have hnot : i ∉ Finset.Ico (i + 1) s := by simp
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert hnot]
      have hleft0 : ∑ x ∈ Finset.Ico (max lo (β₁ + 1)) i, lookupNat x ((i, u) :: rest) = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        have hsi : isSortedFrom i ((i, u) :: rest) = true := by
          unfold isSortedFrom; simp [Nat.ble_eq_true_of_le le_rfl, hs.2]
        exact lookupNat_eq_zero_of_lt' hsi (Finset.mem_Ico.mp hx).2
      have hmid : lookupNat i ((i, u) :: rest) = u := by simp [lookupNat]
      have hright : ∑ x ∈ Finset.Ico (i + 1) s, lookupNat x ((i, u) :: rest) =
          ∑ x ∈ Finset.Ico (i + 1) s, lookupNat x rest := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : Nat.beq i x = false := nat_beq_false' (by have := (Finset.mem_Ico.mp hx).1; omega)
        simp [lookupNat, hne]
      rw [hleft0, hmid, hright]; omega
    · by_cases hi1 : i ≤ β₁
      · rw [nat_blt_false' hi1]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_add]
        have hm1 : max lo (β₁ + 1) = β₁ + 1 := by omega
        have hm2 : max (i + 1) (β₁ + 1) = β₁ + 1 := by omega
        rw [hm1, hm2]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : Nat.beq i x = false := nat_beq_false' (by have := (Finset.mem_Ico.mp hx).1; omega)
        simp [lookupNat, hne]
      · have his : s ≤ i := by omega
        rw [nat_blt_false' his]; simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, zero_add]
        have hempty : Finset.Ico (max (i + 1) (β₁ + 1)) s = ∅ := by ext x; simp; omega
        rw [hempty, Finset.sum_empty]
        symm; apply Finset.sum_eq_zero; intro x hx
        have hsi : isSortedFrom i ((i, u) :: rest) = true := by
          unfold isSortedFrom; simp [Nat.ble_eq_true_of_le le_rfl, hs.2]
        exact lookupNat_eq_zero_of_lt' hsi (by have := (Finset.mem_Ico.mp hx).2; omega)

private lemma rhsDualSlide_eq {β₁ slackNat s : Nat} :
    ∀ (l : List (Nat × Nat)) (lo : Nat), isSortedFrom lo l = true →
      (∀ k, s ≤ k → lookupNat k l = 0) →
      rhsDualSlide β₁ slackNat l =
        ∑ i ∈ Finset.Ico lo s,
          let L := if i ≤ β₁ then i else i + 1 - β₁
          lookupNat i l * L * (lnGbCENat96 L + slackNat)
  | [], lo, _, _ => by simp [rhsDualSlide, lookupNat]
  | (i, u) :: rest, lo, hs, hbound => by
    unfold isSortedFrom at hs; simp only [Bool.and_eq_true] at hs
    have hloi : lo ≤ i := Nat.le_of_ble_eq_true hs.1
    have hbound_rest : ∀ k, s ≤ k → lookupNat k rest = 0 := by
      intro k hk
      have h0 := hbound k hk
      by_cases hik : i = k
      · subst hik; exact lookupNat_eq_zero_of_lt' hs.2 (by omega)
      · have hne : Nat.beq i k = false := nat_beq_false' hik
        simpa [lookupNat, hne] using h0
    unfold rhsDualSlide
    rw [rhsDualSlide_eq rest (i + 1) hs.2 hbound_rest]
    by_cases his : i < s
    · have hL : (if Nat.ble i β₁ then i else i + 1 - β₁) = (if i ≤ β₁ then i else i + 1 - β₁) := by
        by_cases h : i ≤ β₁
        · simp [Nat.ble_eq_true_of_le h, h]
        · have hb : Nat.ble i β₁ = false := by
            cases h' : Nat.ble i β₁
            · rfl
            · exact absurd (Nat.le_of_ble_eq_true h') h
          simp [hb, h]
      rw [hL]
      have hsplit : Finset.Ico lo s = Finset.Ico lo i ∪ insert i (Finset.Ico (i + 1) s) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert]; omega
      have hdisj : Disjoint (Finset.Ico lo i) (insert i (Finset.Ico (i + 1) s)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Ico] at hx1; simp only [Finset.mem_insert, Finset.mem_Ico] at hx2; omega
      have hnot : i ∉ Finset.Ico (i + 1) s := by simp
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert hnot]
      have hleft0 : ∑ x ∈ Finset.Ico lo i,
          lookupNat x ((i, u) :: rest) * (if x ≤ β₁ then x else x + 1 - β₁) *
            (lnGbCENat96 (if x ≤ β₁ then x else x + 1 - β₁) + slackNat) = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        have hsi : isSortedFrom i ((i, u) :: rest) = true := by
          unfold isSortedFrom; simp [Nat.ble_eq_true_of_le le_rfl, hs.2]
        rw [lookupNat_eq_zero_of_lt' hsi (Finset.mem_Ico.mp hx).2]; simp
      have hmid : lookupNat i ((i, u) :: rest) = u := by simp [lookupNat]
      have hright : ∑ x ∈ Finset.Ico (i + 1) s,
          lookupNat x ((i, u) :: rest) * (if x ≤ β₁ then x else x + 1 - β₁) *
            (lnGbCENat96 (if x ≤ β₁ then x else x + 1 - β₁) + slackNat) =
          ∑ x ∈ Finset.Ico (i + 1) s,
          lookupNat x rest * (if x ≤ β₁ then x else x + 1 - β₁) *
            (lnGbCENat96 (if x ≤ β₁ then x else x + 1 - β₁) + slackNat) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : Nat.beq i x = false := nat_beq_false' (by have := (Finset.mem_Ico.mp hx).1; omega)
        simp [lookupNat, hne]
      rw [hleft0, hmid, hright, zero_add]
    · have hu0 : u = 0 := by
        have h0 := hbound i (by omega)
        simpa [lookupNat] using h0
      subst hu0
      have hempty : Finset.Ico (i + 1) s = ∅ := by ext x; simp; omega
      rw [hempty, Finset.sum_empty]
      simp only [Nat.zero_mul, zero_add]
      symm; apply Finset.sum_eq_zero; intro x hx
      have hsi : isSortedFrom i ((i, 0) :: rest) = true := by
        unfold isSortedFrom; simp [Nat.ble_eq_true_of_le le_rfl, hs.2]
      rw [lookupNat_eq_zero_of_lt' hsi (by have := (Finset.mem_Ico.mp hx).2; omega)]; simp

/-- Exact telescoping identity proved by induction over `slideTeleLoop`. -/
private theorem slideTeleLoop_sound {s β₁ D vP0 vPb : Nat}
    {mD : List (Nat × Nat)} {d : Nat → ℝ}
    (hβ : 2 ≤ β₁) (hs_lo : β₁ < s) (hs_hi : s ≤ 2 * β₁)
    (hlll : ∀ j < s - 1, d j - d (j + 1) ≤ (5051776 : ℝ) / 16777216)
    (htrim : d (s - 1) ≤ 0) :
    let stop := min (2 * β₁ - 1) s
    let Lb := stop - (β₁ - 1)
    let bkzCoeff : Nat → ℝ := fun j =>
      (if j = β₁ - 1 then ((Lb - 1 : Nat) : ℝ) * (vPb : ℝ) else 0) +
      (if j < β₁ then ((∑ i ∈ Finset.Icc (max 2 (j + 1)) β₁, lookupNat i mD : Nat) : ℝ)
        else ((∑ i ∈ Finset.Ico (j + 1) s, lookupNat i mD : Nat) : ℝ)) -
      (if j < β₁ then (vP0 : ℝ) else 0) -
      (if β₁ ≤ j ∧ j < stop then (vPb : ℝ) else 0) -
      (if 2 ≤ j then (if j ≤ β₁ then ((j - 1 : Nat) : ℝ) else ((j - β₁ : Nat) : ℝ)) * (lookupNat j mD : ℝ) else 0)
    ∀ (rem j : Nat) (ws : WeightSpec) (qCur winL winR sumQ : Nat) (curD : List (Nat × Nat)) (sumOut : Nat),
      1 ≤ j → j + rem = s →
      isSortedFrom (max 2 j) curD = true →
      (∀ k, max 2 j ≤ k → lookupNat k curD = lookupNat k mD) →
      winL = ∑ i ∈ Finset.Icc (max 2 j) β₁, lookupNat i mD →
      winR = ∑ i ∈ Finset.Ico (max j (β₁ + 1)) s, lookupNat i mD →
      slideTeleLoop s β₁ stop Lb D vP0 vPb rem j ws qCur winL winR sumQ curD = some sumOut →
      ((qCur : ℝ) * d (j - 1) +
        ∑ r ∈ Finset.Ico j s, ((D : ℝ) * weightValR ws j r - bkzCoeff r) * d r) ≤
        (((sumOut - sumQ : Nat) : ℝ) * 5051776) / 16777216 ∧ sumQ ≤ sumOut := by
  intro stop Lb bkzCoeff rem
  induction rem with
  | zero =>
    intro j ws qCur winL winR sumQ curD sumOut hj hjs _ _ _ _ hloop
    simp only [slideTeleLoop, Option.some.injEq] at hloop
    subst hloop
    have hj_eq : j = s := by omega
    rw [hj_eq, Finset.Ico_self, Finset.sum_empty, add_zero, Nat.sub_self, Nat.cast_zero, zero_mul, zero_div]
    exact ⟨mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) htrim, le_rfl⟩
  | succ rem ih =>
    intro j ws qCur winL winR sumQ curD sumOut hj hjs hsort hlook hwinL hwinR hloop
    have hjs_lt : j < s := by omega
    have hw := weightAt_spec' ws j
    set wP := (weightAt ws j).1
    set wN := (weightAt ws j).2.1
    set ws' := (weightAt ws j).2.2
    have hw_j : weightValR ws j j = (wP : ℝ) - (wN : ℝ) := hw.1
    have hw_gt : ∀ r, j < r → weightValR ws' (j + 1) r = weightValR ws j r := hw.2
    have hstep_gen : ∀ (qNext winL' winR' : Nat) (curD' : List (Nat × Nat)),
        isSortedFrom (max 2 (j + 1)) curD' = true →
        (∀ k, max 2 (j + 1) ≤ k → lookupNat k curD' = lookupNat k mD) →
        winL' = ∑ i ∈ Finset.Icc (max 2 (j + 1)) β₁, lookupNat i mD →
        winR' = ∑ i ∈ Finset.Ico (max (j + 1) (β₁ + 1)) s, lookupNat i mD →
        ((qNext : ℝ) - (qCur : ℝ) = (D : ℝ) * weightValR ws j j - bkzCoeff j) →
        slideTeleLoop s β₁ stop Lb D vP0 vPb rem (j + 1) ws' qNext winL' winR' (sumQ + qCur) curD' = some sumOut →
        ((qCur : ℝ) * d (j - 1) +
          ∑ r ∈ Finset.Ico j s, ((D : ℝ) * weightValR ws j r - bkzCoeff r) * d r) ≤
          (((sumOut - sumQ : Nat) : ℝ) * 5051776) / 16777216 ∧ sumQ ≤ sumOut := by
      intro qNext winL' winR' curD' hs' hl' hL' hR' hqEq hrec
      have ⟨hih, hle_sum⟩ := ih (j + 1) ws' qNext winL' winR' (sumQ + qCur) curD' sumOut
        (by omega) (by omega) hs' hl' hL' hR' hrec
      have hsplit : Finset.Ico j s = insert j (Finset.Ico (j + 1) s) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hws_sum : ∑ r ∈ Finset.Ico (j + 1) s, ((D : ℝ) * weightValR ws' (j + 1) r - bkzCoeff r) * d r =
          ∑ r ∈ Finset.Ico (j + 1) s, ((D : ℝ) * weightValR ws j r - bkzCoeff r) * d r := by
        refine Finset.sum_congr rfl fun r hr => by rw [hw_gt r (by have := (Finset.mem_Ico.mp hr).1; omega)]
      rw [hws_sum, show j + 1 - 1 = j by omega] at hih
      have hj1 : j - 1 + 1 = j := by omega
      have hlll_j : d (j - 1) - d j ≤ (5051776 : ℝ) / 16777216 := by
        have h := hlll (j - 1) (by omega); rwa [hj1] at h
      have hq_lll : (qCur : ℝ) * (d (j - 1) - d j) ≤ ((qCur : ℝ) * 5051776) / 16777216 := by
        have h1 := mul_le_mul_of_nonneg_left hlll_j (Nat.cast_nonneg qCur)
        linarith [show (qCur : ℝ) * ((5051776 : ℝ) / 16777216) = ((qCur : ℝ) * 5051776) / 16777216 by ring]
      have hsub_nat : sumOut - sumQ = qCur + (sumOut - (sumQ + qCur)) := by omega
      have hsub_R : ((sumOut - sumQ : Nat) : ℝ) = (qCur : ℝ) + ((sumOut - (sumQ + qCur) : Nat) : ℝ) := by
        exact_mod_cast hsub_nat
      refine ⟨?_, by omega⟩
      rw [hsub_R, ← hqEq]
      have halg : (qCur : ℝ) * d (j - 1) + (((qNext : ℝ) - (qCur : ℝ)) * d j +
          ∑ r ∈ Finset.Ico (j + 1) s, ((D : ℝ) * weightValR ws j r - bkzCoeff r) * d r) =
          (qCur : ℝ) * (d (j - 1) - d j) +
          ((qNext : ℝ) * d j + ∑ r ∈ Finset.Ico (j + 1) s, ((D : ℝ) * weightValR ws j r - bkzCoeff r) * d r) := by ring
      linarith [show (((qCur : ℝ) + ((sumOut - (sumQ + qCur) : Nat) : ℝ)) * 5051776) / 16777216 =
        ((qCur : ℝ) * 5051776) / 16777216 + (((sumOut - (sumQ + qCur) : Nat) : ℝ) * 5051776) / 16777216 by ring]
    unfold slideTeleLoop at hloop
    dsimp only [] at hloop
    by_cases hj2 : 2 ≤ j
    · rw [Nat.ble_eq_true_of_le hj2] at hloop; simp only [↓reduceIte] at hloop
      have hsort_j : isSortedFrom j curD = true := by simpa [show max 2 j = j by omega] using hsort
      have ⟨hpop1, hpop2, hpop3⟩ := popAt_spec' hsort_j
      have huj_eq : (popAt j curD).1 = lookupNat j mD := by rw [hpop1, hlook j (by omega)]
      have hmax_next : max 2 (j + 1) = j + 1 := by omega
      have hs' : isSortedFrom (max 2 (j + 1)) (popAt j curD).2 = true := by rw [hmax_next]; exact hpop2
      have hl' : ∀ k, max 2 (j + 1) ≤ k → lookupNat k (popAt j curD).2 = lookupNat k mD := fun k hk => by
        rw [hpop3 k (by omega), hlook k (by omega)]
      by_cases hjb : j ≤ β₁
      · rw [Nat.ble_eq_true_of_le hjb] at hloop; simp only [↓reduceIte] at hloop
        by_cases hle_win : (popAt j curD).1 ≤ winL
        · rw [Nat.ble_eq_true_of_le hle_win] at hloop; simp only [↓reduceIte] at hloop
          set posPb := if Nat.beq j (β₁ - 1) then (Lb - 1) * vPb else 0
          set posD := if Nat.blt j β₁ then winL - (popAt j curD).1 else winR
          set negP0 := if Nat.blt j β₁ then vP0 else 0
          set negPb := if Nat.ble β₁ j && Nat.blt j stop then vPb else 0
          set negD := (j - 1) * (popAt j curD).1
          set addTerm := D * wP + negP0 + negPb + negD
          set subTerm := D * wN + posPb + posD
          have hsub_le : subTerm ≤ qCur + addTerm := by
            by_contra hnot
            have hf : Nat.ble subTerm (qCur + addTerm) = false := by
              cases hc : Nat.ble subTerm (qCur + addTerm)
              · rfl
              · exact absurd (Nat.le_of_ble_eq_true hc) hnot
            rw [hf] at hloop; simp at hloop
          rw [Nat.ble_eq_true_of_le hsub_le] at hloop; simp only [↓reduceIte] at hloop
          have hwinL_split : winL = lookupNat j mD + ∑ i ∈ Finset.Icc (j + 1) β₁, lookupNat i mD := by
            rw [hwinL, show max 2 j = j by omega]
            have hset : Finset.Icc j β₁ = insert j (Finset.Icc (j + 1) β₁) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hset, Finset.sum_insert (by simp)]
          have hL' : winL - (popAt j curD).1 = ∑ i ∈ Finset.Icc (max 2 (j + 1)) β₁, lookupNat i mD := by
            rw [hmax_next, huj_eq]; omega
          have hR' : winR = ∑ i ∈ Finset.Ico (max (j + 1) (β₁ + 1)) s, lookupNat i mD := by
            rw [hwinR, show max j (β₁ + 1) = β₁ + 1 by omega, show max (j + 1) (β₁ + 1) = β₁ + 1 by omega]
          refine hstep_gen _ _ _ _ hs' hl' hL' hR' ?_ hloop
          rw [Nat.cast_sub hsub_le, Nat.cast_add]
          have hposPb : (posPb : ℝ) = (if j = β₁ - 1 then ((Lb - 1 : Nat) : ℝ) * (vPb : ℝ) else 0) := by
            dsimp only [posPb]; by_cases h : j = β₁ - 1
            · subst h; simp [Nat.beq_refl]
            · simp [h, nat_beq_false' h]
          have hposD : (posD : ℝ) =
              (if j < β₁ then ((∑ i ∈ Finset.Icc (max 2 (j + 1)) β₁, lookupNat i mD : Nat) : ℝ)
                else ((∑ i ∈ Finset.Ico (j + 1) s, lookupNat i mD : Nat) : ℝ)) := by
            dsimp only [posD]; by_cases h : j < β₁
            · rw [nat_blt_true' h, ite_eq_left rfl, ite_eq_left h, hL']
            · rw [nat_blt_false' (by omega), ite_eq_right (by decide), ite_eq_right h, hR',
                show max (j + 1) (β₁ + 1) = j + 1 by omega]
          have hnegP0 : (negP0 : ℝ) = (if j < β₁ then (vP0 : ℝ) else 0) := by
            dsimp only [negP0]; by_cases h : j < β₁
            · simp [nat_blt_true' h, h]
            · simp [nat_blt_false' (by omega), h]
          have hnegPb : (negPb : ℝ) = (if β₁ ≤ j ∧ j < stop then (vPb : ℝ) else 0) := by
            dsimp only [negPb]; by_cases h : β₁ ≤ j ∧ j < stop
            · simp [Nat.ble_eq_true_of_le h.1, nat_blt_true' h.2, h]
            · by_cases h1 : β₁ ≤ j
              · simp [Nat.ble_eq_true_of_le h1, nat_blt_false' (by omega : stop ≤ j), h]
              · have hb : Nat.ble β₁ j = false := by
                  cases hc : Nat.ble β₁ j
                  · rfl
                  · exact absurd (Nat.le_of_ble_eq_true hc) h1
                simp [hb, h]
          dsimp only [bkzCoeff, addTerm, subTerm, negD]
          rw [ite_eq_left hj2, ite_eq_left hjb, hw_j, huj_eq]
          simp only [Nat.cast_add, Nat.cast_mul, hposPb, hposD, hnegP0, hnegPb]
          ring
        · have hf : Nat.ble (popAt j curD).1 winL = false := by
            cases hc : Nat.ble (popAt j curD).1 winL
            · rfl
            · exact absurd (Nat.le_of_ble_eq_true hc) hle_win
          rw [hf] at hloop; simp at hloop
      · have hble_f : Nat.ble j β₁ = false := by
          cases hc : Nat.ble j β₁
          · rfl
          · exact absurd (Nat.le_of_ble_eq_true hc) hjb
        rw [hble_f] at hloop; simp only [Bool.false_eq_true, ↓reduceIte] at hloop
        by_cases hle_win : (popAt j curD).1 ≤ winR
        · rw [Nat.ble_eq_true_of_le hle_win] at hloop; simp only [↓reduceIte] at hloop
          set posPb := if Nat.beq j (β₁ - 1) then (Lb - 1) * vPb else 0
          set posD := winR - (popAt j curD).1
          set negPb := if Nat.ble β₁ j && Nat.blt j stop then vPb else 0
          set negD := (j - β₁) * (popAt j curD).1
          set addTerm := D * wP + negPb + negD
          set subTerm := D * wN + posPb + posD
          have hsub_le : subTerm ≤ qCur + addTerm := by
            by_contra hnot
            have hf : Nat.ble subTerm (qCur + addTerm) = false := by
              cases hc : Nat.ble subTerm (qCur + addTerm)
              · rfl
              · exact absurd (Nat.le_of_ble_eq_true hc) hnot
            rw [hf] at hloop; simp at hloop
          rw [Nat.ble_eq_true_of_le hsub_le] at hloop; simp only [↓reduceIte] at hloop
          have hwinR_split : winR = lookupNat j mD + ∑ i ∈ Finset.Ico (j + 1) s, lookupNat i mD := by
            rw [hwinR, show max j (β₁ + 1) = j by omega]
            have hset : Finset.Ico j s = insert j (Finset.Ico (j + 1) s) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hset, Finset.sum_insert (by simp)]
          have hL' : winL = ∑ i ∈ Finset.Icc (max 2 (j + 1)) β₁, lookupNat i mD := by
            rw [hwinL]
            have h1 : Finset.Icc (max 2 j) β₁ = ∅ := by ext x; simp; omega
            have h2 : Finset.Icc (max 2 (j + 1)) β₁ = ∅ := by ext x; simp; omega
            rw [h1, h2]
          have hR' : winR - (popAt j curD).1 = ∑ i ∈ Finset.Ico (max (j + 1) (β₁ + 1)) s, lookupNat i mD := by
            rw [show max (j + 1) (β₁ + 1) = j + 1 by omega, huj_eq]; omega
          refine hstep_gen _ _ _ _ hs' hl' hL' hR' ?_ hloop
          rw [Nat.cast_sub hsub_le, Nat.cast_add]
          have hne_pb : j ≠ β₁ - 1 := by omega
          have hnot_lt : ¬ j < β₁ := by omega
          have hposPb : (posPb : ℝ) = 0 := by dsimp only [posPb]; simp [nat_beq_false' hne_pb]
          have hnegPb : (negPb : ℝ) = (if β₁ ≤ j ∧ j < stop then (vPb : ℝ) else 0) := by
            dsimp only [negPb]; by_cases h : β₁ ≤ j ∧ j < stop
            · simp [Nat.ble_eq_true_of_le h.1, nat_blt_true' h.2, h]
            · simp [Nat.ble_eq_true_of_le (show β₁ ≤ j by omega), nat_blt_false' (by omega : stop ≤ j), h]
          dsimp only [bkzCoeff, addTerm, subTerm, posD, negD]
          rw [hR']
          simp only [hj2, hjb, hne_pb, hnot_lt, ↓reduceIte, hw_j, huj_eq,
            show max (j + 1) (β₁ + 1) = j + 1 by omega, Nat.cast_add, Nat.cast_mul, hposPb, hnegPb]
          ring
        · have hf : Nat.ble (popAt j curD).1 winR = false := by
            cases hc : Nat.ble (popAt j curD).1 winR
            · rfl
            · exact absurd (Nat.le_of_ble_eq_true hc) hle_win
          rw [hf] at hloop; simp at hloop
    · -- `j = 1`
      have hj1 : j = 1 := by omega
      subst hj1
      have hble2 : Nat.ble 2 1 = false := rfl
      rw [hble2] at hloop; simp only [Bool.false_eq_true, ↓reduceIte] at hloop
      set posPb := if Nat.beq 1 (β₁ - 1) then (Lb - 1) * vPb else 0
      set addTerm := D * wP + vP0
      set subTerm := D * wN + posPb + winL
      have hsub_le : subTerm ≤ qCur + addTerm := by
        by_contra hnot
        have hf : Nat.ble subTerm (qCur + addTerm) = false := by
          cases hc : Nat.ble subTerm (qCur + addTerm)
          · rfl
          · exact absurd (Nat.le_of_ble_eq_true hc) hnot
        rw [hf] at hloop; simp at hloop
      rw [Nat.ble_eq_true_of_le hsub_le] at hloop; simp only [↓reduceIte] at hloop
      have hsort_1 : isSortedFrom 1 curD = true := isSortedFrom_mono' (by decide : 1 ≤ 2) hsort
      have ⟨_, hpop2, hpop3⟩ := popAt_spec' hsort_1
      have hmax2 : max 2 (1 + 1) = 2 := rfl
      have hs' : isSortedFrom (max 2 (1 + 1)) (popAt 1 curD).2 = true := by rw [hmax2]; exact hpop2
      have hl' : ∀ k, max 2 (1 + 1) ≤ k → lookupNat k (popAt 1 curD).2 = lookupNat k mD := fun k hk => by
        rw [hpop3 k (by omega), hlook k (by omega)]
      have hL' : winL = ∑ i ∈ Finset.Icc (max 2 (1 + 1)) β₁, lookupNat i mD := by simpa [hmax2] using hwinL
      have hR' : winR = ∑ i ∈ Finset.Ico (max (1 + 1) (β₁ + 1)) s, lookupNat i mD := by
        rw [hwinR, show max 1 (β₁ + 1) = β₁ + 1 by omega, show max (1 + 1) (β₁ + 1) = β₁ + 1 by omega]
      refine hstep_gen _ _ _ _ hs' hl' hL' hR' ?_ hloop
      rw [Nat.cast_sub hsub_le, Nat.cast_add]
      have hposPb : (posPb : ℝ) = (if 1 = β₁ - 1 then ((Lb - 1 : Nat) : ℝ) * (vPb : ℝ) else 0) := by
        dsimp only [posPb]; by_cases h : 1 = β₁ - 1
        · rw [← h, Nat.beq_refl]; simp
        · simp [h, nat_beq_false' h]
      dsimp only [bkzCoeff, addTerm, subTerm]
      have h1lt : 1 < β₁ := by omega
      have h1n2 : ¬ 2 ≤ 1 := by omega
      have h1nb : ¬ (β₁ ≤ 1 ∧ 1 < stop) := by omega
      simp only [h1lt, h1n2, h1nb, ↓reduceIte, hw_j, hL', Nat.cast_add, Nat.cast_mul, hposPb]
      ring

/-- **Master Pure-`Nat` `SlideDualProfile` Telescoping Soundness Theorem**:
any passing `slideTeleCheckNat` proves `D * ∑_{j=1}^{s-1} w(j) * d(j) ≤ rhsUB / 2^24`! -/
theorem slideTeleCheckNat_sound {s β₁ slackNat : Nat} {d : Nat → ℝ}
    (hprof : SlideDualProfile s β₁ slackNat d)
    (D : Nat) (w : WeightSpec) (t0 vP0 vPb : Nat) (mD : List (Nat × Nat)) (rhsUB : Nat)
    (hchk : slideTeleCheckNat s β₁ slackNat D w t0 vP0 vPb mD rhsUB = true) :
    (D : ℝ) * (∑ j ∈ Finset.Ico 1 s, weightValR w 1 j * d j) ≤ (rhsUB : ℝ) / 16777216 := by
  unfold slideTeleCheckNat at hchk
  have hcond : (Nat.ble 2 β₁ && Nat.ble β₁ 96 && Nat.blt β₁ s && Nat.ble s (2 * β₁) && isValidSlideD s mD) = true := by
    by_contra h
    have hf : (Nat.ble 2 β₁ && Nat.ble β₁ 96 && Nat.blt β₁ s && Nat.ble s (2 * β₁) && isValidSlideD s mD) = false := by
      cases h' : (Nat.ble 2 β₁ && Nat.ble β₁ 96 && Nat.blt β₁ s && Nat.ble s (2 * β₁) && isValidSlideD s mD)
      · rfl
      · exact absurd h' h
    rw [hf] at hchk; simp at hchk
  rw [hcond] at hchk; simp only [↓reduceIte] at hchk
  simp only [Bool.and_eq_true] at hcond
  have hvalid : isValidSlideD s mD = true := hcond.2
  have ⟨hsort2, hbound_mD⟩ := isValidSlideD_spec hvalid
  rw [ble_ite_eq_min'] at hchk
  cases hloop : slideTeleLoop s β₁ (min (2 * β₁ - 1) s) (min (2 * β₁ - 1) s - (β₁ - 1)) D vP0 vPb
      (s - 1) 1 w t0 (sumLeftD β₁ mD) (sumRightD β₁ s mD) 0 mD with
  | none => rw [hloop] at hchk; simp at hchk
  | some sumOut =>
    rw [hloop] at hchk
    have hble_rhs : sumOut * 5051776 + vP0 * β₁ * (lnGbCENat96 β₁ + slackNat) +
        vPb * (min (2 * β₁ - 1) s - (β₁ - 1)) * (lnGbCENat96 (min (2 * β₁ - 1) s - (β₁ - 1)) + slackNat) +
        rhsDualSlide β₁ slackNat mD ≤ rhsUB := Nat.le_of_ble_eq_true hchk
    have hwinL0 : sumLeftD β₁ mD = ∑ i ∈ Finset.Icc (max 2 1) β₁, lookupNat i mD := by
      simpa using sumLeftD_eq mD 2 hsort2
    have hwinR0 : sumRightD β₁ s mD = ∑ i ∈ Finset.Ico (max 1 (β₁ + 1)) s, lookupNat i mD := by
      have h := sumRightD_eq (β₁ := β₁) (s := s) mD 2 hsort2
      have hm1 : max 2 (β₁ + 1) = β₁ + 1 := by have := hprof.hβ; omega
      have hm2 : max 1 (β₁ + 1) = β₁ + 1 := by have := hprof.hβ; omega
      rw [hm1] at h; rw [hm2]; exact h
    have ⟨htele, _⟩ := slideTeleLoop_sound hprof.hβ hprof.hs_lo hprof.hs_hi hprof.hlll hprof.htrim
      (s - 1) 1 w t0 (sumLeftD β₁ mD) (sumRightD β₁ s mD) 0 mD sumOut
      le_rfl (by have := hprof.hs_lo; omega) (by simpa using hsort2) (fun _ _ => rfl) hwinL0 hwinR0 hloop
    simp only [Nat.sub_zero, hprof.hd0, mul_zero, zero_add] at htele
    let stop := min (2 * β₁ - 1) s
    let Lb := stop - (β₁ - 1)
    have hbkz_eq :
        (∑ r ∈ Finset.Ico 1 s,
          ((if r = β₁ - 1 then ((Lb - 1 : Nat) : ℝ) * (vPb : ℝ) else 0) +
           (if r < β₁ then ((∑ i ∈ Finset.Icc (max 2 (r + 1)) β₁, lookupNat i mD : Nat) : ℝ)
             else ((∑ i ∈ Finset.Ico (r + 1) s, lookupNat i mD : Nat) : ℝ)) -
           (if r < β₁ then (vP0 : ℝ) else 0) -
           (if β₁ ≤ r ∧ r < stop then (vPb : ℝ) else 0) -
           (if 2 ≤ r then (if r ≤ β₁ then ((r - 1 : Nat) : ℝ) else ((r - β₁ : Nat) : ℝ)) * (lookupNat r mD : ℝ) else 0)) * d r) =
        (vP0 : ℝ) * (-(∑ j ∈ Finset.Ico 1 β₁, d j)) +
        (vPb : ℝ) * (((Lb - 1 : Nat) : ℝ) * d (β₁ - 1) - ∑ j ∈ Finset.Ico β₁ stop, d j) +
        ∑ i ∈ Finset.Ico 2 s,
          (lookupNat i mD : ℝ) *
            ((∑ j ∈ Finset.Ico (if i ≤ β₁ then 1 else β₁) i, d j) -
              ((i + 1 - (if i ≤ β₁ then 1 else β₁) - 1 : Nat) : ℝ) * d i) := by
      have h1 : ∑ r ∈ Finset.Ico 1 s, (if r = β₁ - 1 then ((Lb - 1 : Nat) : ℝ) * (vPb : ℝ) else 0) * d r =
          (vPb : ℝ) * (((Lb - 1 : Nat) : ℝ) * d (β₁ - 1)) := by
        rw [Finset.sum_eq_single (β₁ - 1)]
        · simp; ring
        · intro r _ hr; simp [hr]
        · intro h; exfalso; apply h; simp only [Finset.mem_Ico]; have := hprof.hβ; have := hprof.hs_lo; omega
      have h2 : ∑ r ∈ Finset.Ico 1 s, (if r < β₁ then (vP0 : ℝ) else 0) * d r =
          (vP0 : ℝ) * ∑ j ∈ Finset.Ico 1 β₁, d j := by
        rw [Finset.mul_sum]
        have hsub : Finset.Ico 1 β₁ ⊆ Finset.Ico 1 s := by
          intro x hx; simp only [Finset.mem_Ico] at hx ⊢; have := hprof.hs_lo; omega
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun r hr => by rw [ite_eq_left (Finset.mem_Ico.mp hr).2]
        · intro r hr hnot; simp only [Finset.mem_Ico] at hr hnot
          rw [ite_eq_right (by omega), zero_mul]
      have h3 : ∑ r ∈ Finset.Ico 1 s, (if β₁ ≤ r ∧ r < stop then (vPb : ℝ) else 0) * d r =
          (vPb : ℝ) * ∑ j ∈ Finset.Ico β₁ stop, d j := by
        rw [Finset.mul_sum]
        have hsub : Finset.Ico β₁ stop ⊆ Finset.Ico 1 s := by
          intro x hx; simp only [Finset.mem_Ico] at hx ⊢; dsimp only [stop] at hx; have := hprof.hβ; omega
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun r hr => by rw [ite_eq_left (Finset.mem_Ico.mp hr)]
        · intro r _ hr; simp only [Finset.mem_Ico] at hr; rw [ite_eq_right hr, zero_mul]
      have h4 : ∑ r ∈ Finset.Ico 1 s,
          (if 2 ≤ r then (if r ≤ β₁ then ((r - 1 : Nat) : ℝ) else ((r - β₁ : Nat) : ℝ)) * (lookupNat r mD : ℝ) else 0) * d r =
          ∑ i ∈ Finset.Ico 2 s, (lookupNat i mD : ℝ) * (((i + 1 - (if i ≤ β₁ then 1 else β₁) - 1 : Nat) : ℝ) * d i) := by
        have hsub : Finset.Ico 2 s ⊆ Finset.Ico 1 s := by
          intro x hx; simp only [Finset.mem_Ico] at hx ⊢; omega
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
          rw [ite_eq_left hi2]
          by_cases hib : i ≤ β₁
          · rw [ite_eq_left hib, ite_eq_left hib, show i + 1 - 1 - 1 = i - 1 by omega]; ring
          · rw [ite_eq_right hib, ite_eq_right hib, show i + 1 - β₁ - 1 = i - β₁ by omega]; ring
        · intro r hr hnot; simp only [Finset.mem_Ico] at hr hnot
          rw [ite_eq_right (by omega), zero_mul]
      have h5 : ∑ r ∈ Finset.Ico 1 s,
          (if r < β₁ then ((∑ i ∈ Finset.Icc (max 2 (r + 1)) β₁, lookupNat i mD : Nat) : ℝ)
            else ((∑ i ∈ Finset.Ico (r + 1) s, lookupNat i mD : Nat) : ℝ)) * d r =
          ∑ i ∈ Finset.Ico 2 s, (lookupNat i mD : ℝ) * (∑ j ∈ Finset.Ico (if i ≤ β₁ then 1 else β₁) i, d j) := by
        have hlhs :
            ∑ r ∈ Finset.Ico 1 s,
              (if r < β₁ then ((∑ i ∈ Finset.Icc (max 2 (r + 1)) β₁, lookupNat i mD : Nat) : ℝ)
                else ((∑ i ∈ Finset.Ico (r + 1) s, lookupNat i mD : Nat) : ℝ)) * d r =
            ∑ r ∈ Finset.Ico 1 s, ∑ i ∈ Finset.Ico 2 s,
              if (if i ≤ β₁ then 1 else β₁) ≤ r ∧ r < i then (lookupNat i mD : ℝ) * d r else 0 := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have ⟨hr1, hrs⟩ := Finset.mem_Ico.mp hr
          by_cases hrb : r < β₁
          · rw [ite_eq_left hrb, Nat.cast_sum, Finset.sum_mul]
            have hsub : Finset.Icc (max 2 (r + 1)) β₁ ⊆ Finset.Ico 2 s := by
              intro i hi; simp only [Finset.mem_Icc] at hi; simp only [Finset.mem_Ico]; have := hprof.hs_lo; omega
            rw [← Finset.sum_subset hsub]
            · refine Finset.sum_congr rfl fun i hi => ?_
              have ⟨h1', h2'⟩ := Finset.mem_Icc.mp hi
              rw [ite_eq_left ⟨by rw [ite_eq_left h2']; exact hr1, by omega⟩]
            · intro i hi hnot; simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_Icc] at hnot
              rw [ite_eq_right]
              intro ⟨hl, hu⟩
              by_cases hib : i ≤ β₁
              · omega
              · rw [ite_eq_right hib] at hl; omega
          · rw [ite_eq_right hrb, Nat.cast_sum, Finset.sum_mul]
            have hsub : Finset.Ico (r + 1) s ⊆ Finset.Ico 2 s := by
              intro i hi; simp only [Finset.mem_Ico] at hi ⊢; have := hprof.hβ; omega
            rw [← Finset.sum_subset hsub]
            · refine Finset.sum_congr rfl fun i hi => ?_
              have ⟨h1', _⟩ := Finset.mem_Ico.mp hi
              have hnotb : ¬ i ≤ β₁ := by omega
              rw [ite_eq_left ⟨by rw [ite_eq_right hnotb]; omega, by omega⟩]
            · intro i hi hnot; simp only [Finset.mem_Ico] at hi hnot
              rw [ite_eq_right]
              intro ⟨_, hu⟩; omega
        rw [hlhs, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi => ?_
        have ⟨hi2, his⟩ := Finset.mem_Ico.mp hi
        rw [Finset.mul_sum]
        have hsub : Finset.Ico (if i ≤ β₁ then 1 else β₁) i ⊆ Finset.Ico 1 s := by
          intro r hr; simp only [Finset.mem_Ico] at hr ⊢
          have := hprof.hβ; split_ifs at hr <;> omega
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun r hr => by rw [ite_eq_left (Finset.mem_Ico.mp hr)]
        · intro r _ hr; simp only [Finset.mem_Ico] at hr; rw [ite_eq_right hr]
      have hlin :
          (∑ r ∈ Finset.Ico 1 s,
            ((if r = β₁ - 1 then ((Lb - 1 : Nat) : ℝ) * (vPb : ℝ) else 0) +
             (if r < β₁ then ((∑ i ∈ Finset.Icc (max 2 (r + 1)) β₁, lookupNat i mD : Nat) : ℝ)
               else ((∑ i ∈ Finset.Ico (r + 1) s, lookupNat i mD : Nat) : ℝ)) -
             (if r < β₁ then (vP0 : ℝ) else 0) -
             (if β₁ ≤ r ∧ r < stop then (vPb : ℝ) else 0) -
             (if 2 ≤ r then (if r ≤ β₁ then ((r - 1 : Nat) : ℝ) else ((r - β₁ : Nat) : ℝ)) * (lookupNat r mD : ℝ) else 0)) * d r) =
          (∑ r ∈ Finset.Ico 1 s, (if r = β₁ - 1 then ((Lb - 1 : Nat) : ℝ) * (vPb : ℝ) else 0) * d r) +
          (∑ r ∈ Finset.Ico 1 s,
            (if r < β₁ then ((∑ i ∈ Finset.Icc (max 2 (r + 1)) β₁, lookupNat i mD : Nat) : ℝ)
              else ((∑ i ∈ Finset.Ico (r + 1) s, lookupNat i mD : Nat) : ℝ)) * d r) -
          (∑ r ∈ Finset.Ico 1 s, (if r < β₁ then (vP0 : ℝ) else 0) * d r) -
          (∑ r ∈ Finset.Ico 1 s, (if β₁ ≤ r ∧ r < stop then (vPb : ℝ) else 0) * d r) -
          (∑ r ∈ Finset.Ico 1 s,
            (if 2 ≤ r then (if r ≤ β₁ then ((r - 1 : Nat) : ℝ) else ((r - β₁ : Nat) : ℝ)) * (lookupNat r mD : ℝ) else 0) * d r) := by
        simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hlin, h1, h2, h3, h4, h5]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      ring
    have hP0_bound : (vP0 : ℝ) * (-(∑ j ∈ Finset.Ico 1 β₁, d j)) ≤
        ((vP0 * β₁ * (lnGbCENat96 β₁ + slackNat) : Nat) : ℝ) / 16777216 := by
      have h1 := mul_le_mul_of_nonneg_left hprof.hp0 (Nat.cast_nonneg vP0)
      push_cast at h1 ⊢; linarith [show (vP0 : ℝ) * (((β₁ : ℝ) * ((lnGbCENat96 β₁ : ℝ) + (slackNat : ℝ))) / 16777216) =
        ((vP0 : ℝ) * (β₁ : ℝ) * ((lnGbCENat96 β₁ : ℝ) + (slackNat : ℝ))) / 16777216 by ring]
    have hPb_bound : (vPb : ℝ) * (((Lb - 1 : Nat) : ℝ) * d (β₁ - 1) - ∑ j ∈ Finset.Ico β₁ stop, d j) ≤
        ((vPb * Lb * (lnGbCENat96 Lb + slackNat) : Nat) : ℝ) / 16777216 := by
      have h1 := mul_le_mul_of_nonneg_left hprof.hpb (Nat.cast_nonneg vPb)
      push_cast at h1 ⊢; linarith [show (vPb : ℝ) * (((Lb : ℝ) * ((lnGbCENat96 Lb : ℝ) + (slackNat : ℝ))) / 16777216) =
        ((vPb : ℝ) * (Lb : ℝ) * ((lnGbCENat96 Lb : ℝ) + (slackNat : ℝ))) / 16777216 by ring]
    have hD_bound :
        (∑ i ∈ Finset.Ico 2 s,
          (lookupNat i mD : ℝ) *
            ((∑ j ∈ Finset.Ico (if i ≤ β₁ then 1 else β₁) i, d j) -
              ((i + 1 - (if i ≤ β₁ then 1 else β₁) - 1 : Nat) : ℝ) * d i)) ≤
        ((rhsDualSlide β₁ slackNat mD : Nat) : ℝ) / 16777216 := by
      rw [rhsDualSlide_eq (s := s) mD 2 hsort2 hbound_mD, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun i hi => ?_
      have ⟨hi2, his⟩ := Finset.mem_Ico.mp hi
      have hd_i := hprof.hdual i hi2 his
      have h1 := mul_le_mul_of_nonneg_left hd_i (Nat.cast_nonneg (lookupNat i mD))
      have hL_eq : (i + 1 - (if i ≤ β₁ then 1 else β₁)) = (if i ≤ β₁ then i else i + 1 - β₁) := by
        split_ifs <;> omega
      rw [hL_eq] at h1 ⊢
      push_cast at h1 ⊢
      linarith [show (lookupNat i mD : ℝ) *
          ((((if i ≤ β₁ then i else i + 1 - β₁) : Nat) : ℝ) *
            ((lnGbCENat96 (if i ≤ β₁ then i else i + 1 - β₁) : ℝ) + (slackNat : ℝ)) / 16777216) =
        ((lookupNat i mD : ℝ) * (((if i ≤ β₁ then i else i + 1 - β₁) : Nat) : ℝ) *
          ((lnGbCENat96 (if i ≤ β₁ then i else i + 1 - β₁) : ℝ) + (slackNat : ℝ))) / 16777216 by ring]
    have hsplit_tele :
        (D : ℝ) * (∑ j ∈ Finset.Ico 1 s, weightValR w 1 j * d j) =
        (∑ r ∈ Finset.Ico 1 s, ((D : ℝ) * weightValR w 1 r -
          ((if r = β₁ - 1 then ((Lb - 1 : Nat) : ℝ) * (vPb : ℝ) else 0) +
           (if r < β₁ then ((∑ i ∈ Finset.Icc (max 2 (r + 1)) β₁, lookupNat i mD : Nat) : ℝ)
             else ((∑ i ∈ Finset.Ico (r + 1) s, lookupNat i mD : Nat) : ℝ)) -
           (if r < β₁ then (vP0 : ℝ) else 0) -
           (if β₁ ≤ r ∧ r < stop then (vPb : ℝ) else 0) -
           (if 2 ≤ r then (if r ≤ β₁ then ((r - 1 : Nat) : ℝ) else ((r - β₁ : Nat) : ℝ)) * (lookupNat r mD : ℝ) else 0))) * d r) +
        (∑ r ∈ Finset.Ico 1 s,
          ((if r = β₁ - 1 then ((Lb - 1 : Nat) : ℝ) * (vPb : ℝ) else 0) +
           (if r < β₁ then ((∑ i ∈ Finset.Icc (max 2 (r + 1)) β₁, lookupNat i mD : Nat) : ℝ)
             else ((∑ i ∈ Finset.Ico (r + 1) s, lookupNat i mD : Nat) : ℝ)) -
           (if r < β₁ then (vP0 : ℝ) else 0) -
           (if β₁ ≤ r ∧ r < stop then (vPb : ℝ) else 0) -
           (if 2 ≤ r then (if r ≤ β₁ then ((r - 1 : Nat) : ℝ) else ((r - β₁ : Nat) : ℝ)) * (lookupNat r mD : ℝ) else 0)) * d r) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hble_R :
        ((sumOut : ℝ) * 5051776 +
          ((vP0 * β₁ * (lnGbCENat96 β₁ + slackNat) : Nat) : ℝ) +
          ((vPb * Lb * (lnGbCENat96 Lb + slackNat) : Nat) : ℝ) +
          ((rhsDualSlide β₁ slackNat mD : Nat) : ℝ)) ≤ (rhsUB : ℝ) := by
      have h : ((sumOut * 5051776 + vP0 * β₁ * (lnGbCENat96 β₁ + slackNat) +
          vPb * Lb * (lnGbCENat96 Lb + slackNat) + rhsDualSlide β₁ slackNat mD : Nat) : ℝ) ≤ (rhsUB : ℝ) := by
        exact_mod_cast hble_rhs
      push_cast at h ⊢; linarith
    rw [hsplit_tele, hbkz_eq]
    linarith

/-! ### Complete Pure-`Nat` `SlideDualCert` Verifier & `ChernoffProfile` Builder -/

structure SlideCoordCert where
  alphaNum : Nat
  betaNum : Nat
  loNeg : Nat
  hiPos : Nat
  loT0 : Nat
  loP0 : Nat
  loPb : Nat
  loD : List (Nat × Nat)
  hiT0 : Nat
  hiP0 : Nat
  hiPb : Nat
  hiD : List (Nat × Nat)

structure SlideDualCert where
  s : Nat
  β₁ : Nat
  slackNat : Nat
  c : Nat
  lnCDivPiLo : Nat
  lnCDivPiHi : Nat
  sAlpha : Nat
  dBox : Nat
  dMain : Nat
  xNum24 : Nat
  nodeUB : Nat
  mainT0 : Nat
  mainP0 : Nat
  mainPb : Nat
  mainD : List (Nat × Nat)
  coords : List SlideCoordCert

def slideAlphaList : List SlideCoordCert → List Nat
  | [] => []
  | cc :: rest => cc.alphaNum :: slideAlphaList rest

def slideSumAlphas : List SlideCoordCert → Nat
  | [] => 0
  | cc :: rest => cc.alphaNum + slideSumAlphas rest

def slideSumBetas : List SlideCoordCert → Nat
  | [] => 0
  | cc :: rest => cc.betaNum + slideSumBetas rest

def checkSlideCoordAt (cert : SlideDualCert) (j : Nat) (cc : SlideCoordCert) : Bool :=
  Nat.ble cc.alphaNum cert.sAlpha &&
  slideTeleCheckNat cert.s cert.β₁ cert.slackNat cert.dBox (.unitNeg j) cc.loT0 cc.loP0 cc.loPb cc.loD (cc.loNeg * cert.dBox) &&
  slideTeleCheckNat cert.s cert.β₁ cert.slackNat cert.dBox (.unitPos j) cc.hiT0 cc.hiP0 cc.hiPb cc.hiD (cc.hiPos * cert.dBox) &&
  Nat.ble (cc.alphaNum * (cert.lnCDivPiHi + cc.hiPos)) cc.betaNum &&
  (if Nat.blt cert.lnCDivPiLo cc.loNeg then
      Nat.ble ((cert.sAlpha - cc.alphaNum) * (cc.loNeg - cert.lnCDivPiLo)) cc.betaNum
   else true)

def checkSlideCoordsList (cert : SlideDualCert) : Nat → List SlideCoordCert → Bool
  | _, [] => true
  | j, cc :: rest => checkSlideCoordAt cert j cc && checkSlideCoordsList cert (j + 1) rest

def checkSlideDualCert (cert : SlideDualCert) : Bool :=
  let sumA := slideSumAlphas cert.coords
  let sumB := slideSumBetas cert.coords
  let denom := 2 * cert.sAlpha * cert.dMain
  let lhsBase := cert.c * (denom * 16777216) + (cert.s - 1) * 1391864 * denom + cert.dMain * sumB
  let rhsBase := cert.xNum24 * denom + cert.dMain * sumA * cert.lnCDivPiLo
  Nat.blt 0 cert.dBox &&
  Nat.blt 0 cert.dMain &&
  Nat.blt 0 cert.sAlpha &&
  Nat.beq cert.coords.length (cert.s - 1) &&
  lnCDivPiCheck cert.c cert.lnCDivPiLo cert.lnCDivPiHi &&
  checkSlideCoordsList cert 1 cert.coords &&
  Nat.ble lhsBase rhsBase &&
  slideTeleCheckNat cert.s cert.β₁ cert.slackNat cert.dMain (.negList (slideAlphaList cert.coords))
    cert.mainT0 cert.mainP0 cert.mainPb cert.mainD (rhsBase - lhsBase) &&
  expMulCheckNat (cert.s * (cert.s + 1)) cert.xNum24 16777216 (2 * cert.nodeUB) 1

private lemma checkSlideCoordsList_getElem {cert : SlideDualCert} :
    ∀ (j0 : Nat) (l : List SlideCoordCert),
      checkSlideCoordsList cert j0 l = true →
      ∀ (k : Nat) (hk : k < l.length), checkSlideCoordAt cert (j0 + k) l[k] = true
  | _, [], _, _, hk => by simp at hk
  | j0, cc :: rest, h, 0, _ => by
      unfold checkSlideCoordsList at h; simp only [Bool.and_eq_true] at h
      simpa using h.1
  | j0, _ :: rest, h, k + 1, hk => by
      unfold checkSlideCoordsList at h; simp only [Bool.and_eq_true] at h
      have ih := checkSlideCoordsList_getElem (j0 + 1) rest h.2 k (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

private lemma slideAlphaList_getD :
    ∀ (l : List SlideCoordCert) (k : Nat),
      (slideAlphaList l).getD k 0 = (l[k]?.map (fun cc => cc.alphaNum)).getD 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, k + 1 => slideAlphaList_getD rest k

private lemma slideSumAlphas_eq :
    ∀ (l : List SlideCoordCert),
      (slideSumAlphas l : ℝ) = ∑ k ∈ Finset.range l.length, ((l[k]?.map (fun cc => cc.alphaNum)).getD 0 : ℝ)
  | [] => by simp [slideSumAlphas]
  | cc :: rest => by
      simp only [slideSumAlphas, List.length_cons, Finset.sum_range_succ', List.getElem?_cons_zero,
        Option.map_some, Option.getD_some, List.getElem?_cons_succ, Nat.cast_add]
      rw [slideSumAlphas_eq rest]; ring

private lemma slideSumBetas_eq :
    ∀ (l : List SlideCoordCert),
      (slideSumBetas l : ℝ) = ∑ k ∈ Finset.range l.length, ((l[k]?.map (fun cc => cc.betaNum)).getD 0 : ℝ)
  | [] => by simp [slideSumBetas]
  | cc :: rest => by
      simp only [slideSumBetas, List.length_cons, Finset.sum_range_succ', List.getElem?_cons_zero,
        Option.map_some, Option.getD_some, List.getElem?_cons_succ, Nat.cast_add]
      rw [slideSumBetas_eq rest]; ring

private lemma sum_Ico_eq_range_shift' (n : Nat) (f : Nat → ℝ) :
    ∑ j ∈ Finset.Ico 1 (n + 1), f j = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), Finset.sum_range_succ, ih]

private lemma prod_le_prod_nn' {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hga := hle a (Finset.mem_insert_self a s)
    have hps_nn := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hps_le := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hle i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hps_le hps_nn (hfa.trans hga)

/-- **Master `SlideDual` Chernoff Certificate Builder**:
any `checkSlideDualCert cert = true` certifies `ChernoffProfile cert.s gsRatio` with `nodeUB := cert.nodeUB`! -/
noncomputable def mkSlideDualChernoffProfile (cert : SlideDualCert)
    (hchk : checkSlideDualCert cert = true)
    {gsRatio : Nat → ℝ} (hpos : ∀ j < cert.s, 0 < gsRatio j)
    (hprof : SlideDualProfile cert.s cert.β₁ cert.slackNat (fun j => Real.log (gsRatio j))) :
    ChernoffProfile cert.s gsRatio where
  c := (cert.c : ℝ)
  hc_pos := by
    unfold checkSlideDualCert at hchk
    simp only [Bool.and_eq_true] at hchk
    have hln := lnCDivPiCheck_sound hchk.1.1.1.1.2
    exact_mod_cast (by omega : 0 < cert.c)
  fZ := fun u => if u < cert.s then theta3 ((cert.c : ℝ) * gsRatio u) else 1
  fP := fun u => if u < cert.s then (theta3 ((cert.c : ℝ) * gsRatio u) - 1) / 2 else 0
  hfZ_nn := fun u => by
    split_ifs with hu
    · have hc_pos : (0 : ℝ) < (cert.c : ℝ) := by
        unfold checkSlideDualCert at hchk; simp only [Bool.and_eq_true] at hchk
        have hln := lnCDivPiCheck_sound hchk.1.1.1.1.2
        exact_mod_cast (by omega : 0 < cert.c)
      exact (theta3_pos (mul_pos hc_pos (hpos u hu))).le
    · norm_num
  hfP_nn := fun u => by
    split_ifs with hu
    · have hc_pos : (0 : ℝ) < (cert.c : ℝ) := by
        unfold checkSlideDualCert at hchk; simp only [Bool.and_eq_true] at hchk
        have hln := lnCDivPiCheck_sound hchk.1.1.1.1.2
        exact_mod_cast (by omega : 0 < cert.c)
      have hge := theta3_ge_one (mul_pos hc_pos (hpos u hu)); linarith
    · norm_num
  hfZ := fun u hu => by simp [hu]
  hfP := fun u hu => by simp [hu]
  nodeUB := cert.nodeUB
  hnodeUB := by
    unfold checkSlideDualCert at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hdBox_b, hdMain_b⟩, hsAlpha_b⟩, hlen_b⟩, hln_b⟩, hcoords_b⟩, hbase_b⟩, hmain_b⟩, hexp_b⟩
    have hdBox : 0 < cert.dBox := Nat.le_of_ble_eq_true hdBox_b
    have hdMain : 0 < cert.dMain := Nat.le_of_ble_eq_true hdMain_b
    have hsAlpha : 0 < cert.sAlpha := Nat.le_of_ble_eq_true hsAlpha_b
    have hlen : cert.coords.length = cert.s - 1 := Nat.eq_of_beq_eq_true hlen_b
    have hln := lnCDivPiCheck_sound hln_b
    have hbase_le :
        cert.c * (2 * cert.sAlpha * cert.dMain * 16777216) +
          (cert.s - 1) * 1391864 * (2 * cert.sAlpha * cert.dMain) +
          cert.dMain * slideSumBetas cert.coords ≤
        cert.xNum24 * (2 * cert.sAlpha * cert.dMain) +
          cert.dMain * slideSumAlphas cert.coords * cert.lnCDivPiLo := Nat.le_of_ble_eq_true hbase_b
    have hexp := (expMulCheckNat_sound hexp_b).2.2
    have hc_pos : (0 : ℝ) < (cert.c : ℝ) := by exact_mod_cast (by omega : 0 < cert.c)
    set d : Nat → ℝ := fun j => Real.log (gsRatio j)
    have hs2 : 2 ≤ cert.s := by have := hprof.hβ; have := hprof.hs_lo; omega
    have hfZ_ge1 : ∀ j, (1 : ℝ) ≤ (if j < cert.s then theta3 ((cert.c : ℝ) * gsRatio j) else 1) := fun j => by
      split_ifs with hj
      · exact theta3_ge_one (mul_pos hc_pos (hpos j hj))
      · exact le_rfl
    have hfP_le : ∀ j,
        (if j < cert.s then (theta3 ((cert.c : ℝ) * gsRatio j) - 1) / 2 else 0) ≤
        (if j < cert.s then theta3 ((cert.c : ℝ) * gsRatio j) else 1) / 2 := fun j => by
      split_ifs with hj <;> linarith
    have hSR := chernoffSR_le_sq_prod _ _ hfZ_ge1 hfP_le (cert.s - 1)
    have hs_sub : cert.s - 1 + 1 = cert.s := by omega
    have hs_sub2 : cert.s - 1 + 2 = cert.s + 1 := by omega
    rw [hs_sub, hs_sub2] at hSR
    have hprod_le :
        (∏ j ∈ Finset.Ico 1 cert.s, (if j < cert.s then theta3 ((cert.c : ℝ) * gsRatio j) else 1)) ≤
          ((2173 : ℝ) / 2000) ^ (cert.s - 1) *
            Real.exp ((∑ j ∈ Finset.Ico 1 cert.s, max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j)) / 2) := by
      have hpt : ∀ j ∈ Finset.Ico 1 cert.s,
          (if j < cert.s then theta3 ((cert.c : ℝ) * gsRatio j) else 1) ≤
            ((2173 : ℝ) / 2000) * Real.exp (max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j) / 2) := by
        intro j hj
        have hjs : j < cert.s := (Finset.mem_Ico.mp hj).2
        rw [ite_eq_left hjs]
        have hgj := hpos j hjs
        have hth := theta3_le_pi_mul_exp_half_posPart (mul_pos hc_pos hgj)
        have hlog : Real.log (Real.pi / ((cert.c : ℝ) * gsRatio j)) = Real.log (Real.pi / (cert.c : ℝ)) - d j := by
          rw [show Real.pi / ((cert.c : ℝ) * gsRatio j) = (Real.pi / (cert.c : ℝ)) / gsRatio j by ring,
            Real.log_div (div_pos Real.pi_pos hc_pos).ne' hgj.ne']
        rwa [hlog] at hth
      have h1 := prod_le_prod_nn' (Finset.Ico 1 cert.s)
        (fun j _ => by linarith [hfZ_ge1 j]) hpt
      rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico, ← Real.exp_sum, ← Finset.sum_div] at h1
      exact h1
    have hdBoxR : (0 : ℝ) < (cert.dBox : ℝ) := by exact_mod_cast hdBox
    have hdMainR : (0 : ℝ) < (cert.dMain : ℝ) := by exact_mod_cast hdMain
    have hsAlphaR : (0 : ℝ) < (cert.sAlpha : ℝ) := by exact_mod_cast hsAlpha
    have hcoord_pt : ∀ j ∈ Finset.Ico 1 cert.s,
        max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j) ≤
          ((cert.coords[j - 1]?.map (fun cc => cc.betaNum)).getD 0 : ℝ) / ((cert.sAlpha : ℝ) * 16777216) -
          ((cert.coords[j - 1]?.map (fun cc => cc.alphaNum)).getD 0 : ℝ) * (cert.lnCDivPiLo : ℝ) /
            ((cert.sAlpha : ℝ) * 16777216) +
          (weightValR (.negList (slideAlphaList cert.coords)) 1 j * d j) / (cert.sAlpha : ℝ) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjs : j < cert.s := (Finset.mem_Ico.mp hj).2
      have hk_lt : j - 1 < cert.coords.length := by omega
      have hget : cert.coords[j - 1]? = some cert.coords[j - 1] := List.getElem?_eq_getElem hk_lt
      set cc := cert.coords[j - 1]
      have hcc := checkSlideCoordsList_getElem 1 cert.coords hcoords_b (j - 1) hk_lt
      rw [show 1 + (j - 1) = j by omega] at hcc
      unfold checkSlideCoordAt at hcc; simp only [Bool.and_eq_true] at hcc
      rcases hcc with ⟨⟨⟨⟨hα_b, hlo_b⟩, hhi_b⟩, hL_b⟩, hR_b⟩
      have hα_le : cc.alphaNum ≤ cert.sAlpha := Nat.le_of_ble_eq_true hα_b
      have hlo_tele := slideTeleCheckNat_sound hprof cert.dBox (.unitNeg j) cc.loT0 cc.loP0 cc.loPb cc.loD (cc.loNeg * cert.dBox) hlo_b
      have hsum_lo : ∑ i ∈ Finset.Ico 1 cert.s, weightValR (.unitNeg j) 1 i * d i = -d j := by
        rw [Finset.sum_eq_single j]
        · simp [weightValR]
        · intro i _ hij; simp [weightValR, hij]
        · intro hnot; exact absurd hj hnot
      rw [hsum_lo] at hlo_tele
      have hd_ge : -(cc.loNeg : ℝ) / 16777216 ≤ d j := by
        push_cast at hlo_tele
        nlinarith [show ((cc.loNeg : ℝ) * (cert.dBox : ℝ)) / 16777216 = (cert.dBox : ℝ) * ((cc.loNeg : ℝ) / 16777216) by ring]
      have hhi_tele := slideTeleCheckNat_sound hprof cert.dBox (.unitPos j) cc.hiT0 cc.hiP0 cc.hiPb cc.hiD (cc.hiPos * cert.dBox) hhi_b
      have hsum_hi : ∑ i ∈ Finset.Ico 1 cert.s, weightValR (.unitPos j) 1 i * d i = d j := by
        rw [Finset.sum_eq_single j]
        · simp [weightValR]
        · intro i _ hij; simp [weightValR, hij]
        · intro hnot; exact absurd hj hnot
      rw [hsum_hi] at hhi_tele
      have hd_le : d j ≤ (cc.hiPos : ℝ) / 16777216 := by
        push_cast at hhi_tele
        nlinarith [show ((cc.hiPos : ℝ) * (cert.dBox : ℝ)) / 16777216 = (cert.dBox : ℝ) * ((cc.hiPos : ℝ) / 16777216) by ring]
      set αR : ℝ := (cc.alphaNum : ℝ) / (cert.sAlpha : ℝ)
      set βR : ℝ := (cc.betaNum : ℝ) / ((cert.sAlpha : ℝ) * 16777216)
      have hα0 : 0 ≤ αR := by positivity
      have hα1 : αR ≤ 1 := (div_le_one hsAlphaR).mpr (by exact_mod_cast hα_le)
      set aR : ℝ := -((cert.lnCDivPiHi : ℝ) + (cc.hiPos : ℝ)) / 16777216
      set bR : ℝ := ((cc.loNeg : ℝ) - (cert.lnCDivPiLo : ℝ)) / 16777216
      have ha : aR ≤ Real.log (Real.pi / (cert.c : ℝ)) - d j := by dsimp only [aR]; linarith [hln.2.1]
      have hb : Real.log (Real.pi / (cert.c : ℝ)) - d j ≤ bR := by dsimp only [bR]; linarith [hln.2.2]
      have hLR : (cc.alphaNum : ℝ) * ((cert.lnCDivPiHi : ℝ) + (cc.hiPos : ℝ)) ≤ (cc.betaNum : ℝ) := by
        have := Nat.le_of_ble_eq_true hL_b; exact_mod_cast this
      have hL_real : 0 ≤ αR * aR + βR := by
        dsimp only [αR, βR, aR]
        have hden : (0 : ℝ) < (cert.sAlpha : ℝ) * 16777216 := by positivity
        rw [show (cc.alphaNum : ℝ) / (cert.sAlpha : ℝ) * (-((cert.lnCDivPiHi : ℝ) + (cc.hiPos : ℝ)) / 16777216) +
              (cc.betaNum : ℝ) / ((cert.sAlpha : ℝ) * 16777216) =
            ((cc.betaNum : ℝ) - (cc.alphaNum : ℝ) * ((cert.lnCDivPiHi : ℝ) + (cc.hiPos : ℝ))) /
              ((cert.sAlpha : ℝ) * 16777216) by ring]
        exact div_nonneg (by linarith) hden.le
      have hR_real : bR ≤ αR * bR + βR := by
        by_cases hgt : cert.lnCDivPiLo < cc.loNeg
        · rw [ite_eq_left (nat_blt_true' hgt)] at hR_b
          have hRN := Nat.le_of_ble_eq_true hR_b
          have hRR : ((cert.sAlpha : ℝ) - (cc.alphaNum : ℝ)) * ((cc.loNeg : ℝ) - (cert.lnCDivPiLo : ℝ)) ≤ (cc.betaNum : ℝ) := by
            have hc : (((cert.sAlpha - cc.alphaNum) * (cc.loNeg - cert.lnCDivPiLo) : Nat) : ℝ) ≤ (cc.betaNum : ℝ) := by exact_mod_cast hRN
            rw [Nat.cast_mul, Nat.cast_sub hα_le, Nat.cast_sub hgt.le] at hc; exact hc
          dsimp only [αR, βR, bR]
          have hden : (0 : ℝ) < (cert.sAlpha : ℝ) * 16777216 := by positivity
          rw [← sub_nonneg,
            show (cc.alphaNum : ℝ) / (cert.sAlpha : ℝ) * (((cc.loNeg : ℝ) - (cert.lnCDivPiLo : ℝ)) / 16777216) +
                  (cc.betaNum : ℝ) / ((cert.sAlpha : ℝ) * 16777216) -
                  ((cc.loNeg : ℝ) - (cert.lnCDivPiLo : ℝ)) / 16777216 =
                ((cc.betaNum : ℝ) - ((cert.sAlpha : ℝ) - (cc.alphaNum : ℝ)) * ((cc.loNeg : ℝ) - (cert.lnCDivPiLo : ℝ))) /
                  ((cert.sAlpha : ℝ) * 16777216) by field_simp [hsAlphaR.ne']; ring]
          exact div_nonneg (by linarith) hden.le
        · have hb_np : bR ≤ 0 := by
            dsimp only [bR]
            have : (cc.loNeg : ℝ) ≤ (cert.lnCDivPiLo : ℝ) := by exact_mod_cast (show cc.loNeg ≤ cert.lnCDivPiLo by omega)
            linarith
          have hβ_nn : 0 ≤ βR := by dsimp only [βR]; positivity
          nlinarith
      have hmax := max_zero_le_linear_of_bounds ha hb hα0 hα1 hL_real hR_real
      have hlog_step := mul_le_mul_of_nonneg_left hln.2.2 hα0
      have hmw : weightValR (.negList (slideAlphaList cert.coords)) 1 j = -(cc.alphaNum : ℝ) := by
        unfold weightValR; dsimp only []; rw [slideAlphaList_getD, hget]; simp
      rw [hget, hmw]; simp only [Option.map_some, Option.getD_some]
      dsimp only [αR, βR] at hmax hlog_step
      linarith [show (cc.betaNum : ℝ) / ((cert.sAlpha : ℝ) * 16777216) -
          (cc.alphaNum : ℝ) * (cert.lnCDivPiLo : ℝ) / ((cert.sAlpha : ℝ) * 16777216) +
          (-(cc.alphaNum : ℝ) * d j) / (cert.sAlpha : ℝ) =
        (cc.alphaNum : ℝ) / (cert.sAlpha : ℝ) * (-(cert.lnCDivPiLo : ℝ) / 16777216) -
          (cc.alphaNum : ℝ) / (cert.sAlpha : ℝ) * d j +
          (cc.betaNum : ℝ) / ((cert.sAlpha : ℝ) * 16777216) by ring]
    have hsum_max :
        ∑ j ∈ Finset.Ico 1 cert.s, max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j) ≤
          ((slideSumBetas cert.coords : ℝ) - (slideSumAlphas cert.coords : ℝ) * (cert.lnCDivPiLo : ℝ)) /
            ((cert.sAlpha : ℝ) * 16777216) +
          (((cert.xNum24 * (2 * cert.sAlpha * cert.dMain) + cert.dMain * slideSumAlphas cert.coords * cert.lnCDivPiLo) -
              (cert.c * (2 * cert.sAlpha * cert.dMain * 16777216) +
                (cert.s - 1) * 1391864 * (2 * cert.sAlpha * cert.dMain) +
                cert.dMain * slideSumBetas cert.coords) : Nat) : ℝ) /
            ((cert.sAlpha : ℝ) * (cert.dMain : ℝ) * 16777216) := by
      have h1 := Finset.sum_le_sum hcoord_pt
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
        ← Finset.sum_div, ← Finset.sum_mul] at h1
      have hbeta_eq : ∑ j ∈ Finset.Ico 1 cert.s, ((cert.coords[j - 1]?.map (fun cc => cc.betaNum)).getD 0 : ℝ) =
          (slideSumBetas cert.coords : ℝ) := by
        rw [show cert.s = (cert.s - 1) + 1 by omega, sum_Ico_eq_range_shift', ← hlen, slideSumBetas_eq]
        refine Finset.sum_congr rfl fun k _ => by simp
      have halpha_eq : ∑ j ∈ Finset.Ico 1 cert.s, ((cert.coords[j - 1]?.map (fun cc => cc.alphaNum)).getD 0 : ℝ) =
          (slideSumAlphas cert.coords : ℝ) := by
        rw [show cert.s = (cert.s - 1) + 1 by omega, sum_Ico_eq_range_shift', ← hlen, slideSumAlphas_eq]
        refine Finset.sum_congr rfl fun k _ => by simp
      have hmain_tele := slideTeleCheckNat_sound hprof cert.dMain (.negList (slideAlphaList cert.coords))
        cert.mainT0 cert.mainP0 cert.mainPb cert.mainD _ hmain_b
      have hmain_div :
          (∑ j ∈ Finset.Ico 1 cert.s, weightValR (.negList (slideAlphaList cert.coords)) 1 j * d j) / (cert.sAlpha : ℝ) ≤
            (((cert.xNum24 * (2 * cert.sAlpha * cert.dMain) + cert.dMain * slideSumAlphas cert.coords * cert.lnCDivPiLo) -
                (cert.c * (2 * cert.sAlpha * cert.dMain * 16777216) +
                  (cert.s - 1) * 1391864 * (2 * cert.sAlpha * cert.dMain) +
                  cert.dMain * slideSumBetas cert.coords) : Nat) : ℝ) /
              ((cert.sAlpha : ℝ) * (cert.dMain : ℝ) * 16777216) := by
        have hdiv1 := div_le_div_of_nonneg_right hmain_tele (by positivity : (0 : ℝ) ≤ (cert.sAlpha : ℝ) * (cert.dMain : ℝ))
        have hlhs_eq : ((cert.dMain : ℝ) * ∑ j ∈ Finset.Ico 1 cert.s, weightValR (.negList (slideAlphaList cert.coords)) 1 j * d j) /
            ((cert.sAlpha : ℝ) * (cert.dMain : ℝ)) =
          (∑ j ∈ Finset.Ico 1 cert.s, weightValR (.negList (slideAlphaList cert.coords)) 1 j * d j) / (cert.sAlpha : ℝ) := by
          field_simp [hdMainR.ne', hsAlphaR.ne']
        rw [hlhs_eq] at hdiv1; convert hdiv1 using 1; ring
      rw [hbeta_eq, halpha_eq] at h1
      linarith [show ((slideSumBetas cert.coords : ℝ) - (slideSumAlphas cert.coords : ℝ) * (cert.lnCDivPiLo : ℝ)) /
          ((cert.sAlpha : ℝ) * 16777216) =
        (slideSumBetas cert.coords : ℝ) / ((cert.sAlpha : ℝ) * 16777216) -
          (slideSumAlphas cert.coords : ℝ) * (cert.lnCDivPiLo : ℝ) / ((cert.sAlpha : ℝ) * 16777216) by ring]
    have h2173_pow : ((2173 : ℝ) / 2000) ^ (cert.s - 1) ≤ Real.exp (((cert.s - 1 : Nat) : ℝ) * (1391864 / 16777216)) := by
      have h1 : ((2173 : ℝ) / 2000) ≤ Real.exp ((1391864 : ℝ) / 16777216) :=
        (Real.log_le_iff_le_exp (by norm_num)).mp log_2173_div_2000_le
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) h1 (cert.s - 1)
    have htot_real :
        (cert.c : ℝ) + ((cert.s - 1 : Nat) : ℝ) * (1391864 / 16777216) +
          (∑ j ∈ Finset.Ico 1 cert.s, max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j)) / 2 ≤
        (cert.xNum24 : ℝ) / 16777216 := by
      have hsub_cast :
          (((cert.xNum24 * (2 * cert.sAlpha * cert.dMain) + cert.dMain * slideSumAlphas cert.coords * cert.lnCDivPiLo) -
              (cert.c * (2 * cert.sAlpha * cert.dMain * 16777216) +
                (cert.s - 1) * 1391864 * (2 * cert.sAlpha * cert.dMain) +
                cert.dMain * slideSumBetas cert.coords) : Nat) : ℝ) =
          ((cert.xNum24 : ℝ) * (2 * (cert.sAlpha : ℝ) * (cert.dMain : ℝ)) +
            (cert.dMain : ℝ) * (slideSumAlphas cert.coords : ℝ) * (cert.lnCDivPiLo : ℝ)) -
          ((cert.c : ℝ) * (2 * (cert.sAlpha : ℝ) * (cert.dMain : ℝ) * 16777216) +
            ((cert.s - 1 : Nat) : ℝ) * 1391864 * (2 * (cert.sAlpha : ℝ) * (cert.dMain : ℝ)) +
            (cert.dMain : ℝ) * (slideSumBetas cert.coords : ℝ)) := by
        rw [Nat.cast_sub hbase_le]; push_cast; ring
      rw [hsub_cast] at hsum_max
      have halg :
          (cert.c : ℝ) + ((cert.s - 1 : Nat) : ℝ) * (1391864 / 16777216) +
            (((slideSumBetas cert.coords : ℝ) - (slideSumAlphas cert.coords : ℝ) * (cert.lnCDivPiLo : ℝ)) /
                ((cert.sAlpha : ℝ) * 16777216) +
              (((cert.xNum24 : ℝ) * (2 * (cert.sAlpha : ℝ) * (cert.dMain : ℝ)) +
                  (cert.dMain : ℝ) * (slideSumAlphas cert.coords : ℝ) * (cert.lnCDivPiLo : ℝ)) -
                ((cert.c : ℝ) * (2 * (cert.sAlpha : ℝ) * (cert.dMain : ℝ) * 16777216) +
                  ((cert.s - 1 : Nat) : ℝ) * 1391864 * (2 * (cert.sAlpha : ℝ) * (cert.dMain : ℝ)) +
                  (cert.dMain : ℝ) * (slideSumBetas cert.coords : ℝ))) /
                ((cert.sAlpha : ℝ) * (cert.dMain : ℝ) * 16777216)) / 2 =
          (cert.xNum24 : ℝ) / 16777216 := by
        field_simp [hsAlphaR.ne', hdMainR.ne']; ring
      linarith
    have hhexp : ((cert.s * (cert.s + 1) : Nat) : ℝ) / 2 * Real.exp ((cert.xNum24 : ℝ) / 16777216) ≤ (cert.nodeUB : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_one] at hexp
      push_cast at hexp ⊢; linarith
    calc
      Real.exp (cert.c : ℝ) * chernoffSR _ _ (cert.s - 1)
          ≤ Real.exp (cert.c : ℝ) * ((((cert.s * (cert.s + 1) : Nat) : ℝ) / 2) *
              ∏ j ∈ Finset.Ico 1 cert.s, (if j < cert.s then theta3 ((cert.c : ℝ) * gsRatio j) else 1)) :=
            mul_le_mul_of_nonneg_left hSR (Real.exp_pos _).le
      _ ≤ Real.exp (cert.c : ℝ) * ((((cert.s * (cert.s + 1) : Nat) : ℝ) / 2) *
            (((2173 : ℝ) / 2000) ^ (cert.s - 1) *
              Real.exp ((∑ j ∈ Finset.Ico 1 cert.s, max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j)) / 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_le (by positivity)) (Real.exp_pos _).le
      _ ≤ Real.exp (cert.c : ℝ) * ((((cert.s * (cert.s + 1) : Nat) : ℝ) / 2) *
            (Real.exp (((cert.s - 1 : Nat) : ℝ) * (1391864 / 16777216)) *
              Real.exp ((∑ j ∈ Finset.Ico 1 cert.s, max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j)) / 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2173_pow (Real.exp_pos _).le) (by positivity))
              (Real.exp_pos _).le
      _ = (((cert.s * (cert.s + 1) : Nat) : ℝ) / 2) *
            Real.exp ((cert.c : ℝ) + ((cert.s - 1 : Nat) : ℝ) * (1391864 / 16777216) +
              (∑ j ∈ Finset.Ico 1 cert.s, max 0 (Real.log (Real.pi / (cert.c : ℝ)) - d j)) / 2) := by
            rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ (((cert.s * (cert.s + 1) : Nat) : ℝ) / 2) * Real.exp ((cert.xNum24 : ℝ) / 16777216) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htot_real) (by positivity)
      _ ≤ (cert.nodeUB : ℝ) := hhexp

@[simp] theorem mkSlideDualChernoffProfile_nodeUB (cert : SlideDualCert)
    (hchk : checkSlideDualCert cert = true)
    {gsRatio : Nat → ℝ} (hpos : ∀ j < cert.s, 0 < gsRatio j)
    (hprof : SlideDualProfile cert.s cert.β₁ cert.slackNat (fun j => Real.log (gsRatio j))) :
    (mkSlideDualChernoffProfile cert hchk hpos hprof).nodeUB = cert.nodeUB := rfl

/-! ## Section 2: `(99/100)` Primal & Dual Clean Predicates, Subblock Monotonicity, & Automatic LLL -/

/-- `(99/100)`-Primal-SVP clean on block `[a, b)`: no nonzero `z` beats `(99/100) * ‖b*_a‖²`. -/
def PrimalClean99 {k : Nat} (B : Hex.Matrix Int k k) (a b : Nat) : Prop :=
  ∀ z : Fin (b - a) → Int, z ≠ 0 →
    (99 : Rat) * projectedNormSq B a b (blockUnit0 a b) ≤ 100 * projectedNormSq B a b z

/-- `(99/100)`-Dual-SVP clean on block `[a, b)`: no nonzero reversed-dual `z` beats `(99/100) / ‖b*_{b-1}‖²`. -/
def DualClean99 {k : Nat} (B : Hex.Matrix Int k k) (a b : Nat) (hb : b ≤ k) : Prop :=
  ∀ z : Fin (b - a) → Int, z ≠ 0 →
    99 * dualClearedNorm B a b hb (dualUnit0 (b - a)) ≤ 100 * dualClearedNorm B a b hb z

private theorem dualClean99_congr {k : Nat} {B : Hex.Matrix Int k k}
    {a₁ a₂ b₁ b₂ : Nat} {hb₁ : b₁ ≤ k} {hb₂ : b₂ ≤ k}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (h : DualClean99 B a₁ b₁ hb₁) :
    DualClean99 B a₂ b₂ hb₂ := by
  subst ha; subst hb; exact h

/-- Total real-valued `‖b*_j‖²` helper (`1` out of range) for clean `Finset.Ico` products. -/
noncomputable def gsoNormR {k : Nat} (B : Hex.Matrix Int k k) (j : Nat) : ℝ :=
  if hj : j < k then (((Hex.GramSchmidt.Int.basis B).row ⟨j, hj⟩).normSq : ℝ) else 1

private theorem gsoNormR_eq {k : Nat} (B : Hex.Matrix Int k k) {j : Nat} (hj : j < k) :
    gsoNormR B j = (((Hex.GramSchmidt.Int.basis B).row ⟨j, hj⟩).normSq : ℝ) :=
  dite_eq_left hj

private theorem gsoNormR_pos {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent) {j : Nat} (hj : j < k) :
    0 < gsoNormR B j := by
  rw [gsoNormR_eq B hj]
  exact (Rat.cast_pos (K := ℝ)).mpr (gso_normSq_pos B hind ⟨j, hj⟩)

private theorem gsoNormR_eq_div_gramDet {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent) {j : Nat} (hj : j < k) :
    gsoNormR B j = (Hex.GramSchmidt.Int.gramDet B (j + 1) hj : ℝ) /
      (Hex.GramSchmidt.Int.gramDet B j (Nat.le_of_lt hj) : ℝ) := by
  rw [gsoNormR_eq B hj]
  simpa using congrArg (fun q : Rat => (q : ℝ)) (Hex.GramSchmidt.Int.basis_normSq B hind j hj)

private theorem exists_int_dist_le_half (r : Rat) : ∃ q : Int, ((q : Rat) - r) ^ 2 ≤ 1 / 4 := by
  let q : Int := ⌊r + 1 / 2⌋
  refine ⟨q, ?_⟩
  have h1 : (q : Rat) ≤ r + 1 / 2 := Int.floor_le (r + 1 / 2)
  have h2 : r + 1 / 2 < (q : Rat) + 1 := Int.lt_floor_add_one (r + 1 / 2)
  have habs1 : -(1 / 2 : Rat) ≤ (q : Rat) - r := by linarith
  have habs2 : (q : Rat) - r ≤ 1 / 2 := by linarith
  nlinarith

/-- **Subblock Monotonicity (Primal)**: if `[a, b)` is `PrimalClean99`, then every prefix subblock
`[a, b')` (`a < b' ≤ b`) is ALSO `PrimalClean99`! -/
theorem primalClean99_subblock {k : Nat} (B : Hex.Matrix Int k k)
    {a b b' : Nat} (hab' : a < b') (hb'b : b' ≤ b) (hb : b ≤ k)
    (hclean : PrimalClean99 B a b) : PrimalClean99 B a b' := by
  intro z hz
  let zExt : Fin (b - a) → Int := fun u =>
    if hu : u.val < b' - a then z ⟨u.val, hu⟩ else 0
  have hzExt_ne : zExt ≠ 0 := by
    intro h0; apply hz; ext u
    have := congrFun h0 ⟨u.val, by omega⟩
    simpa [zExt, u.isLt] using this
  have hnorm_eq : projectedNormSq B a b zExt = projectedNormSq B a b' z := by
    unfold projectedNormSq
    rw [dite_eq_left ⟨by omega, hb⟩, dite_eq_left ⟨hab', by omega⟩]
    have hzero_hi : ∀ t : Fin (b - a), ¬ t.val < b' - a →
        (∑ u : Fin (b - a), (zExt u : Rat) *
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) ⟨a + u.val, by omega⟩ ⟨a + t.val, by omega⟩) ^ 2 *
          ((Hex.GramSchmidt.Int.basis B).row ⟨a + t.val, by omega⟩).normSq = 0 := by
      intro t ht
      have hsum0 : (∑ u : Fin (b - a), (zExt u : Rat) *
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) ⟨a + u.val, by omega⟩ ⟨a + t.val, by omega⟩) = 0 := by
        refine Finset.sum_eq_zero fun u _ => ?_
        by_cases hu : u.val < b' - a
        · rw [Hex.GramSchmidt.Int.coeffs_upper B (a + u.val) (a + t.val) (by omega) (by omega) (by omega), mul_zero]
        · simp [zExt, hu]
      rw [hsum0]; ring
    have hterm_lo : ∀ t : Fin (b' - a),
        (∑ u : Fin (b - a), (zExt u : Rat) *
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) ⟨a + u.val, by omega⟩ ⟨a + t.val, by omega⟩) =
        ∑ u : Fin (b' - a), (z u : Rat) *
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) ⟨a + u.val, by omega⟩ ⟨a + t.val, by omega⟩ := by
      intro t
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun u : Fin (b - a) => u.val < b' - a)))]
      · refine Finset.sum_bij (fun u hu => ⟨u.val, (Finset.mem_filter.mp hu).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun x _ y _ h => Fin.ext (congrArg (Fin.val (n := b' - a)) h))
          (fun u _ => ⟨⟨u.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩, Fin.ext rfl⟩)
          (fun u hu => by
            have hu' : u.val < b' - a := (Finset.mem_filter.mp hu).2
            simp only [zExt, hu', ↓reduceDIte])
      · intro u _ hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp [zExt, hu]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun t : Fin (b - a) => t.val < b' - a)))]
    · refine Finset.sum_bij (fun t ht => ⟨t.val, (Finset.mem_filter.mp ht).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun x _ y _ h => Fin.ext (congrArg (Fin.val (n := b' - a)) h))
        (fun t _ => ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, Fin.ext rfl⟩)
        (fun t ht => by
          have ht' : t.val < b' - a := (Finset.mem_filter.mp ht).2
          have := hterm_lo ⟨t.val, ht'⟩
          dsimp only [] at this; rw [this])
    · intro t _ ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact hzero_hi t ht
  have h0_eq : projectedNormSq B a b (blockUnit0 a b) = projectedNormSq B a b' (blockUnit0 a b') := by
    rw [projectedNormSq_eq_projBlockNormSq B a b (by omega) hb, projBlockNormSq_unit0 B a b (by omega) hb,
      projectedNormSq_eq_projBlockNormSq B a b' hab' (by omega), projBlockNormSq_unit0 B a b' hab' (by omega)]
  rw [← h0_eq, ← hnorm_eq]
  exact hclean zExt hzExt_ne

/-- **Subblock Monotonicity (Dual)**: if `[a, b)` is `DualClean99`, then every suffix subblock
`[a', b)` (`a ≤ a' < b`) is ALSO `DualClean99`! -/
theorem dualClean99_subblock {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    {a a' b : Nat} (haa' : a ≤ a') (ha'b : a' < b) (hb : b ≤ k)
    (hclean : DualClean99 B a b hb) : DualClean99 B a' b hb := by
  intro z hz
  let zExt : Fin (b - a) → Int := fun u =>
    if hu : u.val < b - a' then z ⟨u.val, hu⟩ else 0
  have hzExt_ne : zExt ≠ 0 := by
    intro h0; apply hz; ext u
    have := congrFun h0 ⟨u.val, by omega⟩
    simpa [zExt, u.isLt] using this
  have hnorm_eq : dualNormSq B a b hb zExt = dualNormSq B a' b hb z := by
    unfold dualNormSq
    have hzero_hi : ∀ r : Fin (b - a), ¬ r.val < b - a' →
        (∑ t ∈ Finset.Ici r, gsoInv B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * (zExt t : ℚ)) ^ 2 *
          ((Hex.GramSchmidt.Int.gramDet B (b - 1 - r.val) (by omega) : ℚ) /
            (Hex.GramSchmidt.Int.gramDet B (b - r.val) (by omega) : ℚ)) = 0 := by
      intro r hr
      have hs0 : (∑ t ∈ Finset.Ici r, gsoInv B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * (zExt t : ℚ)) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have hrt : r.val ≤ t.val := Fin.le_def.mp (Finset.mem_Ici.mp ht)
        simp [zExt, show ¬ t.val < b - a' by omega]
      rw [hs0]; ring
    have hterm_lo : ∀ r : Fin (b - a'),
        (∑ t ∈ Finset.Ici (⟨r.val, by omega⟩ : Fin (b - a)),
          gsoInv B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * (zExt t : ℚ)) =
        ∑ t ∈ Finset.Ici r, gsoInv B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * (z t : ℚ) := by
      intro r
      have hsub : (Finset.Ici (⟨r.val, by omega⟩ : Fin (b - a))).filter (fun t => t.val < b - a') ⊆
          Finset.Ici ⟨r.val, by omega⟩ := Finset.filter_subset _ _
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_bij (fun t ht => ⟨t.val, (Finset.mem_filter.mp ht).2⟩)
          (fun t ht => by
            have h1 := (Finset.mem_filter.mp ht).1
            rw [Finset.mem_Ici, Fin.le_def] at h1 ⊢
            exact h1)
          (fun x _ y _ h => Fin.ext (congrArg (Fin.val (n := b - a')) h))
          (fun t ht => ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨by
            rw [Finset.mem_Ici, Fin.le_def] at ht ⊢
            exact ht, t.isLt⟩, Fin.ext rfl⟩)
          (fun t ht => by
            have ht' : t.val < b - a' := (Finset.mem_filter.mp ht).2
            simp only [zExt, ht', ↓reduceDIte])
      · intro t ht hnot
        have hlt : ¬ t.val < b - a' := fun h => hnot (Finset.mem_filter.mpr ⟨ht, h⟩)
        simp [zExt, hlt]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun r : Fin (b - a) => r.val < b - a')))]
    · refine Finset.sum_bij (fun r hr => ⟨r.val, (Finset.mem_filter.mp hr).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun x _ y _ h => Fin.ext (congrArg (Fin.val (n := b - a')) h))
        (fun r _ => ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, Fin.ext rfl⟩)
        (fun r hr => by
          have hr' : r.val < b - a' := (Finset.mem_filter.mp hr).2
          have := hterm_lo ⟨r.val, hr'⟩
          have hr_eq : (⟨r.val, by omega⟩ : Fin (b - a)) = r := Fin.ext rfl
          rw [hr_eq] at this; rw [this])
    · intro r _ hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact hzero_hi r hr
  have hP_pos : ∀ (lo : Nat), lo ≤ b → (0 : ℚ) <
      ∏ j ∈ Finset.Icc lo b, if hj : j ≤ k then (Hex.GramSchmidt.Int.gramDet B j hj : ℚ) else 1 := fun lo _ => by
    refine Finset.prod_pos fun j hj => ?_
    have hj_le : j ≤ k := (Finset.mem_Icc.mp hj).2.trans hb
    rw [dite_eq_left hj_le]; exact_mod_cast gramDet_pos_all B hind j hj_le
  have hniQ : (99 : ℚ) * dualNormSq B a b hb (dualUnit0 (b - a)) ≤ 100 * dualNormSq B a b hb zExt := by
    have h1 : ((99 * dualClearedNorm B a b hb (dualUnit0 (b - a)) : Int) : ℚ) ≤
        ((100 * dualClearedNorm B a b hb zExt : Int) : ℚ) := by exact_mod_cast hclean zExt hzExt_ne
    rw [Int.cast_mul, Int.cast_mul, dualClearedNorm_eq_prod_mul_dualNormSq B hind,
      dualClearedNorm_eq_prod_mul_dualNormSq B hind] at h1
    have hp := hP_pos a (by omega)
    push_cast at h1; nlinarith
  rw [dualNormSq_unit0 B a b (by omega) hb, ← dualNormSq_unit0 B a' b ha'b hb, hnorm_eq] at hniQ
  have hresQ : ((99 * dualClearedNorm B a' b hb (dualUnit0 (b - a')) : Int) : ℚ) ≤
      ((100 * dualClearedNorm B a' b hb z : Int) : ℚ) := by
    rw [Int.cast_mul, Int.cast_mul, dualClearedNorm_eq_prod_mul_dualNormSq B hind,
      dualClearedNorm_eq_prod_mul_dualNormSq B hind]
    have hp := hP_pos a' (by omega)
    push_cast; nlinarith
  exact_mod_cast hresQ

/-- **`(99/100)`-Primal CE96 Determinant Bound (`1 ≤ b - a ≤ 96`)** directly from `ce_upperTriangular96`. -/
theorem primalClean99_gramDet_pow_le_ce96 {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (a b : Nat) (hab : a < b) (hb : b ≤ k) (hL96 : b - a ≤ 96)
    (hclean : PrimalClean99 B a b) :
    let L := b - a
    ((Hex.GramSchmidt.Int.gramDet B (a + 1) (by omega) : ℝ) /
      (Hex.GramSchmidt.Int.gramDet B a (by omega) : ℝ)) ^ L ≤
      ((100 / 99 : ℝ) * (gammaBarRatCE96 L : ℝ)) ^ L *
        ((Hex.GramSchmidt.Int.gramDet B b hb : ℝ) /
          (Hex.GramSchmidt.Int.gramDet B a (by omega) : ℝ)) := by
  intro L
  have hL1 : 1 ≤ L := by dsimp [L]; omega
  have hnorm_pos : ∀ r : Fin L, (0 : ℝ) <
      (Hex.GramSchmidt.Int.gramDet B (a + r.val + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet B (a + r.val) (by omega) : ℝ) := fun r =>
    div_pos (by exact_mod_cast gramDet_pos_all B hind (a + r.val + 1) (by omega))
            (by exact_mod_cast gramDet_pos_all B hind (a + r.val) (by omega))
  let sqG : Fin L → ℝ := fun r =>
    Real.sqrt ((Hex.GramSchmidt.Int.gramDet B (a + r.val + 1) (by omega) : ℝ) /
      (Hex.GramSchmidt.Int.gramDet B (a + r.val) (by omega) : ℝ))
  let R : Fin L → Fin L → ℝ := fun r t =>
    if r.val ≤ t.val then
      sqG r * ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) ⟨a + t.val, by omega⟩ ⟨a + r.val, by omega⟩ : Rat) : ℝ)
    else 0
  have hupper : ∀ r t : Fin L, t.val < r.val → R r t = 0 := fun r t h => by
    simp only [R, show ¬ r.val ≤ t.val by omega, ↓reduceIte]
  have hdiag : ∀ r : Fin L, 0 < R r r := fun r => by
    simp only [R, le_refl, ↓reduceIte]
    have hd1 : Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) ⟨a + r.val, by omega⟩ ⟨a + r.val, by omega⟩ = 1 :=
      Hex.GramSchmidt.Int.coeffs_diag B (a + r.val) (by omega)
    rw [hd1, Rat.cast_one, mul_one]; exact Real.sqrt_pos.mpr (hnorm_pos r)
  obtain ⟨z, hz_ne, hz_le⟩ := ce_upperTriangular96 hL1 hL96 R hupper hdiag
  have hlhs : (∑ r : Fin L, (∑ t ∈ Finset.Ici r, R r t * (z t : ℝ)) ^ 2) = (projectedNormSq B a b z : ℝ) := by
    unfold projectedNormSq
    rw [dite_eq_left ⟨hab, hb⟩, Rat.cast_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hinner : (∑ t ∈ Finset.Ici r, R r t * (z t : ℝ)) =
        sqG r * ∑ u : Fin L, (z u : ℝ) *
          ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) ⟨a + u.val, by omega⟩ ⟨a + r.val, by omega⟩ : Rat) : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (Finset.Ici r))]
      · refine Finset.sum_congr rfl fun t ht => ?_
        have hrt : r.val ≤ t.val := Fin.le_def.mp (Finset.mem_Ici.mp ht)
        simp only [R, hrt, ↓reduceIte]; ring
      · intro u _ hu
        have hlt : a + u.val < a + r.val := by
          have : ¬ r ≤ u := fun h => hu (Finset.mem_Ici.mpr h)
          have : u.val < r.val := Nat.lt_of_not_le this
          omega
        rw [Hex.GramSchmidt.Int.coeffs_upper B (a + u.val) (a + r.val) (by omega) (by omega) hlt,
          Rat.cast_zero, mul_zero, mul_zero]
    rw [hinner, mul_pow, Real.sq_sqrt (hnorm_pos r).le]
    have hbn := Hex.GramSchmidt.Int.basis_normSq B hind (a + r.val) (by omega)
    have hbnR : (((Hex.GramSchmidt.Int.basis B).row ⟨a + r.val, by omega⟩).normSq : ℝ) =
        (Hex.GramSchmidt.Int.gramDet B (a + r.val + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet B (a + r.val) (by omega) : ℝ) := by
      simpa using congrArg (fun q : Rat => (q : ℝ)) hbn
    rw [Rat.cast_mul, hbnR, Rat.cast_pow, Rat.cast_sum]
    simp only [Rat.cast_mul, Rat.cast_intCast]
    ring
  have hprod : (∏ r : Fin L, R r r ^ 2) =
      (Hex.GramSchmidt.Int.gramDet B b hb : ℝ) / (Hex.GramSchmidt.Int.gramDet B a (by omega) : ℝ) := by
    have hterm : ∀ r : Fin L, R r r ^ 2 =
        (Hex.GramSchmidt.Int.gramDet B (a + r.val + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet B (a + r.val) (by omega) : ℝ) := fun r => by
      simp only [R, le_refl, ↓reduceIte]
      rw [Hex.GramSchmidt.Int.coeffs_diag B (a + r.val) (by omega), Rat.cast_one, mul_one]
      exact Real.sq_sqrt (hnorm_pos r).le
    simp_rw [hterm]
    have htele : ∀ (n : Nat) (hn : n ≤ L),
        (∏ r : Fin n,
          (Hex.GramSchmidt.Int.gramDet B (a + r.val + 1) (by omega) : ℝ) /
            (Hex.GramSchmidt.Int.gramDet B (a + r.val) (by omega) : ℝ)) =
          (Hex.GramSchmidt.Int.gramDet B (a + n) (by omega) : ℝ) /
            (Hex.GramSchmidt.Int.gramDet B a (by omega) : ℝ) := by
      intro n; induction n with
      | zero =>
        intro _; simp only [Finset.univ_eq_empty, Finset.prod_empty, Nat.add_zero]
        exact (div_self (show (Hex.GramSchmidt.Int.gramDet B a (by omega) : ℝ) ≠ 0 from
          (by exact_mod_cast gramDet_pos_all B hind a (by omega) : (0 : ℝ) < _).ne')).symm
      | succ n ih =>
        intro hn; rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega), Hex.GramSchmidt.Int.gramDet_subst_val B (a + n + 1) (a + (n + 1)) (by omega) (by omega) (by omega)]
        have hpos_n : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet B (a + n) (by omega) : ℝ) := by
          exact_mod_cast gramDet_pos_all B hind (a + n) (by omega)
        field_simp [hpos_n.ne']
    have hdet_b : Hex.GramSchmidt.Int.gramDet B (a + L) (by omega) = Hex.GramSchmidt.Int.gramDet B b hb :=
      Hex.GramSchmidt.Int.gramDet_subst_val B _ _ _ _ (by dsimp [L]; omega)
    rw [htele L le_rfl, hdet_b]
  rw [hlhs, hprod] at hz_le
  have hunit0 : (projectedNormSq B a b (blockUnit0 a b) : ℝ) =
      (Hex.GramSchmidt.Int.gramDet B (a + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet B a (by omega) : ℝ) := by
    rw [projectedNormSq_eq_projBlockNormSq B a b hab hb, projBlockNormSq_unit0 B a b hab hb]
    simpa using congrArg (fun q : Rat => (q : ℝ)) (Hex.GramSchmidt.Int.basis_normSq B hind a (by omega))
  have hniR : (Hex.GramSchmidt.Int.gramDet B (a + 1) (by omega) : ℝ) /
      (Hex.GramSchmidt.Int.gramDet B a (by omega) : ℝ) ≤ (100 / 99 : ℝ) * (projectedNormSq B a b z : ℝ) := by
    have h1 := (Rat.cast_le (K := ℝ)).mpr (hclean z hz_ne)
    push_cast at h1; rw [hunit0] at h1; linarith
  have hDa_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet B a (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all B hind a (by omega)
  have hDb_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet B b hb : ℝ) := by
    exact_mod_cast gramDet_pos_all B hind b hb
  have hDa1_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet B (a + 1) (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all B hind (a + 1) (by omega)
  have hcomb :
      (Hex.GramSchmidt.Int.gramDet B (a + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet B a (by omega) : ℝ) ≤
      ((100 / 99 : ℝ) * (gammaBarRatCE96 L : ℝ)) *
        ((Hex.GramSchmidt.Int.gramDet B b hb : ℝ) /
          (Hex.GramSchmidt.Int.gramDet B a (by omega) : ℝ)) ^ ((1 : ℝ) / (L : ℝ)) := by
    calc _ ≤ (100 / 99 : ℝ) * (projectedNormSq B a b z : ℝ) := hniR
      _ ≤ (100 / 99 : ℝ) * ((gammaBarRatCE96 L : ℝ) *
            ((Hex.GramSchmidt.Int.gramDet B b hb : ℝ) / (Hex.GramSchmidt.Int.gramDet B a (by omega) : ℝ)) ^ ((1 : ℝ) / (L : ℝ))) :=
          mul_le_mul_of_nonneg_left hz_le (by norm_num)
      _ = _ := by ring
  have hpow := pow_le_pow_left₀ (div_pos hDa1_pos hDa_pos).le hcomb L
  have hrpow : (((Hex.GramSchmidt.Int.gramDet B b hb : ℝ) /
      (Hex.GramSchmidt.Int.gramDet B a (by omega) : ℝ)) ^ ((1 : ℝ) / (L : ℝ))) ^ L =
      (Hex.GramSchmidt.Int.gramDet B b hb : ℝ) / (Hex.GramSchmidt.Int.gramDet B a (by omega) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hDb_pos hDa_pos).le,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  rw [mul_pow, hrpow] at hpow
  exact hpow

/-- **Automatic `(37/50)`-LLL at `(a, a+1)` from `PrimalClean99 B a b`** (zero extra LLL needed!). -/
theorem primalClean99_lll_first {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (a b : Nat) (h2 : 2 ≤ b - a) (hb : b ≤ k)
    (hclean : PrimalClean99 B a b) :
    ((37 : ℝ) / 50) * gsoNormR B a ≤ gsoNormR B (a + 1) := by
  let μ : Rat := Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) ⟨a + 1, by omega⟩ ⟨a, by omega⟩
  obtain ⟨q, hq⟩ := exists_int_dist_le_half (-μ)
  let z : Fin (b - a) → Int := fun u => if u.val = 0 then q else if u.val = 1 then 1 else 0
  have hz_ne : z ≠ 0 := by
    intro h0; have := congrFun h0 ⟨1, by omega⟩; simp [z] at this
  have hproj_z : projectedNormSq B a b z =
      ((q : Rat) + μ) ^ 2 * ((Hex.GramSchmidt.Int.basis B).row ⟨a, by omega⟩).normSq +
        ((Hex.GramSchmidt.Int.basis B).row ⟨a + 1, by omega⟩).normSq := by
    unfold projectedNormSq
    rw [dite_eq_left ⟨by omega, hb⟩]
    let t0 : Fin (b - a) := ⟨0, by omega⟩
    let t1 : Fin (b - a) := ⟨1, by omega⟩
    have ht01 : t0 ≠ t1 := fun h => by have := congrArg Fin.val h; dsimp [t0, t1] at this; omega
    have hsum_t : ∀ t : Fin (b - a), t ≠ t0 → t ≠ t1 →
        (∑ u : Fin (b - a), (z u : Rat) *
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) ⟨a + u.val, by omega⟩ ⟨a + t.val, by omega⟩) ^ 2 *
          ((Hex.GramSchmidt.Int.basis B).row ⟨a + t.val, by omega⟩).normSq = 0 := by
      intro t ht0 ht1
      have htv : 2 ≤ t.val := by
        have h0 : t.val ≠ 0 := fun h => ht0 (Fin.ext h)
        have h1 : t.val ≠ 1 := fun h => ht1 (Fin.ext h)
        omega
      have hs0 : (∑ u : Fin (b - a), (z u : Rat) *
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) ⟨a + u.val, by omega⟩ ⟨a + t.val, by omega⟩) = 0 := by
        refine Finset.sum_eq_zero fun u _ => ?_
        by_cases hu0 : u.val = 0
        · rw [Hex.GramSchmidt.Int.coeffs_upper B (a + u.val) (a + t.val) (by omega) (by omega) (by omega), mul_zero]
        · by_cases hu1 : u.val = 1
          · rw [Hex.GramSchmidt.Int.coeffs_upper B (a + u.val) (a + t.val) (by omega) (by omega) (by omega), mul_zero]
          · simp [z, hu0, hu1]
      rw [hs0]; ring
    rw [← Finset.sum_subset (Finset.subset_univ ({t0, t1} : Finset (Fin (b - a))))]
    · rw [Finset.sum_pair ht01]
      have hc0 : (∑ u : Fin (b - a), (z u : Rat) *
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) ⟨a + u.val, by omega⟩ ⟨a + t0.val, by omega⟩) =
          (q : Rat) + μ := by
        rw [← Finset.sum_subset (Finset.subset_univ ({t0, t1} : Finset (Fin (b - a))))]
        · rw [Finset.sum_pair ht01]
          have hd : Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) ⟨a + 0, by omega⟩ ⟨a + 0, by omega⟩ = 1 :=
            Hex.GramSchmidt.Int.coeffs_diag B (a + 0) (by omega)
          simp only [z, t0, t1, ↓reduceIte, Nat.one_ne_zero, Int.cast_one, one_mul, hd, mul_one]
          rfl
        · intro u _ hu; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
          have h0 : u.val ≠ 0 := fun h => hu.1 (Fin.ext h)
          have h1 : u.val ≠ 1 := fun h => hu.2 (Fin.ext h)
          simp [z, h0, h1]
      have hc1 : (∑ u : Fin (b - a), (z u : Rat) *
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) ⟨a + u.val, by omega⟩ ⟨a + t1.val, by omega⟩) = 1 := by
        rw [Finset.sum_eq_single t1]
        · have hd : Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) ⟨a + 1, by omega⟩ ⟨a + 1, by omega⟩ = 1 :=
            Hex.GramSchmidt.Int.coeffs_diag B (a + 1) (by omega)
          simp only [z, t1, Nat.one_ne_zero, ↓reduceIte, Int.cast_one, one_mul, hd]
        · intro u _ hu
          by_cases hu0 : u.val = 0
          · rw [Hex.GramSchmidt.Int.coeffs_upper B (a + u.val) (a + t1.val) (by omega) (by omega) (by dsimp [t1]; omega), mul_zero]
          · have hu1 : u.val ≠ 1 := fun h => hu (Fin.ext h)
            simp [z, hu0, hu1]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hc0, hc1]; dsimp only [t0, t1]; simp only [Nat.add_zero, one_pow, one_mul]
    · intro t _ ht; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      exact hsum_t t ht.1 ht.2
  have hunit0 : projectedNormSq B a b (blockUnit0 a b) = ((Hex.GramSchmidt.Int.basis B).row ⟨a, by omega⟩).normSq := by
    rw [projectedNormSq_eq_projBlockNormSq B a b (by omega) hb, projBlockNormSq_unit0 B a b (by omega) hb]
  have hni := hclean z hz_ne
  rw [hunit0, hproj_z] at hni
  have hpos0 : (0 : Rat) < ((Hex.GramSchmidt.Int.basis B).row ⟨a, by omega⟩).normSq :=
    gso_normSq_pos B hind ⟨a, by omega⟩
  have hq' : ((q : Rat) + μ) ^ 2 ≤ 1 / 4 := by simpa [sub_neg_eq_add] using hq
  have hrat : (37 / 50 : Rat) * ((Hex.GramSchmidt.Int.basis B).row ⟨a, by omega⟩).normSq ≤
      ((Hex.GramSchmidt.Int.basis B).row ⟨a + 1, by omega⟩).normSq := by nlinarith
  rw [gsoNormR_eq B (by omega), gsoNormR_eq B (by omega)]
  simpa using (Rat.cast_le (K := ℝ)).mpr hrat

/-- **Automatic `(37/50)`-LLL at `(b-2, b-1)` from `DualClean99 B a b`** (zero extra LLL inside `Dual-HKZ`!). -/
theorem dualClean99_lll_last {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (a b : Nat) (h2 : 2 ≤ b - a) (hb : b ≤ k)
    (hclean : DualClean99 B a b hb) :
    ((37 : ℝ) / 50) * gsoNormR B (b - 2) ≤ gsoNormR B (b - 1) := by
  let i1 : Fin k := ⟨b - 1, by omega⟩
  let i2 : Fin k := ⟨b - 2, by omega⟩
  let u12 : Rat := gsoInv B i1 i2
  obtain ⟨q, hq⟩ := exists_int_dist_le_half (-u12)
  let z : Fin (b - a) → Int := fun r => if r.val = 0 then q else if r.val = 1 then 1 else 0
  have hz_ne : z ≠ 0 := by
    intro h0; have := congrFun h0 ⟨1, by omega⟩; simp [z] at this
  have hdual_z : dualNormSq B a b hb z =
      ((q : Rat) + u12) ^ 2 *
        ((Hex.GramSchmidt.Int.gramDet B (b - 1) (by omega) : ℚ) / (Hex.GramSchmidt.Int.gramDet B b hb : ℚ)) +
      ((Hex.GramSchmidt.Int.gramDet B (b - 2) (by omega) : ℚ) / (Hex.GramSchmidt.Int.gramDet B (b - 1) (by omega) : ℚ)) := by
    unfold dualNormSq
    let r0 : Fin (b - a) := ⟨0, by omega⟩
    let r1 : Fin (b - a) := ⟨1, by omega⟩
    have hr01 : r0 ≠ r1 := fun h => by have := congrArg Fin.val h; dsimp [r0, r1] at this; omega
    have hzero_hi : ∀ r : Fin (b - a), r ≠ r0 → r ≠ r1 →
        (∑ t ∈ Finset.Ici r, gsoInv B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * (z t : ℚ)) ^ 2 *
          ((Hex.GramSchmidt.Int.gramDet B (b - 1 - r.val) (by omega) : ℚ) /
            (Hex.GramSchmidt.Int.gramDet B (b - r.val) (by omega) : ℚ)) = 0 := by
      intro r hr0 hr1
      have hrv : 2 ≤ r.val := by
        have h0 : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
        have h1 : r.val ≠ 1 := fun h => hr1 (Fin.ext h)
        omega
      have hs0 : (∑ t ∈ Finset.Ici r, gsoInv B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * (z t : ℚ)) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have htv : 2 ≤ t.val := by have := Fin.le_def.mp (Finset.mem_Ici.mp ht); omega
        simp [z, show t.val ≠ 0 by omega, show t.val ≠ 1 by omega]
      rw [hs0]; ring
    rw [← Finset.sum_subset (Finset.subset_univ ({r0, r1} : Finset (Fin (b - a))))]
    · rw [Finset.sum_pair hr01]
      have hc0 : (∑ t ∈ Finset.Ici r0, gsoInv B ⟨b - 1 - r0.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * (z t : ℚ)) =
          (q : Rat) + u12 := by
        have hsub : ({r0, r1} : Finset (Fin (b - a))) ⊆ Finset.Ici r0 := by
          intro x _; simp [Finset.mem_Ici, Fin.le_def, r0]
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair hr01]
          have heq1 : (⟨b - 1 - 0, by omega⟩ : Fin k) = i1 := Fin.ext rfl
          have heq2 : (⟨b - 1 - 1, by omega⟩ : Fin k) = i2 := Fin.ext (by dsimp [i2]; omega)
          dsimp only [r0, r1]
          simp only [z, ↓reduceIte, Nat.one_ne_zero, Int.cast_one, mul_one, heq1, heq2, gsoInv_diag, one_mul]
          rfl
        · intro t _ ht; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
          have h0 : t.val ≠ 0 := fun h => ht.1 (Fin.ext h)
          have h1 : t.val ≠ 1 := fun h => ht.2 (Fin.ext h)
          simp [z, h0, h1]
      have hc1 : (∑ t ∈ Finset.Ici r1, gsoInv B ⟨b - 1 - r1.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * (z t : ℚ)) = 1 := by
        rw [Finset.sum_eq_single r1]
        · have hd : gsoInv B ⟨b - 1 - 1, by omega⟩ ⟨b - 1 - 1, by omega⟩ = 1 := gsoInv_diag B ⟨b - 1 - 1, by omega⟩
          dsimp only [r1]; simp [z, hd]
        · intro t ht hne
          have htv : 1 ≤ t.val := Fin.le_def.mp (Finset.mem_Ici.mp ht)
          have h1 : t.val ≠ 1 := fun h => hne (Fin.ext h)
          simp [z, show t.val ≠ 0 by omega, h1]
        · intro h; exact False.elim (h (Finset.mem_Ici.mpr le_rfl))
      rw [hc0, hc1]; dsimp only [r0, r1]
      have hd1 := Hex.GramSchmidt.Int.gramDet_subst_val B (b - 1 - 0) (b - 1) (by omega) (by omega) (by omega)
      have hd2 := Hex.GramSchmidt.Int.gramDet_subst_val B (b - 0) b (by omega) hb (by omega)
      have hd3 := Hex.GramSchmidt.Int.gramDet_subst_val B (b - 1 - 1) (b - 2) (by omega) (by omega) (by omega)
      rw [hd1, hd2, hd3, one_pow, one_mul]
    · intro r _ hr; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      exact hzero_hi r hr.1 hr.2
  have hP_pos : (0 : ℚ) <
      ∏ j ∈ Finset.Icc a b, if hj : j ≤ k then (Hex.GramSchmidt.Int.gramDet B j hj : ℚ) else 1 := by
    refine Finset.prod_pos fun j hj => ?_
    have hj_le : j ≤ k := (Finset.mem_Icc.mp hj).2.trans hb
    rw [dite_eq_left hj_le]; exact_mod_cast gramDet_pos_all B hind j hj_le
  have hniQ : (99 : ℚ) * dualNormSq B a b hb (dualUnit0 (b - a)) ≤ 100 * dualNormSq B a b hb z := by
    have h1 : ((99 * dualClearedNorm B a b hb (dualUnit0 (b - a)) : Int) : ℚ) ≤
        ((100 * dualClearedNorm B a b hb z : Int) : ℚ) := by exact_mod_cast hclean z hz_ne
    rw [Int.cast_mul, Int.cast_mul, dualClearedNorm_eq_prod_mul_dualNormSq B hind,
      dualClearedNorm_eq_prod_mul_dualNormSq B hind] at h1
    push_cast at h1; nlinarith
  rw [dualNormSq_unit0 B a b (by omega) hb, hdual_z] at hniQ
  have hq' : ((q : Rat) + u12) ^ 2 ≤ 1 / 4 := by simpa [sub_neg_eq_add] using hq
  have hDb_pos : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet B b hb : ℚ) := by exact_mod_cast gramDet_pos_all B hind b hb
  have hDb1_pos : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet B (b - 1) (by omega) : ℚ) := by exact_mod_cast gramDet_pos_all B hind (b - 1) (by omega)
  have hDb2_pos : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet B (b - 2) (by omega) : ℚ) := by exact_mod_cast gramDet_pos_all B hind (b - 2) (by omega)
  have hinv_ineq : (37 / 50 : ℚ) * ((Hex.GramSchmidt.Int.gramDet B (b - 1) (by omega) : ℚ) / (Hex.GramSchmidt.Int.gramDet B b hb : ℚ)) ≤
      (Hex.GramSchmidt.Int.gramDet B (b - 2) (by omega) : ℚ) / (Hex.GramSchmidt.Int.gramDet B (b - 1) (by omega) : ℚ) := by
    have hpos_r := div_pos hDb1_pos hDb_pos
    nlinarith
  have hn1 := Hex.GramSchmidt.Int.basis_normSq B hind (b - 1) (by omega)
  have hn2 := Hex.GramSchmidt.Int.basis_normSq B hind (b - 2) (by omega)
  rw [Hex.GramSchmidt.Int.gramDet_subst_val B (b - 1 + 1) b (by omega) hb (by omega)] at hn1
  rw [Hex.GramSchmidt.Int.gramDet_subst_val B (b - 2 + 1) (b - 1) (by omega) (by omega) (by omega)] at hn2
  have hrat : (37 / 50 : ℚ) * ((Hex.GramSchmidt.Int.basis B).row ⟨b - 2, by omega⟩).normSq ≤
      ((Hex.GramSchmidt.Int.basis B).row ⟨b - 1, by omega⟩).normSq := by
    rw [hn1, hn2]
    rw [← mul_div_assoc, div_le_div_iff₀ hDb_pos hDb1_pos] at hinv_ineq
    rw [← mul_div_assoc, div_le_div_iff₀ hDb2_pos hDb1_pos]
    nlinarith [mul_pos hDb1_pos hDb2_pos]
  rw [gsoNormR_eq B (by omega), gsoNormR_eq B (by omega)]
  simpa using (Rat.cast_le (K := ℝ)).mpr hrat

/-! ## Section 3: Direct `SlideDual` & Mirror-Symmetric `DualSlide` Lattice Bridges -/

/-- Product of `gsoNormR B j` over `j ∈ [lo, hi)` equals `D[hi] / D[lo]`. -/
private theorem prod_gsoNormR_Ico {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ k) :
    (∏ j ∈ Finset.Ico lo hi, gsoNormR B j) =
      (Hex.GramSchmidt.Int.gramDet B hi hhi : ℝ) / (Hex.GramSchmidt.Int.gramDet B lo (by omega) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hlo
  induction m with
  | zero =>
    simp only [Nat.add_zero, Finset.Ico_self, Finset.prod_empty]
    exact (div_self (show (Hex.GramSchmidt.Int.gramDet B lo (by omega) : ℝ) ≠ 0 from
      (by exact_mod_cast gramDet_pos_all B hind lo (by omega) : (0 : ℝ) < _).ne')).symm
  | succ m ih =>
    have hprod_split : (∏ j ∈ Finset.Ico lo (lo + (m + 1)), gsoNormR B j) =
        (∏ j ∈ Finset.Ico lo (lo + m), gsoNormR B j) * gsoNormR B (lo + m) := by
      rw [show lo + (m + 1) = (lo + m) + 1 by omega, Finset.prod_Ico_succ_top (by omega)]
    rw [hprod_split, ih (by omega) (by omega), gsoNormR_eq_div_gramDet B hind (by omega),
      Hex.GramSchmidt.Int.gramDet_subst_val B (lo + m + 1) (lo + (m + 1)) (by omega) hhi (by omega)]
    have hpos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet B (lo + m) (by omega) : ℝ) := by
      exact_mod_cast gramDet_pos_all B hind (lo + m) (by omega)
    field_simp [hpos.ne']

/-- Log-space primal constraint helper from `PrimalClean99 B (base + i) (base + stop)`. -/
theorem log_primal_of_clean99 {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    {base i stop : Nat} (hstop_le : base + stop ≤ k) (hi : i < stop) (hL2 : 2 ≤ stop - i) (hL96 : stop - i ≤ 96)
    (hclean : PrimalClean99 B (base + i) (base + stop))
    {c0 : ℝ} (hc0 : 0 < c0)
    (d : Nat → ℝ) (hd : ∀ u < stop, d u = Real.log (gsoNormR B (base + u) / c0)) :
    let L := stop - i
    ((L - 1 : Nat) : ℝ) * d i - ∑ j ∈ Finset.Ico (i + 1) stop, d j ≤
      ((L * (lnGbCENat96 L + 168621) : Nat) : ℝ) / 16777216 := by
  intro L
  have hce := primalClean99_gramDet_pow_le_ce96 B hind (base + i) (base + stop) (by omega) hstop_le (by omega) hclean
  have hsub : base + stop - (base + i) = L := by dsimp [L]; omega
  rw [hsub] at hce
  rw [← gsoNormR_eq_div_gramDet B hind (by omega), ← prod_gsoNormR_Ico B hind (base + i) (base + stop) (by omega) hstop_le] at hce
  let g : Nat → ℝ := fun u => gsoNormR B (base + u) / c0
  have hg_pos : ∀ u < stop, 0 < g u := fun u hu => div_pos (gsoNormR_pos B hind (by omega)) hc0
  have hprod_g : (∏ j ∈ Finset.Ico i stop, g j) =
      (∏ j ∈ Finset.Ico (base + i) (base + stop), gsoNormR B j) / c0 ^ L := by
    have hshift : ∏ j ∈ Finset.Ico i stop, g j = ∏ j ∈ Finset.Ico (base + i) (base + stop), (gsoNormR B j / c0) := by
      refine Finset.prod_bij (fun j _ => base + j)
        (fun j hj => by simp only [Finset.mem_Ico] at hj ⊢; omega)
        (fun x _ y _ h => by omega)
        (fun r hr => ⟨r - base, by simp only [Finset.mem_Ico] at hr ⊢; omega, by have := (Finset.mem_Ico.mp hr).1; omega⟩)
        (fun _ _ => rfl)
    rw [hshift, Finset.prod_div_distrib, Finset.prod_const, Nat.card_Ico, hsub]
  have hineq_g : (g i) ^ L ≤ ((100 / 99 : ℝ) * (gammaBarRatCE96 L : ℝ)) ^ L * ∏ j ∈ Finset.Ico i stop, g j := by
    dsimp only [g]; rw [div_pow, hprod_g, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hce (pow_nonneg hc0.le L)
  have hsplit_p : ∏ j ∈ Finset.Ico i stop, g j = g i * ∏ j ∈ Finset.Ico (i + 1) stop, g j := by
    have hset : Finset.Ico i stop = insert i (Finset.Ico (i + 1) stop) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hset, Finset.prod_insert (by simp)]
  have hpow_s : (g i) ^ L = g i * (g i) ^ (L - 1) := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
  rw [hsplit_p, hpow_s] at hineq_g
  have hcancel : (g i) ^ (L - 1) ≤ ((100 / 99 : ℝ) * (gammaBarRatCE96 L : ℝ)) ^ L * ∏ j ∈ Finset.Ico (i + 1) stop, g j :=
    le_of_mul_le_mul_left (by linarith) (hg_pos i hi)
  have hgb : 0 < (gammaBarRatCE96 L : ℝ) := gammaBarRatCE96_pos_real (by omega) hL96
  have hprod_pos : 0 < ∏ j ∈ Finset.Ico (i + 1) stop, g j := Finset.prod_pos fun j hj => hg_pos j (Finset.mem_Ico.mp hj).2
  have hlog := Real.log_le_log (pow_pos (hg_pos i hi) (L - 1)) hcancel
  rw [Real.log_pow, Real.log_mul (pow_pos (mul_pos (by norm_num) hgb) L).ne' hprod_pos.ne',
    Real.log_pow, Real.log_mul (by norm_num) hgb.ne',
    Real.log_prod (fun j hj => (hg_pos j (Finset.mem_Ico.mp hj).2).ne')] at hlog
  have hdi : Real.log (g i) = d i := (hd i hi).symm
  have hdj : ∑ j ∈ Finset.Ico (i + 1) stop, Real.log (g j) = ∑ j ∈ Finset.Ico (i + 1) stop, d j :=
    Finset.sum_congr rfl fun j hj => (hd j (Finset.mem_Ico.mp hj).2).symm
  rw [hdi, hdj] at hlog
  have hln := lnGbCENat96_spec hL2 hL96
  have h99 := log_100_div_99_le
  push_cast
  nlinarith [show ((L : ℝ) * ((lnGbCENat96 L : ℝ) + 168621)) / 16777216 =
    (L : ℝ) * ((lnGbCENat96 L : ℝ) / 16777216 + (168621 : ℝ) / 16777216) by ring]

/-- Log-space dual constraint helper from `DualClean99 B (base + start) (base + i + 1)`. -/
theorem log_dual_of_clean99 {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    {base start i : Nat} (hi_le : base + i + 1 ≤ k) (hsi : start < i) (hL2 : 2 ≤ i + 1 - start) (hL96 : i + 1 - start ≤ 96)
    (hclean : DualClean99 B (base + start) (base + i + 1) hi_le)
    {c0 : ℝ} (hc0 : 0 < c0)
    (d : Nat → ℝ) (hd : ∀ u ≤ i, d u = Real.log (gsoNormR B (base + u) / c0)) :
    let L := i + 1 - start
    (∑ j ∈ Finset.Ico start i, d j) - ((L - 1 : Nat) : ℝ) * d i ≤
      ((L * (lnGbCENat96 L + 168621) : Nat) : ℝ) / 16777216 := by
  intro L
  have hce := dual_svp_no_improve_ce96 B hind (base + start) (base + i + 1) (by omega) hi_le (by omega) hclean
  have hsub : base + i + 1 - (base + start) = L := by dsimp [L]; omega
  rw [hsub] at hce
  rw [Hex.GramSchmidt.Int.gramDet_subst_val B (base + i + 1 - 1) (base + i) (by omega) (by omega) (by omega)] at hce
  have hDa_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet B (base + start) (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all B hind (base + start) (by omega)
  have hDb_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet B (base + i + 1) hi_le : ℝ) := by
    exact_mod_cast gramDet_pos_all B hind (base + i + 1) hi_le
  have hDb1_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet B (base + i) (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all B hind (base + i) (by omega)
  have hprod_le :
      (Hex.GramSchmidt.Int.gramDet B (base + i + 1) hi_le : ℝ) /
        (Hex.GramSchmidt.Int.gramDet B (base + start) (by omega) : ℝ) ≤
      ((100 / 99 : ℝ) * (gammaBarRatCE96 L : ℝ)) ^ L *
        ((Hex.GramSchmidt.Int.gramDet B (base + i + 1) hi_le : ℝ) /
          (Hex.GramSchmidt.Int.gramDet B (base + i) (by omega) : ℝ)) ^ L := by
    have hmul := mul_le_mul_of_nonneg_right hce (mul_nonneg (pow_nonneg (div_pos hDb_pos hDb1_pos).le L) (div_pos hDb_pos hDa_pos).le)
    have hcancel_l : ((Hex.GramSchmidt.Int.gramDet B (base + i) (by omega) : ℝ) / (Hex.GramSchmidt.Int.gramDet B (base + i + 1) hi_le : ℝ)) ^ L *
        (((Hex.GramSchmidt.Int.gramDet B (base + i + 1) hi_le : ℝ) / (Hex.GramSchmidt.Int.gramDet B (base + i) (by omega) : ℝ)) ^ L *
          ((Hex.GramSchmidt.Int.gramDet B (base + i + 1) hi_le : ℝ) / (Hex.GramSchmidt.Int.gramDet B (base + start) (by omega) : ℝ))) =
        (Hex.GramSchmidt.Int.gramDet B (base + i + 1) hi_le : ℝ) / (Hex.GramSchmidt.Int.gramDet B (base + start) (by omega) : ℝ) := by
      rw [← mul_assoc, ← mul_pow, div_mul_div_cancel₀ hDb_pos.ne', div_self hDb1_pos.ne', one_pow, one_mul]
    have hcancel_r : ((100 / 99 : ℝ) * (gammaBarRatCE96 L : ℝ)) ^ L *
        ((Hex.GramSchmidt.Int.gramDet B (base + start) (by omega) : ℝ) / (Hex.GramSchmidt.Int.gramDet B (base + i + 1) hi_le : ℝ)) *
        (((Hex.GramSchmidt.Int.gramDet B (base + i + 1) hi_le : ℝ) / (Hex.GramSchmidt.Int.gramDet B (base + i) (by omega) : ℝ)) ^ L *
          ((Hex.GramSchmidt.Int.gramDet B (base + i + 1) hi_le : ℝ) / (Hex.GramSchmidt.Int.gramDet B (base + start) (by omega) : ℝ))) =
        ((100 / 99 : ℝ) * (gammaBarRatCE96 L : ℝ)) ^ L *
          ((Hex.GramSchmidt.Int.gramDet B (base + i + 1) hi_le : ℝ) / (Hex.GramSchmidt.Int.gramDet B (base + i) (by omega) : ℝ)) ^ L := by
      field_simp [hDa_pos.ne', hDb_pos.ne', hDb1_pos.ne']
    rw [hcancel_l, hcancel_r] at hmul; exact hmul
  rw [← prod_gsoNormR_Ico B hind (base + start) (base + i + 1) (by omega) hi_le,
    ← gsoNormR_eq_div_gramDet B hind (by omega)] at hprod_le
  let g : Nat → ℝ := fun u => gsoNormR B (base + u) / c0
  have hg_pos : ∀ u ≤ i, 0 < g u := fun u hu => div_pos (gsoNormR_pos B hind (by omega)) hc0
  have hprod_g : (∏ j ∈ Finset.Ico start (i + 1), g j) =
      (∏ j ∈ Finset.Ico (base + start) (base + i + 1), gsoNormR B j) / c0 ^ L := by
    have hshift : ∏ j ∈ Finset.Ico start (i + 1), g j = ∏ j ∈ Finset.Ico (base + start) (base + i + 1), (gsoNormR B j / c0) := by
      refine Finset.prod_bij (fun j _ => base + j)
        (fun j hj => by simp only [Finset.mem_Ico] at hj ⊢; omega)
        (fun x _ y _ h => by omega)
        (fun r hr => ⟨r - base, by simp only [Finset.mem_Ico] at hr ⊢; omega, by have := (Finset.mem_Ico.mp hr).1; omega⟩)
        (fun _ _ => rfl)
    rw [hshift, Finset.prod_div_distrib, Finset.prod_const, Nat.card_Ico, hsub]
  have hineq_g : (∏ j ∈ Finset.Ico start (i + 1), g j) ≤ ((100 / 99 : ℝ) * (gammaBarRatCE96 L : ℝ)) ^ L * (g i) ^ L := by
    dsimp only [g]; rw [hprod_g, div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hprod_le (pow_nonneg hc0.le L)
  rw [Finset.prod_Ico_succ_top hsi.le] at hineq_g
  have hpow_s : (g i) ^ L = (g i) ^ (L - 1) * g i := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ]
  rw [hpow_s] at hineq_g
  have hcancel : (∏ j ∈ Finset.Ico start i, g j) ≤ ((100 / 99 : ℝ) * (gammaBarRatCE96 L : ℝ)) ^ L * (g i) ^ (L - 1) :=
    le_of_mul_le_mul_right (by linarith) (hg_pos i le_rfl)
  have hgb : 0 < (gammaBarRatCE96 L : ℝ) := gammaBarRatCE96_pos_real (by omega) hL96
  have hprod_pos : 0 < ∏ j ∈ Finset.Ico start i, g j := Finset.prod_pos fun j hj => hg_pos j (Finset.mem_Ico.mp hj).2.le
  have hlog := Real.log_le_log hprod_pos hcancel
  rw [Real.log_prod (fun j hj => (hg_pos j (Finset.mem_Ico.mp hj).2.le).ne'),
    Real.log_mul (pow_pos (mul_pos (by norm_num) hgb) L).ne' (pow_pos (hg_pos i le_rfl) (L - 1)).ne',
    Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) hgb.ne'] at hlog
  have hdi : Real.log (g i) = d i := (hd i le_rfl).symm
  have hdj : ∑ j ∈ Finset.Ico start i, Real.log (g j) = ∑ j ∈ Finset.Ico start i, d j :=
    Finset.sum_congr rfl fun j hj => (hd j (Finset.mem_Ico.mp hj).2.le).symm
  rw [hdi, hdj] at hlog
  have hln := lnGbCENat96_spec hL2 hL96
  have h99 := log_100_div_99_le
  push_cast
  nlinarith [show ((L : ℝ) * ((lnGbCENat96 L : ℝ) + 168621)) / 16777216 =
    (L : ℝ) * ((lnGbCENat96 L : ℝ) / 16777216 + (168621 : ℝ) / 16777216) by ring]

/-- **Direct `SlideDual` Lattice Bridge (for Primal-Enum on `s ∈ (β₁, 2*β₁]`)**:
connects a clean `P0 + Left Dual-HKZ + Right Dual-HKZ + Single-Cut Bridges + Tail-Trim` block
`[base, base + s)` directly into `SlideDualProfile s β₁ 168621`! -/
theorem slideDualProfile_of_clean_lattice {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (base s β₁ : Nat) (hβ : 2 ≤ β₁) (hβ96 : β₁ ≤ 96) (hs_lo : β₁ < s) (hs_hi : s ≤ 2 * β₁)
    (hstop : base + s ≤ k)
    (hP0 : PrimalClean99 B base (base + β₁))
    (hPb : PrimalClean99 B (base + (β₁ - 1)) (base + min (2 * β₁ - 1) s))
    (hDual : ∀ i, 2 ≤ i → (hi : i < s) →
      DualClean99 B (base + if i ≤ β₁ then 1 else β₁) (base + i + 1) (by omega))
    (hCutLov : ((37 : ℝ) / 50) * gsoNormR B (base + (β₁ - 1)) ≤ gsoNormR B (base + β₁))
    (hTrim : gsoNormR B (base + (s - 1)) ≤ gsoNormR B base) :
    let gsRatio : Nat → ℝ := fun u => gsoNormR B (base + u) / gsoNormR B base
    SlideDualProfile s β₁ 168621 (fun u => Real.log (gsRatio u)) := by
  intro gsRatio
  have hc0 : 0 < gsoNormR B base := gsoNormR_pos B hind (by omega)
  have hgs_pos : ∀ u < s, 0 < gsRatio u := fun u hu => div_pos (gsoNormR_pos B hind (by omega)) hc0
  refine ⟨hβ, hβ96, hs_lo, hs_hi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `d 0 = 0`
    dsimp only [gsRatio]; rw [Nat.add_zero, div_self hc0.ne', Real.log_one]
  · -- Automatic `(37/50)`-LLL for ALL `j < s - 1`!
    intro j hj
    have hlll_pair : ((37 : ℝ) / 50) * gsoNormR B (base + j) ≤ gsoNormR B (base + (j + 1)) := by
      by_cases hj0 : j = 0
      · subst hj0
        simpa only [Nat.add_zero] using primalClean99_lll_first B hind base (base + β₁) (by omega) (by omega) hP0
      · by_cases hcut : j = β₁ - 1
        · rw [hcut, show β₁ - 1 + 1 = β₁ by omega]; exact hCutLov
        · have hcl := hDual (j + 1) (by omega) (by omega)
          have hlen2 : 2 ≤ (base + (j + 1) + 1) - (base + if j + 1 ≤ β₁ then 1 else β₁) := by
            split_ifs <;> omega
          have hlll := dualClean99_lll_last B hind _ _ hlen2 (by omega) hcl
          rwa [show base + (j + 1) + 1 - 2 = base + j by omega,
               show base + (j + 1) + 1 - 1 = base + (j + 1) by omega] at hlll
    have h1 := hgs_pos j (by omega)
    have h2 := hgs_pos (j + 1) (by omega)
    have hdiv : gsRatio j / gsRatio (j + 1) ≤ (50 : ℝ) / 37 := by
      rw [div_le_iff₀ h2]
      dsimp only [gsRatio]
      have hdiv_c := div_le_div_of_nonneg_right hlll_pair hc0.le
      linarith [show ((37 : ℝ) / 50) * gsoNormR B (base + j) / gsoNormR B base =
        ((37 : ℝ) / 50) * (gsoNormR B (base + j) / gsoNormR B base) by ring]
    have hlog := Real.log_le_log (div_pos h1 h2) hdiv
    rw [Real.log_div h1.ne' h2.ne'] at hlog
    exact hlog.trans log_50_div_37_le
  · -- Tail-Trim `d (s - 1) ≤ 0`
    exact Real.log_nonpos (hgs_pos (s - 1) (by omega)).le ((div_le_one hc0).mpr hTrim)
  · -- `P0` on `[0, β₁)`
    have h := log_primal_of_clean99 B hind (base := base) (i := 0) (stop := β₁)
      (by omega) (by omega) hβ hβ96 (by simpa only [Nat.add_zero] using hP0) hc0
      (fun u => Real.log (gsRatio u)) (fun _ _ => rfl)
    have hd0 : Real.log (gsRatio 0) = 0 := by dsimp only [gsRatio]; rw [Nat.add_zero, div_self hc0.ne', Real.log_one]
    simpa only [Nat.sub_zero, hd0, mul_zero, zero_sub] using h
  · -- `Primal Bridge` at `β₁ - 1`
    have h := log_primal_of_clean99 B hind (base := base) (i := β₁ - 1) (stop := min (2 * β₁ - 1) s)
      (by omega) (by omega) (by omega) (by omega) hPb hc0
      (fun u => Real.log (gsRatio u)) (fun _ _ => rfl)
    simpa only [show β₁ - 1 + 1 = β₁ by omega] using h
  · -- `Dual-HKZ` + `Dual Bridge`
    intro i hi2 his
    have hL2 : 2 ≤ i + 1 - (if i ≤ β₁ then 1 else β₁) := by split_ifs <;> omega
    have hL96 : i + 1 - (if i ≤ β₁ then 1 else β₁) ≤ 96 := by split_ifs <;> omega
    exact log_dual_of_clean99 B hind (base := base) (start := if i ≤ β₁ then 1 else β₁) (i := i)
      (by omega) (by split_ifs <;> omega) hL2 hL96 (hDual i hi2 his) hc0
      (fun u => Real.log (gsRatio u)) (fun _ _ => rfl)

/-- **Mirror-Symmetric `DualSlide` Lattice Bridge (for Dual-Enum on `s ∈ (β₁, 2*β₁]`)**:
under index reversal `u ↦ s - 1 - u`, a `D0 + Right Primal-HKZ + Left Primal-HKZ + Single-Cut Bridges +
Dual-Tail-Trim` block `[base, base + s)` satisfies THE EXACT SAME `SlideDualProfile s β₁ 168621` on
`dualGsRatio u = ‖b*_{base + s - 1}‖² / ‖b*_{base + s - 1 - u}‖²` — reusing the EXACT SAME
Farkas certificates (`≤ 2^{141.36}` for ALL `s = 41..64`!)! -/
theorem slideDualProfile_of_clean_dualSlide_lattice {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (base s β₁ : Nat) (hβ : 2 ≤ β₁) (hβ96 : β₁ ≤ 96) (hs_lo : β₁ < s) (hs_hi : s ≤ 2 * β₁)
    (hstop : base + s ≤ k)
    (hD0 : DualClean99 B (base + (s - β₁)) (base + s) hstop)
    (hDb : DualClean99 B (base + (s - min (2 * β₁ - 1) s)) (base + (s - β₁) + 1) (by omega))
    (hPrimal : ∀ u, 2 ≤ u → u < s →
      PrimalClean99 B (base + (s - 1 - u)) (base + (s - (if u ≤ β₁ then 1 else β₁))))
    (hCutLov : ((37 : ℝ) / 50) * gsoNormR B (base + (s - β₁ - 1)) ≤ gsoNormR B (base + (s - β₁)))
    (hTrim : gsoNormR B (base + (s - 1)) ≤ gsoNormR B base) :
    let dualGsRatio : Nat → ℝ := fun u => gsoNormR B (base + (s - 1)) / gsoNormR B (base + (s - 1 - u))
    SlideDualProfile s β₁ 168621 (fun u => Real.log (dualGsRatio u)) := by
  intro dualGsRatio
  have hcLast : 0 < gsoNormR B (base + (s - 1)) := gsoNormR_pos B hind (by omega)
  let dFwd : Nat → ℝ := fun r => Real.log (gsoNormR B (base + r) / gsoNormR B (base + (s - 1)))
  have hd_rev : ∀ u < s, Real.log (dualGsRatio u) = -dFwd (s - 1 - u) := fun u hu => by
    have hpos_u : 0 < gsoNormR B (base + (s - 1 - u)) := gsoNormR_pos B hind (by omega)
    dsimp only [dualGsRatio, dFwd]
    rw [Real.log_div hcLast.ne' hpos_u.ne', Real.log_div hpos_u.ne' hcLast.ne']; ring
  refine ⟨hβ, hβ96, hs_lo, hs_hi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `d_dual 0 = 0`
    dsimp only [dualGsRatio]; rw [Nat.sub_zero, div_self hcLast.ne', Real.log_one]
  · -- Automatic `(37/50)`-LLL on reversed dual!
    intro j hj
    rw [hd_rev j (by omega), hd_rev (j + 1) (by omega)]
    let p := s - 2 - j
    have hp1 : p + 1 = s - 1 - j := by dsimp [p]; omega
    rw [show s - 1 - (j + 1) = p by dsimp [p]; omega, ← hp1]
    have hlll_p : ((37 : ℝ) / 50) * gsoNormR B (base + p) ≤ gsoNormR B (base + (p + 1)) := by
      by_cases hj0 : j = 0
      · have hlll := dualClean99_lll_last B hind (base + (s - β₁)) (base + s) (by omega) hstop hD0
        rwa [show base + s - 2 = base + p by dsimp [p]; omega,
             show base + s - 1 = base + (p + 1) by dsimp [p]; omega] at hlll
      · by_cases hcut : j = β₁ - 1
        · rwa [show base + (s - β₁ - 1) = base + p by dsimp [p]; omega,
               show base + (s - β₁) = base + (p + 1) by dsimp [p]; omega] at hCutLov
        · have hcl := hPrimal (j + 1) (by omega) (by omega)
          have hlen2 : 2 ≤ (base + (s - if j + 1 ≤ β₁ then 1 else β₁)) - (base + (s - 1 - (j + 1))) := by
            split_ifs <;> omega
          have hlll := primalClean99_lll_first B hind _ _ hlen2 (by omega) hcl
          rwa [show base + (s - 1 - (j + 1)) = base + p by dsimp [p]; omega,
               show base + p + 1 = base + (p + 1) by omega] at hlll
    have hp_pos : 0 < gsoNormR B (base + p) := gsoNormR_pos B hind (by omega)
    have hp1_pos : 0 < gsoNormR B (base + (p + 1)) := gsoNormR_pos B hind (by omega)
    dsimp only [dFwd]
    rw [Real.log_div hp_pos.ne' hcLast.ne', Real.log_div hp1_pos.ne' hcLast.ne']
    have hdiv : gsoNormR B (base + p) / gsoNormR B (base + (p + 1)) ≤ 50 / 37 := by
      rw [div_le_iff₀ hp1_pos]; linarith
    have hlog := Real.log_le_log (div_pos hp_pos hp1_pos) hdiv
    rw [Real.log_div hp_pos.ne' hp1_pos.ne'] at hlog
    linarith [hlog.trans log_50_div_37_le]
  · -- Dual Tail-Trim: `d_dual (s - 1) ≤ 0`!
    dsimp only [dualGsRatio]; rw [Nat.sub_self, Nat.add_zero]
    have h0_pos : 0 < gsoNormR B base := gsoNormR_pos B hind (by omega)
    exact Real.log_nonpos (div_pos hcLast h0_pos).le ((div_le_one h0_pos).mpr hTrim)
  · -- Reversed `P0` = `D0` on `[s - β₁, s)`!
    have hD0' : DualClean99 B (base + (s - β₁)) (base + (s - 1) + 1) (by omega) :=
      dualClean99_congr rfl (by omega) hD0
    have hlogD := log_dual_of_clean99 B hind (base := base) (start := s - β₁) (i := s - 1)
      (by omega) (by omega) (by omega) (by omega) hD0' hcLast dFwd (fun _ _ => rfl)
    have hL_eq : s - 1 + 1 - (s - β₁) = β₁ := by omega
    dsimp only [] at hlogD
    rw [hL_eq] at hlogD
    have hd_last0 : dFwd (s - 1) = 0 := by dsimp only [dFwd]; rw [div_self hcLast.ne', Real.log_one]
    rw [hd_last0, mul_zero, sub_zero] at hlogD
    have hsum_eq : -(∑ j ∈ Finset.Ico 1 β₁, Real.log (dualGsRatio j)) = ∑ r ∈ Finset.Ico (s - β₁) (s - 1), dFwd r := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ => s - 1 - j)
        (fun j hj => by simp only [Finset.mem_Ico] at hj ⊢; omega)
        (fun x hx y hy h => by simp only [Finset.mem_Ico] at hx hy; omega)
        (fun r hr => ⟨s - 1 - r, by simp only [Finset.mem_Ico] at hr ⊢; omega, by simp only [Finset.mem_Ico] at hr; omega⟩)
        (fun j hj => by rw [hd_rev j (by have := (Finset.mem_Ico.mp hj).2; omega), neg_neg])
    rwa [hsum_eq]
  · -- Reversed `Primal Bridge` = `Dual Bridge`!
    dsimp only []
    let stop := min (2 * β₁ - 1) s
    let Lb := stop - (β₁ - 1)
    have hlogD := log_dual_of_clean99 B hind (base := base) (start := s - stop) (i := s - β₁)
      (by omega) (by dsimp [stop]; omega) (by dsimp [stop]; omega) (by dsimp [stop]; omega) hDb hcLast dFwd
      (fun _ _ => rfl)
    have hL_eq : s - β₁ + 1 - (s - stop) = Lb := by dsimp [Lb, stop]; omega
    dsimp only [] at hlogD
    rw [hL_eq] at hlogD
    have hd_cut : Real.log (dualGsRatio (β₁ - 1)) = -dFwd (s - β₁) := by
      rw [hd_rev (β₁ - 1) (by omega), show s - 1 - (β₁ - 1) = s - β₁ by omega]
    have hsum_eq : (∑ j ∈ Finset.Ico β₁ stop, Real.log (dualGsRatio j)) = -(∑ r ∈ Finset.Ico (s - stop) (s - β₁), dFwd r) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ => s - 1 - j)
        (fun j hj => by simp only [Finset.mem_Ico] at hj ⊢; dsimp [stop] at hj ⊢; omega)
        (fun x hx y hy h => by simp only [Finset.mem_Ico] at hx hy; dsimp [stop] at hx hy; omega)
        (fun r hr => ⟨s - 1 - r, by simp only [Finset.mem_Ico] at hr ⊢; dsimp [stop] at hr ⊢; omega,
          by simp only [Finset.mem_Ico] at hr; omega⟩)
        (fun j hj => by rw [hd_rev j (by have := (Finset.mem_Ico.mp hj).2; dsimp [stop] at this; omega)])
    change ((Lb - 1 : Nat) : ℝ) * Real.log (dualGsRatio (β₁ - 1)) - ∑ j ∈ Finset.Ico β₁ stop, Real.log (dualGsRatio j) ≤
      ((Lb * (lnGbCENat96 Lb + 168621) : Nat) : ℝ) / 16777216
    rw [hd_cut, hsum_eq]
    linarith
  · -- Reversed `Dual-HKZ` + `Dual Bridge` = `Primal-HKZ` + `Primal Bridge`!
    intro u hu2 hus
    dsimp only []
    let start := if u ≤ β₁ then 1 else β₁
    let L := u + 1 - start
    have hlogP := log_primal_of_clean99 B hind (base := base) (i := s - 1 - u) (stop := s - start)
      (by omega) (by dsimp [start]; split_ifs <;> omega) (by dsimp [start]; split_ifs <;> omega)
      (by dsimp [start]; split_ifs <;> omega) (hPrimal u hu2 hus) hcLast dFwd (fun _ _ => rfl)
    have hL_eq : s - start - (s - 1 - u) = L := by dsimp [L, start]; split_ifs <;> omega
    dsimp only [] at hlogP
    rw [hL_eq] at hlogP
    have hdu : Real.log (dualGsRatio u) = -dFwd (s - 1 - u) := hd_rev u hus
    have hsum_eq : (∑ j ∈ Finset.Ico start u, Real.log (dualGsRatio j)) =
        -(∑ r ∈ Finset.Ico (s - 1 - u + 1) (s - start), dFwd r) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ => s - 1 - j)
        (fun j hj => by simp only [Finset.mem_Ico] at hj ⊢; dsimp [start] at hj ⊢; split_ifs at hj ⊢ <;> omega)
        (fun x hx y hy h => by simp only [Finset.mem_Ico] at hx hy; omega)
        (fun r hr => ⟨s - 1 - r, by simp only [Finset.mem_Ico] at hr ⊢; dsimp [start] at hr ⊢; split_ifs at hr ⊢ <;> omega,
          by simp only [Finset.mem_Ico] at hr; omega⟩)
        (fun j hj => by rw [hd_rev j (by have := (Finset.mem_Ico.mp hj).2; omega)])
    change (∑ j ∈ Finset.Ico start u, Real.log (dualGsRatio j)) - ((L - 1 : Nat) : ℝ) * Real.log (dualGsRatio u) ≤
      ((L * (lnGbCENat96 L + 168621) : Nat) : ℝ) / 16777216
    rw [hdu, hsum_eq]
    linarith

/-! ## Section 4: Single-Integer `D[base + m_cut]` Monotone Termination -/

/-- Any `BlockUnimodular` transform inside `[lo, hi)` preserves `D[cut]` whenever `cut ≤ lo ∨ hi ≤ cut`! -/
theorem slideDual_preserve_cut {k lo hi cut : Nat}
    (B B' : Hex.Matrix Int k k) (E : _root_.Matrix (Fin k) (Fin k) Int)
    (hE : BlockUnimodular k lo hi E)
    (hmul : E * HexMatrixTheory.matrixEquiv B = HexMatrixTheory.matrixEquiv B')
    (hcut : cut ≤ k) (hout : cut ≤ lo ∨ hi ≤ cut) :
    Hex.GramSchmidt.Int.gramDet B' cut hcut = Hex.GramSchmidt.Int.gramDet B cut hcut :=
  blockUnimodular_gramDet_eq_outside B B' E hE hmul cut hcut hout

/-- Dual-SVP Bridge on `[lo, cut + 1)` strictly drops the single integer `D[cut]` by `< 99/100`! -/
theorem slideDual_bridge_drop_99_dual {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (lo cut : Nat) (h2 : 2 ≤ cut + 1 - lo) (hcut1 : cut + 1 ≤ k)
    (z : Fin (cut + 1 - lo) → Int) (hz : z ≠ 0)
    (himp : 100 * dualClearedNorm B lo (cut + 1) hcut1 z <
      99 * dualClearedNorm B lo (cut + 1) hcut1 (dualUnit0 (cut + 1 - lo))) :
    100 * Hex.GramSchmidt.Int.gramDet (dualInsert B lo (cut + 1) z) cut (by omega) <
      99 * Hex.GramSchmidt.Int.gramDet B cut (by omega) := by
  have h := dualInsert_gramDet_drop_99 B hind lo (cut + 1) h2 hcut1 z hz himp
  simpa only [Nat.add_sub_cancel] using h

#print axioms slideTeleCheckNat_sound
#print axioms mkSlideDualChernoffProfile
#print axioms primalClean99_subblock
#print axioms dualClean99_subblock
#print axioms primalClean99_lll_first
#print axioms dualClean99_lll_last
#print axioms slideDualProfile_of_clean_lattice
#print axioms slideDualProfile_of_clean_dualSlide_lattice
#print axioms slideDual_bridge_drop_99_dual

/-! ## Section 5: General Bridge-Cap `SlideDualProfileCap` (`pbCap ≤ 2 * β₁ - 1`) -/

/-- Generalized `SlideDualProfile` where the single-cut Primal/Dual bridge has upper index cap `pbCap`
(`β₁ + 1 ≤ pbCap ≤ 2 * β₁ - 1`, e.g. `pbCap = β₁ + betaLvl1 - 1 = 83` for Level-2 `β₁ = 56, β₀ = 28`). -/
structure SlideDualProfileCap (s β₁ pbCap slackNat : Nat) (d : Nat → ℝ) : Prop where
  hβ : 2 ≤ β₁
  hβ96 : β₁ ≤ 96
  hpb_lo : β₁ < pbCap
  hpb_hi : pbCap ≤ 2 * β₁ - 1
  hs_lo : β₁ < s
  hs_hi : s ≤ 2 * β₁
  hd0 : d 0 = 0
  hlll : ∀ j < s - 1, d j - d (j + 1) ≤ (5051776 : ℝ) / 16777216
  htrim : d (s - 1) ≤ 0
  hp0 : -(∑ j ∈ Finset.Ico 1 β₁, d j) ≤
    ((β₁ * (lnGbCENat96 β₁ + slackNat) : Nat) : ℝ) / 16777216
  hpb :
    let stop := min pbCap s
    let Lb := stop - (β₁ - 1)
    ((Lb - 1 : Nat) : ℝ) * d (β₁ - 1) - (∑ j ∈ Finset.Ico β₁ stop, d j) ≤
      ((Lb * (lnGbCENat96 Lb + slackNat) : Nat) : ℝ) / 16777216
  hdual : ∀ i, 2 ≤ i → i < s →
    let start := if i ≤ β₁ then 1 else β₁
    let L := i + 1 - start
    (∑ j ∈ Finset.Ico start i, d j) - ((L - 1 : Nat) : ℝ) * d i ≤
      ((L * (lnGbCENat96 L + slackNat) : Nat) : ℝ) / 16777216

theorem slideDualProfileCap_congr {s β₁ pbCap slackNat : Nat} {d₁ d₂ : Nat → ℝ}
    (heq : ∀ j < s, d₁ j = d₂ j) (h : SlideDualProfileCap s β₁ pbCap slackNat d₁) :
    SlideDualProfileCap s β₁ pbCap slackNat d₂ where
  hβ := h.hβ
  hβ96 := h.hβ96
  hpb_lo := h.hpb_lo
  hpb_hi := h.hpb_hi
  hs_lo := h.hs_lo
  hs_hi := h.hs_hi
  hd0 := by rw [← heq 0 (by have := h.hs_lo; omega)]; exact h.hd0
  hlll := fun j hj => by rw [← heq j (by omega), ← heq (j + 1) (by omega)]; exact h.hlll j hj
  htrim := by rw [← heq (s - 1) (by have := h.hs_lo; omega)]; exact h.htrim
  hp0 := by
    have hsum : ∑ j ∈ Finset.Ico 1 β₁, d₂ j = ∑ j ∈ Finset.Ico 1 β₁, d₁ j :=
      Finset.sum_congr rfl fun j hj => (heq j (by have := (Finset.mem_Ico.mp hj).2; have := h.hs_lo; omega)).symm
    rw [hsum]; exact h.hp0
  hpb := by
    have hstop : min pbCap s ≤ s := Nat.min_le_right _ _
    have hsum : ∑ j ∈ Finset.Ico β₁ (min pbCap s), d₂ j = ∑ j ∈ Finset.Ico β₁ (min pbCap s), d₁ j :=
      Finset.sum_congr rfl fun j hj => (heq j (by have := (Finset.mem_Ico.mp hj).2; omega)).symm
    have hcut : d₂ (β₁ - 1) = d₁ (β₁ - 1) := (heq (β₁ - 1) (by have := h.hs_lo; omega)).symm
    dsimp only [] at *; rw [hsum, hcut]; exact h.hpb
  hdual := fun i hi2 his => by
    have hsum : ∑ j ∈ Finset.Ico (if i ≤ β₁ then 1 else β₁) i, d₂ j =
        ∑ j ∈ Finset.Ico (if i ≤ β₁ then 1 else β₁) i, d₁ j :=
      Finset.sum_congr rfl fun j hj => (heq j (by have := (Finset.mem_Ico.mp hj).2; omega)).symm
    dsimp only [] at *; rw [hsum, ← heq i his]; exact h.hdual i hi2 his

theorem SlideDualProfileCap.toSlideDualProfile {s β₁ pbCap slackNat : Nat} {d : Nat → ℝ}
    (h : SlideDualProfileCap s β₁ pbCap slackNat d) (hmin : min pbCap s = min (2 * β₁ - 1) s) :
    SlideDualProfile s β₁ slackNat d where
  hβ := h.hβ
  hβ96 := h.hβ96
  hs_lo := h.hs_lo
  hs_hi := h.hs_hi
  hd0 := h.hd0
  hlll := h.hlll
  htrim := h.htrim
  hp0 := h.hp0
  hpb := by have hpb := h.hpb; dsimp only [] at hpb ⊢; rwa [← hmin]
  hdual := h.hdual

theorem slideDualProfileCap_of_clean_lattice {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (base s β₁ pbCap : Nat) (hβ : 2 ≤ β₁) (hβ96 : β₁ ≤ 96) (hpb_lo : β₁ < pbCap) (hpb_hi : pbCap ≤ 2 * β₁ - 1)
    (hs_lo : β₁ < s) (hs_hi : s ≤ 2 * β₁) (hstop : base + s ≤ k)
    (hP0 : PrimalClean99 B base (base + β₁))
    (hPb : PrimalClean99 B (base + (β₁ - 1)) (base + min pbCap s))
    (hDual : ∀ i, 2 ≤ i → (hi : i < s) →
      DualClean99 B (base + if i ≤ β₁ then 1 else β₁) (base + i + 1) (by omega))
    (hCutLov : ((37 : ℝ) / 50) * gsoNormR B (base + (β₁ - 1)) ≤ gsoNormR B (base + β₁))
    (hTrim : gsoNormR B (base + (s - 1)) ≤ gsoNormR B base) :
    let gsRatio : Nat → ℝ := fun u => gsoNormR B (base + u) / gsoNormR B base
    SlideDualProfileCap s β₁ pbCap 168621 (fun u => Real.log (gsRatio u)) := by
  intro gsRatio
  have hc0 : 0 < gsoNormR B base := gsoNormR_pos B hind (by omega)
  have hgs_pos : ∀ u < s, 0 < gsRatio u := fun u hu => div_pos (gsoNormR_pos B hind (by omega)) hc0
  refine ⟨hβ, hβ96, hpb_lo, hpb_hi, hs_lo, hs_hi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [gsRatio]; rw [Nat.add_zero, div_self hc0.ne', Real.log_one]
  · intro j hj
    have hlll_pair : ((37 : ℝ) / 50) * gsoNormR B (base + j) ≤ gsoNormR B (base + (j + 1)) := by
      by_cases hj0 : j = 0
      · subst hj0; simpa only [Nat.add_zero] using primalClean99_lll_first B hind base (base + β₁) (by omega) (by omega) hP0
      · by_cases hcut : j = β₁ - 1
        · rw [hcut, show β₁ - 1 + 1 = β₁ by omega]; exact hCutLov
        · have hcl := hDual (j + 1) (by omega) (by omega)
          have hlen2 : 2 ≤ (base + (j + 1) + 1) - (base + if j + 1 ≤ β₁ then 1 else β₁) := by split_ifs <;> omega
          have hlll := dualClean99_lll_last B hind _ _ hlen2 (by omega) hcl
          rwa [show base + (j + 1) + 1 - 2 = base + j by omega, show base + (j + 1) + 1 - 1 = base + (j + 1) by omega] at hlll
    have h1 := hgs_pos j (by omega); have h2 := hgs_pos (j + 1) (by omega)
    have hdiv : gsRatio j / gsRatio (j + 1) ≤ (50 : ℝ) / 37 := by
      rw [div_le_iff₀ h2]; dsimp only [gsRatio]
      have hdiv_c := div_le_div_of_nonneg_right hlll_pair hc0.le
      linarith [show ((37 : ℝ) / 50) * gsoNormR B (base + j) / gsoNormR B base =
        ((37 : ℝ) / 50) * (gsoNormR B (base + j) / gsoNormR B base) by ring]
    have hlog := Real.log_le_log (div_pos h1 h2) hdiv
    rw [Real.log_div h1.ne' h2.ne'] at hlog
    exact hlog.trans log_50_div_37_le
  · exact Real.log_nonpos (hgs_pos (s - 1) (by omega)).le ((div_le_one hc0).mpr hTrim)
  · have h := log_primal_of_clean99 B hind (base := base) (i := 0) (stop := β₁)
      (by omega) (by omega) hβ hβ96 (by simpa only [Nat.add_zero] using hP0) hc0
      (fun u => Real.log (gsRatio u)) (fun _ _ => rfl)
    have hd0 : Real.log (gsRatio 0) = 0 := by dsimp only [gsRatio]; rw [Nat.add_zero, div_self hc0.ne', Real.log_one]
    simpa only [Nat.sub_zero, hd0, mul_zero, zero_sub] using h
  · have h := log_primal_of_clean99 B hind (base := base) (i := β₁ - 1) (stop := min pbCap s)
      (by omega) (by omega) (by omega) (by omega) hPb hc0
      (fun u => Real.log (gsRatio u)) (fun _ _ => rfl)
    simpa only [show β₁ - 1 + 1 = β₁ by omega] using h
  · intro i hi2 his
    have hL2 : 2 ≤ i + 1 - (if i ≤ β₁ then 1 else β₁) := by split_ifs <;> omega
    have hL96 : i + 1 - (if i ≤ β₁ then 1 else β₁) ≤ 96 := by split_ifs <;> omega
    exact log_dual_of_clean99 B hind (base := base) (start := if i ≤ β₁ then 1 else β₁) (i := i)
      (by omega) (by split_ifs <;> omega) hL2 hL96 (hDual i hi2 his) hc0
      (fun u => Real.log (gsRatio u)) (fun _ _ => rfl)

theorem slideDualProfileCap_of_clean_dualSlide_lattice {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (base s β₁ pbCap : Nat) (hβ : 2 ≤ β₁) (hβ96 : β₁ ≤ 96) (hpb_lo : β₁ < pbCap) (hpb_hi : pbCap ≤ 2 * β₁ - 1)
    (hs_lo : β₁ < s) (hs_hi : s ≤ 2 * β₁) (hstop : base + s ≤ k)
    (hD0 : DualClean99 B (base + (s - β₁)) (base + s) hstop)
    (hDb : DualClean99 B (base + (s - min pbCap s)) (base + (s - β₁) + 1) (by omega))
    (hPrimal : ∀ u, 2 ≤ u → u < s →
      PrimalClean99 B (base + (s - 1 - u)) (base + (s - (if u ≤ β₁ then 1 else β₁))))
    (hCutLov : ((37 : ℝ) / 50) * gsoNormR B (base + (s - β₁ - 1)) ≤ gsoNormR B (base + (s - β₁)))
    (hTrim : gsoNormR B (base + (s - 1)) ≤ gsoNormR B base) :
    let dualGsRatio : Nat → ℝ := fun u => gsoNormR B (base + (s - 1)) / gsoNormR B (base + (s - 1 - u))
    SlideDualProfileCap s β₁ pbCap 168621 (fun u => Real.log (dualGsRatio u)) := by
  intro dualGsRatio
  have hcLast : 0 < gsoNormR B (base + (s - 1)) := gsoNormR_pos B hind (by omega)
  let dFwd : Nat → ℝ := fun r => Real.log (gsoNormR B (base + r) / gsoNormR B (base + (s - 1)))
  have hd_rev : ∀ u < s, Real.log (dualGsRatio u) = -dFwd (s - 1 - u) := fun u hu => by
    have hpos_u : 0 < gsoNormR B (base + (s - 1 - u)) := gsoNormR_pos B hind (by omega)
    dsimp only [dualGsRatio, dFwd]
    rw [Real.log_div hcLast.ne' hpos_u.ne', Real.log_div hpos_u.ne' hcLast.ne']; ring
  refine ⟨hβ, hβ96, hpb_lo, hpb_hi, hs_lo, hs_hi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [dualGsRatio]; rw [Nat.sub_zero, div_self hcLast.ne', Real.log_one]
  · intro j hj
    rw [hd_rev j (by omega), hd_rev (j + 1) (by omega)]
    let p := s - 2 - j
    have hp1 : p + 1 = s - 1 - j := by dsimp [p]; omega
    rw [show s - 1 - (j + 1) = p by dsimp [p]; omega, ← hp1]
    have hlll_p : ((37 : ℝ) / 50) * gsoNormR B (base + p) ≤ gsoNormR B (base + (p + 1)) := by
      by_cases hj0 : j = 0
      · have hlll := dualClean99_lll_last B hind (base + (s - β₁)) (base + s) (by omega) hstop hD0
        rwa [show base + s - 2 = base + p by dsimp [p]; omega, show base + s - 1 = base + (p + 1) by dsimp [p]; omega] at hlll
      · by_cases hcut : j = β₁ - 1
        · rwa [show base + (s - β₁ - 1) = base + p by dsimp [p]; omega, show base + (s - β₁) = base + (p + 1) by dsimp [p]; omega] at hCutLov
        · have hcl := hPrimal (j + 1) (by omega) (by omega)
          have hlen2 : 2 ≤ (base + (s - if j + 1 ≤ β₁ then 1 else β₁)) - (base + (s - 1 - (j + 1))) := by split_ifs <;> omega
          have hlll := primalClean99_lll_first B hind _ _ hlen2 (by omega) hcl
          rwa [show base + (s - 1 - (j + 1)) = base + p by dsimp [p]; omega, show base + p + 1 = base + (p + 1) by omega] at hlll
    have hp_pos : 0 < gsoNormR B (base + p) := gsoNormR_pos B hind (by omega)
    have hp1_pos : 0 < gsoNormR B (base + (p + 1)) := gsoNormR_pos B hind (by omega)
    dsimp only [dFwd]
    rw [Real.log_div hp_pos.ne' hcLast.ne', Real.log_div hp1_pos.ne' hcLast.ne']
    have hdiv : gsoNormR B (base + p) / gsoNormR B (base + (p + 1)) ≤ 50 / 37 := by rw [div_le_iff₀ hp1_pos]; linarith
    have hlog := Real.log_le_log (div_pos hp_pos hp1_pos) hdiv
    rw [Real.log_div hp_pos.ne' hp1_pos.ne'] at hlog
    linarith [hlog.trans log_50_div_37_le]
  · dsimp only [dualGsRatio]; rw [Nat.sub_self, Nat.add_zero]
    have h0_pos : 0 < gsoNormR B base := gsoNormR_pos B hind (by omega)
    exact Real.log_nonpos (div_pos hcLast h0_pos).le ((div_le_one h0_pos).mpr hTrim)
  · have hD0' : DualClean99 B (base + (s - β₁)) (base + (s - 1) + 1) (by omega) := dualClean99_congr rfl (by omega) hD0
    have hlogD := log_dual_of_clean99 B hind (base := base) (start := s - β₁) (i := s - 1)
      (by omega) (by omega) (by omega) (by omega) hD0' hcLast dFwd (fun _ _ => rfl)
    have hL_eq : s - 1 + 1 - (s - β₁) = β₁ := by omega
    dsimp only [] at hlogD; rw [hL_eq] at hlogD
    have hd_last0 : dFwd (s - 1) = 0 := by dsimp only [dFwd]; rw [div_self hcLast.ne', Real.log_one]
    rw [hd_last0, mul_zero, sub_zero] at hlogD
    have hsum_eq : -(∑ j ∈ Finset.Ico 1 β₁, Real.log (dualGsRatio j)) = ∑ r ∈ Finset.Ico (s - β₁) (s - 1), dFwd r := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ => s - 1 - j)
        (fun j hj => by simp only [Finset.mem_Ico] at hj ⊢; omega)
        (fun x hx y hy h => by simp only [Finset.mem_Ico] at hx hy; omega)
        (fun r hr => ⟨s - 1 - r, by simp only [Finset.mem_Ico] at hr ⊢; omega, by simp only [Finset.mem_Ico] at hr; omega⟩)
        (fun j hj => by rw [hd_rev j (by have := (Finset.mem_Ico.mp hj).2; omega), neg_neg])
    rwa [hsum_eq]
  · dsimp only []
    let stop := min pbCap s
    let Lb := stop - (β₁ - 1)
    have hlogD := log_dual_of_clean99 B hind (base := base) (start := s - stop) (i := s - β₁)
      (by omega) (by dsimp [stop]; omega) (by dsimp [stop]; omega) (by dsimp [stop]; omega) hDb hcLast dFwd (fun _ _ => rfl)
    have hL_eq : s - β₁ + 1 - (s - stop) = Lb := by dsimp [Lb, stop]; omega
    dsimp only [] at hlogD; rw [hL_eq] at hlogD
    have hd_cut : Real.log (dualGsRatio (β₁ - 1)) = -dFwd (s - β₁) := by
      rw [hd_rev (β₁ - 1) (by omega), show s - 1 - (β₁ - 1) = s - β₁ by omega]
    have hsum_eq : (∑ j ∈ Finset.Ico β₁ stop, Real.log (dualGsRatio j)) = -(∑ r ∈ Finset.Ico (s - stop) (s - β₁), dFwd r) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ => s - 1 - j)
        (fun j hj => by simp only [Finset.mem_Ico] at hj ⊢; dsimp [stop] at hj ⊢; omega)
        (fun x hx y hy h => by simp only [Finset.mem_Ico] at hx hy; dsimp [stop] at hx hy; omega)
        (fun r hr => ⟨s - 1 - r, by simp only [Finset.mem_Ico] at hr ⊢; dsimp [stop] at hr ⊢; omega, by simp only [Finset.mem_Ico] at hr; omega⟩)
        (fun j hj => by rw [hd_rev j (by have := (Finset.mem_Ico.mp hj).2; dsimp [stop] at this; omega)])
    change ((Lb - 1 : Nat) : ℝ) * Real.log (dualGsRatio (β₁ - 1)) - ∑ j ∈ Finset.Ico β₁ stop, Real.log (dualGsRatio j) ≤
      ((Lb * (lnGbCENat96 Lb + 168621) : Nat) : ℝ) / 16777216
    rw [hd_cut, hsum_eq]; linarith
  · intro u hu2 hus
    dsimp only []
    let start := if u ≤ β₁ then 1 else β₁
    let L := u + 1 - start
    have hlogP := log_primal_of_clean99 B hind (base := base) (i := s - 1 - u) (stop := s - start)
      (by omega) (by dsimp [start]; split_ifs <;> omega) (by dsimp [start]; split_ifs <;> omega)
      (by dsimp [start]; split_ifs <;> omega) (hPrimal u hu2 hus) hcLast dFwd (fun _ _ => rfl)
    have hL_eq : s - start - (s - 1 - u) = L := by dsimp [L, start]; split_ifs <;> omega
    dsimp only [] at hlogP; rw [hL_eq] at hlogP
    have hdu : Real.log (dualGsRatio u) = -dFwd (s - 1 - u) := hd_rev u hus
    have hsum_eq : (∑ j ∈ Finset.Ico start u, Real.log (dualGsRatio j)) =
        -(∑ r ∈ Finset.Ico (s - 1 - u + 1) (s - start), dFwd r) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ => s - 1 - j)
        (fun j hj => by simp only [Finset.mem_Ico] at hj ⊢; dsimp [start] at hj ⊢; split_ifs at hj ⊢ <;> omega)
        (fun x hx y hy h => by simp only [Finset.mem_Ico] at hx hy; omega)
        (fun r hr => ⟨s - 1 - r, by simp only [Finset.mem_Ico] at hr ⊢; dsimp [start] at hr ⊢; split_ifs at hr ⊢ <;> omega, by simp only [Finset.mem_Ico] at hr; omega⟩)
        (fun j hj => by rw [hd_rev j (by have := (Finset.mem_Ico.mp hj).2; omega)])
    change (∑ j ∈ Finset.Ico start u, Real.log (dualGsRatio j)) - ((L - 1 : Nat) : ℝ) * Real.log (dualGsRatio u) ≤
      ((L * (lnGbCENat96 L + 168621) : Nat) : ℝ) / 16777216
    rw [hdu, hsum_eq]; linarith

end HermiteSVP.Bkz.SlideDualBridge
