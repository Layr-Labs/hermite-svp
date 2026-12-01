import TuringCandidate.ProgSpec
import TuringCandidate.ReadInput

/-!
# Writing the output: `writeOutput`

`writeOutput` emits, for each coordinate of the table entry at `bp`, its canonical signed
encoding. The two inner loops are named (`unaryLoop`, `bitsLoop`) and specified by induction on
the magnitude being written.
-/

namespace HermiteSVP.Candidate

open Stmt HermiteSVP

/-! ## Binary digits -/

/-- The number of binary digits is `Nat.size`. -/
theorem digits_two_length (k : ℕ) : (Nat.digits 2 k).length = Nat.size k := by
  rw [Nat.digits_two_eq_bits, List.length_map, Nat.size_eq_bits_len]

theorem digits_two_length_le {k X : ℕ} (h : k ≤ X) : (Nat.digits 2 k).length ≤ Nat.size X := by
  rw [digits_two_length]; exact Nat.size_le_size h

/-! ## The loops of `writeOutput` -/

/-- One `one` symbol per binary digit of `y`. -/
def unaryLoop : Stmt := .while (.nz R.y) (.out R.one ;; .half R.y R.y)

/-- The binary digits of `y`, least significant first. -/
def bitsLoop : Stmt :=
  .while (.nz R.y)
    (.half R.h R.y ;; .sub R.d R.y R.h ;; .sub R.d R.d R.h ;; .out R.d ;; .assign R.y R.h)

/-- The body of the coordinate loop of `writeOutput`. -/
def writeCoord : Stmt :=
  .get R.v R.tab R.p ;;
  .ite (.neg R.v) (.out R.one ;; negate R.v) (.out R.zero) ;;
  .assign R.y R.v ;; unaryLoop ;;
  .out R.zero ;;
  .assign R.y R.v ;;
  bitsLoop ;;
  .add R.p R.p R.two

theorem writeOutput_eq : writeOutput = (.assign R.p R.bp ;; forN writeCoord) := rfl

theorem unaryLoop_spec (m : ℕ) (s : LState) (hy : s.get R.y = m) (h1 : s.get R.one = 1) :
    Run unaryLoop s (fun s' t =>
      s'.out = s.out ++ List.replicate (Nat.digits 2 m).length true ∧
      FrameMem [R.y] s s' ∧ s'.inp = s.inp ∧ t = 8 * (Nat.digits 2 m).length + 3) := by
  induction m using Nat.strong_induction_on generalizing s with
  | _ m ih =>
    unfold unaryLoop
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Run.while_done (by simpa using hy)]
      simp
    · rw [Run.while_step (by simp [hy]; omega)]
      simp only [hoare, h1, hy]
      have hdiv : ((m : ℤ) / 2) = ((m / 2 : ℕ) : ℤ) := by norm_cast
      refine (ih (m / 2) (Nat.div_lt_self hm (by norm_num)) _
        (by simp only [hoare]; exact hdiv) (by simp only [hoare]; exact h1)).mono ?_
      rintro s' t ⟨ho, hfr, hi, ht⟩
      simp only [hoare] at ho hfr hi
      rw [Nat.digits_def' (by norm_num) hm]
      refine ⟨?_, hfr, hi, ?_⟩
      · rw [ho, List.length_cons, List.replicate_succ]
        simp
      · rw [ht, List.length_cons]; ring

theorem bitsLoop_spec (m : ℕ) (s : LState) (hy : s.get R.y = m) :
    Run bitsLoop s (fun s' t =>
      s'.out = s.out ++ (Nat.digits 2 m).map (fun d => decide (d ≠ 0)) ∧
      FrameMem [R.h, R.d, R.y] s s' ∧ s'.inp = s.inp ∧ t = 16 * (Nat.digits 2 m).length + 3) := by
  induction m using Nat.strong_induction_on generalizing s with
  | _ m ih =>
    unfold bitsLoop
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Run.while_done (by simpa using hy)]
      simp
    · rw [Run.while_step (by simp [hy]; omega)]
      simp only [hoare, hy]
      have hdiv : ((m : ℤ) / 2) = ((m / 2 : ℕ) : ℤ) := by norm_cast
      refine (ih (m / 2) (Nat.div_lt_self hm (by norm_num)) _
        (by simp only [hoare]; exact hdiv)).mono ?_
      rintro s' t ⟨ho, hfr, hi, ht⟩
      simp only [hoare] at ho hfr hi
      rw [Nat.digits_def' (by norm_num) hm]
      refine ⟨?_, hfr, hi, ?_⟩
      · rw [ho, List.map_cons]
        have hb : decide (¬ ((m : ℤ) - (m : ℤ) / 2 - (m : ℤ) / 2 = 0)) = decide (m % 2 ≠ 0) := by
          congr 1
          apply propext
          omega
        simp [hb]
      · rw [ht, List.length_cons]; ring

/-- One coordinate: the canonical encoding of the integer at `tab[p]`, and `p` advances by 2. -/
theorem writeCoord_spec (s : LState) (hz : s.get R.zero = 0) (h1 : s.get R.one = 1)
    (h2 : s.get R.two = 2) (v : ℤ) (hv : s.mem R.tab (s.get R.p) = v) :
    Run writeCoord s (fun s' t =>
      s'.out = s.out ++ (encodeInt v).map symBool ∧ s'.get R.p = s.get R.p + 2 ∧
      FrameMem [R.v, R.y, R.h, R.d, R.p] s s' ∧ s'.inp = s.inp ∧
      t ≤ 24 * (Nat.digits 2 v.natAbs).length + 26) := by
  unfold writeCoord
  rw [encodeInt_map_symBool, encodeNat_map_symBool]
  simp only [hoare, hv]
  -- join the two branches of the sign test
  refine Run.mono (P := fun s₁ t₁ => s₁.get R.v = v.natAbs ∧ s₁.out = s.out ++ [decide (v < 0)] ∧
    FrameMem [R.v] s s₁ ∧ s₁.inp = s.inp ∧ t₁ ≤ 8) ?_ ?_
  · refine Run.ite_cases (fun hc => ?_) (fun hc => ?_)
    · simp only [hoare, hz, h1] at hc ⊢
      refine ⟨by omega, ?_⟩
      simp [hc]
    · simp only [hoare, hz] at hc ⊢
      refine ⟨by omega, ?_⟩
      simp [hc]
  · rintro s₁ t₁ ⟨hv₁, ho₁, hfr₁, hi₁, ht₁⟩
    have h1₁ : s₁.get R.one = 1 := (hfr₁.get_eq (by decide)).trans h1
    have hz₁ : s₁.get R.zero = 0 := (hfr₁.get_eq (by decide)).trans hz
    have h2₁ : s₁.get R.two = 2 := (hfr₁.get_eq (by decide)).trans h2
    have hp₁ : s₁.get R.p = s.get R.p := hfr₁.get_eq (by decide)
    refine Run.mono (unaryLoop_spec v.natAbs _ (by simp only [hoare]; exact hv₁)
      (by simp only [hoare]; exact h1₁)) ?_
    rintro s₂ t₂ ⟨ho₂, hfr₂, hi₂, ht₂⟩
    simp only [hoare] at ho₂ hfr₂ hi₂
    have hv₂ : s₂.get R.v = v.natAbs := (hfr₂.get_eq (by decide)).trans hv₁
    have hz₂ : s₂.get R.zero = 0 := (hfr₂.get_eq (by decide)).trans hz₁
    refine Run.mono (bitsLoop_spec v.natAbs _ (by simp only [hoare]; exact hv₂)) ?_
    rintro s₃ t₃ ⟨ho₃, hfr₃, hi₃, ht₃⟩
    simp only [hoare] at ho₃ hfr₃ hi₃
    have hfr₁₃ : FrameMem [R.y, R.h, R.d] s₁ s₃ := hfr₂.trans' hfr₃
    have hp₃ : s₃.get R.p = s.get R.p := (hfr₁₃.get_eq (by decide)).trans hp₁
    have h2₃ : s₃.get R.two = 2 := (hfr₁₃.get_eq (by decide)).trans h2₁
    simp only [hoare, hp₃, h2₃]
    refine ⟨?_, hfr₁.trans' hfr₁₃, by rw [hi₃, hi₂, hi₁], by omega⟩
    rw [ho₃, ho₂, ho₁, hz₂]
    simp

/-- `writeOutput` emits the canonical encoding of the vector stored at `bp, bp + 2, …`. -/
theorem writeOutput_spec {n : ℕ} (w : Vec n) (X : ℕ) (hX : ∀ i, (w i).natAbs ≤ X)
    (s : LState) (hc : Consts s n) (htab : ∀ i : Fin n, s.mem R.tab (s.get R.bp + 2 * i) = w i) :
    Run writeOutput s (fun s' t =>
      s'.out = s.out ++ (encodeOutput w).map symBool ∧
      t ≤ n * (24 * Nat.size X + 35) + 9) := by
  obtain ⟨hz, h1, h2, hn⟩ := hc
  rw [writeOutput_eq]
  simp only [hoare]
  refine (forN_rule_uniform _ n
    (fun k s₁ => s₁.out = s.out ++
        ((List.finRange n).take k).flatMap (fun i => (encodeInt (w i)).map symBool) ∧
      s₁.get R.p = s.get R.bp + 2 * k ∧
      FrameMem [R.i, R.x, R.v, R.y, R.h, R.d, R.p] s s₁) (24 * Nat.size X + 26) ?_ _
    (by simp only [hoare]; exact hn) (by simp only [hoare]; exact hz)
    (by simp only [hoare]; exact h1) ?_).mono ?_
  · rintro k s₁ hk ⟨ho₁, hp₁, hfr₁⟩ hi hx hone
    have hz₁ : s₁.get R.zero = 0 := (hfr₁.get_eq (by decide)).trans hz
    have h2₁ : s₁.get R.two = 2 := (hfr₁.get_eq (by decide)).trans h2
    have hv : s₁.mem R.tab (s₁.get R.p) = w ⟨k, hk⟩ := by
      rw [hp₁, hfr₁.mem_eq (by decide)]; exact htab ⟨k, hk⟩
    refine (writeCoord_spec s₁ hz₁ hone h2₁ _ hv).mono ?_
    rintro s₂ t₂ ⟨ho₂, hp₂, hfr₂, -, ht₂⟩
    have hlen := digits_two_length_le (hX ⟨k, hk⟩)
    simp only [hoare]
    refine ⟨⟨?_, ?_, hfr₁.trans' hfr₂⟩, (hfr₂.get_eq (by decide)).trans hi,
      (hfr₂.get_eq (by decide)).trans hx, (hfr₂.get_eq (by decide)).trans hone, ?_⟩
    · rw [ho₂, ho₁, List.take_succ_eq_append_getElem (by simpa using hk), List.flatMap_append,
        List.append_assoc]
      simp
    · rw [hp₂, hp₁]; push_cast; ring
    · have := Nat.mul_le_mul_left 24 hlen
      omega
  · simp only [hoare]
    simp
  · rintro s' t ⟨⟨ho, -, -⟩, -, -, -, ht⟩
    rw [show 24 * Nat.size X + 26 + 9 = 24 * Nat.size X + 35 by ring] at ht
    refine ⟨?_, by omega⟩
    rw [ho, encodeOutput, List.map_flatMap]
    congr 2
    simp

end HermiteSVP.Candidate
