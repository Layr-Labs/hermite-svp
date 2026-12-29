import Submission.EllipsoidBound
import Submission.BKZSymmetric

/-! A symmetric, order-independent upper bound on the reference verifier's
*integer-rounded* cycle recurrence. Unlike the preceding numerical model,
this bound uses the exact fpEllipCoeff definition including every ceiling.
A modest overestimate uses n*M at all coefficient degrees. -/
namespace HermiteSVP.Gen
open HermiteSVP.BKZ
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096

def bkWeightN : Nat → Nat
  | 0 => 1
  | m+1 => bkWeightN m * (2 * wallisNum m)
def bkWeightD : Nat → Nat
  | 0 => 1
  | m+1 => bkWeightD m * wallisDen m
noncomputable def bkWeight (m : Nat) : ℝ := (bkWeightN m : ℝ) / bkWeightD m

theorem bkWeightD_pos (m : Nat) : 0 < bkWeightD m := by
  induction m with
  | zero => decide
  | succ m ih => exact Nat.mul_pos ih (wallisDen_pos m)

theorem bkWeight_succ (m : Nat) : bkWeight (m+1) =
    (2 * (wallisNum m : ℝ) / wallisDen m) * bkWeight m := by
  unfold bkWeight
  rw [bkWeightN, bkWeightD]
  push_cast
  ring

theorem bkWeight_zero : bkWeight 0 = 1 := by norm_num [bkWeight,bkWeightN,bkWeightD]
theorem bkWeight_one : bkWeight 1 = 2 := by norm_num [bkWeight,bkWeightN,bkWeightD,wallisNum,wallisDen]

theorem bkWeight_nonneg (m : Nat) : 0 ≤ bkWeight m := by unfold bkWeight; positivity

theorem bkWeight_lower_check :
    ∀ m ∈ Finset.range 33, bkWeightD m ≤ 250000 * bkWeightN m := by decide

theorem bkWeight_lower {m : Nat} (hm : m ≤ 32) : (1/250000 : ℝ) ≤ bkWeight m := by
  have h := bkWeight_lower_check m (Finset.mem_range.mpr (by omega))
  unfold bkWeight
  rw [le_div_iff₀ (by exact_mod_cast bkWeightD_pos m)]
  have hh : (bkWeightD m : ℝ) ≤ 250000 * bkWeightN m := by exact_mod_cast h
  linarith

noncomputable def bkAxes (A : Nat → Nat) : Nat → List ℝ
  | 0 => []
  | n+1 => (A n : ℝ)/1000 :: bkAxes A n

theorem bkAxes_length (A : Nat → Nat) (n : Nat) : (bkAxes A n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bkAxes, ih]

theorem bkAxes_ge_one (A : Nat → Nat) (n : Nat) (h : ∀ r < n, 1000 ≤ A r) :
    ∀ a ∈ bkAxes A n, 1 ≤ a := by
  induction n with
  | zero => simp [bkAxes]
  | succ n ih =>
    intro a ha
    rw [bkAxes, List.mem_cons] at ha
    rcases ha with rfl|ha
    · have hA : (1000 : ℝ) ≤ A n := by exact_mod_cast h n (by omega)
      linarith
    · exact ih (fun r hr => h r (by omega)) a ha

theorem eSym_ge_one (xs : List ℝ) (h : ∀ a ∈ xs, 1 ≤ a) (m : Nat)
    (hm : m ≤ xs.length) : 1 ≤ eSym xs m := by
  induction xs generalizing m with
  | nil =>
    have hzero : m = 0 := by simpa using hm
    simp [hzero,eSym]
  | cons a xs ih =>
    cases m with
    | zero => simp [eSym]
    | succ m =>
      have htail : ∀ b ∈ xs, 1 ≤ b := fun b hb => h b (by simp [hb])
      have ha := h a (by simp)
      have hs := ih htail m (by simpa using hm)
      have h1 : (1 : ℝ) ≤ a * eSym xs m := by
        simpa using mul_le_mul ha hs (by norm_num : (0 : ℝ) ≤ 1) (by linarith)
      have h2 := eSym_nonneg xs (fun a ha => (by linarith [htail a ha])) (m+1)
      simp only [eSym]; linarith

noncomputable def bkE (A : Nat → Nat) (n m : Nat) : ℝ := bkWeight m * eSym (bkAxes A n) m

theorem bkE_zero (A : Nat → Nat) (n : Nat) : bkE A n 0 = 1 := by simp [bkE,bkWeight_zero,eSym_zero]

theorem bkE_step (A : Nat → Nat) (n m : Nat) : bkE A (n+1) (m+1) =
    bkE A n (m+1) + (2*(A n : ℝ)/1000 * ((wallisNum m : ℝ)/wallisDen m)) * bkE A n m := by
  simp only [bkE,bkAxes,eSym]
  rw [show bkWeight (m+1) * (eSym (bkAxes A n) (m+1) + (A n : ℝ)/1000 * eSym (bkAxes A n) m) =
    bkWeight (m+1) * eSym (bkAxes A n) (m+1) +
    bkWeight (m+1) * ((A n : ℝ)/1000 * eSym (bkAxes A n) m) by ring, bkWeight_succ m]
  ring

theorem bkE_nonneg (A : Nat → Nat) (n m : Nat) :
    0 ≤ bkE A n m := by
  have h : ∀ a ∈ bkAxes A n, 0 ≤ a := by
    induction n with
    | zero => simp [bkAxes]
    | succ n ih =>
      intro a ha
      rw [bkAxes,List.mem_cons] at ha
      rcases ha with rfl|h
      · positivity
      · exact ih a h
  exact mul_nonneg (bkWeight_nonneg m) (eSym_nonneg _ h m)

theorem bkE_lower (A : Nat → Nat) (n m : Nat) (hm : m ≤ n) (hn : n ≤ 32)
    (hA : ∀ r < n, 1000 ≤ A r) : (1/250000 : ℝ) ≤ bkE A n m := by
  unfold bkE
  have h1 := bkWeight_lower (hm.trans hn)
  have h2 := eSym_ge_one _ (bkAxes_ge_one A n hA) m (by simpa [bkAxes_length] using hm)
  calc (1/250000 : ℝ) = (1/250000 : ℝ) * 1 := by ring
    _ ≤ _ := mul_le_mul h1 h2 (by norm_num) (bkWeight_nonneg m)

theorem bkCdiv_upper (a d : Nat) (hd : 0 < d) :
    (natCdiv a d : ℝ) ≤ (a : ℝ)/d + 1 := by
  have h := Nat.div_mul_le_self (a+d-1) d
  have h' : natCdiv a d * d ≤ a+d := by
    unfold natCdiv; omega
  have hR : (natCdiv a d : ℝ) * d ≤ (a : ℝ) + d := by exact_mod_cast h'
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [show (a : ℝ) / d + 1 = ((a : ℝ)+d)/d by field_simp, le_div_iff₀ hdR]
  exact hR

def bkCostM (fresh tryLeaf tryInt tryFail tailUp : Nat) :=
    fresh + tailUp + 5 * max tryLeaf tryFail + tryInt + max tryLeaf tryFail + 500000

/-- The uniform n*M factor is intentionally conservative, but the
elementary symmetric polynomial depends only on the axis multiset.
This theorem is on exactly the rounded coefficients used by the verifier. -/
theorem bkz_coeff_sym_bound (A : Nat → Nat) (fresh tryLeaf tryInt tryFail tailUp : Nat)
    (n : Nat) (hn : 1 ≤ n) (hn24 : n ≤ 32) (hA : ∀ r < n, 1000 ≤ A r)
    (m : Nat) (hm : m ≤ n) :
    (fpEllipCoeff A fresh tryLeaf tryInt tryFail tailUp (n-1) m : ℝ) ≤
      (n : ℝ) * bkCostM fresh tryLeaf tryInt tryFail tailUp * bkE A n m := by
  let M := bkCostM fresh tryLeaf tryInt tryFail tailUp
  let B := max tryLeaf tryFail
  have hLeaf : (tryLeaf : ℝ) ≤ B := by exact_mod_cast le_max_left tryLeaf tryFail
  have hFail : (tryFail : ℝ) ≤ B := by exact_mod_cast le_max_right tryLeaf tryFail
  have hM : (fresh : ℝ) + tailUp + 5*B + tryInt + B + 500000 = M := by
    dsimp [M,bkCostM,B]; push_cast; ring
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hM2000 : (500000 : ℝ) ≤ M := by linarith
  change _ ≤ (n : ℝ) * M * bkE A n m
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n = 0
    · subst n
      have hm' : m = 0 ∨ m = 1 := by omega
      rcases hm' with rfl|rfl
      · norm_num [fpEllipCoeff,bkE_zero]; linarith
      · have hb := bkCdiv_upper (2*A 0*tryLeaf) 1000 (by decide)
        have haxis : (1 : ℝ) ≤ (A 0 : ℝ)/1000 := by
          have ha : (1000 : ℝ) ≤ A 0 := by exact_mod_cast hA 0 (by omega)
          linarith
        have hM' : (tryLeaf : ℝ) + 1 ≤ M := by linarith
        have hmul := mul_le_mul_of_nonneg_right hM' (show (0 : ℝ) ≤ 2*(A 0 : ℝ)/1000 by positivity)
        simp only [Nat.succ_sub_one, fpEllipCoeff, bkE,bkAxes,bkWeight_one,eSym,Nat.cast_one,one_mul,zero_add,mul_one]
        push_cast at hb
        nlinarith
    · have hn1 : 1 ≤ n := by omega
      have hn' : n ≤ 32 := by omega
      have hA' : ∀ r < n, 1000 ≤ A r := fun r hr => hA r (by omega)
      have hpred : n - 1 + 1 = n := by omega
      have hcast : ((n+1 : Nat) : ℝ) = (n : ℝ)+1 := by push_cast; ring
      have hlow := bkE_lower A (n+1) m hm hn24 hA
      have hslack : (2 : ℝ) ≤ (M : ℝ) * bkE A (n+1) m := by
        have hh := mul_le_mul hM2000 hlow (by norm_num : (0 : ℝ) ≤ 1/250000) hM0
        norm_num at hh; exact hh
      have hC (t : Nat) (ht : t ≤ n) :
          (fpEllipCoeff A fresh tryLeaf tryInt tryFail tailUp (n-1) t : ℝ) ≤
            (n : ℝ) * M * bkE A n t := ih hn1 hn' hA' t ht
      cases m with
      | zero =>
        have hc := hC 0 (by omega)
        rw [bkE_zero] at hc ⊢
        conv_lhs => rw [Nat.succ_sub_one, ← hpred, fpEllipCoeff]
        simp only [if_pos rfl, Nat.not_succ_le_zero, false_and, if_false, add_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_one]
        rw [if_pos (by omega : 0 < n-1+2)]
        norm_num
        push_cast
        linarith
      | succ m =>
        have he := bkE_step A n m
        have hW : (0 : ℝ) ≤ 2*(A n : ℝ)/1000 * ((wallisNum m : ℝ)/wallisDen m) := by positivity
        have hcPrev := hC m (by omega)
        have hc0 : (if m+1 < n-1+2 then fpEllipCoeff A fresh tryLeaf tryInt tryFail tailUp (n-1) (m+1) else 0 : Nat) ≤
            fpEllipCoeff A fresh tryLeaf tryInt tryFail tailUp (n-1) (m+1) := by split <;> omega
        have ht0 : ((if m+1 < n-1+2 then fpEllipCoeff A fresh tryLeaf tryInt tryFail tailUp (n-1) (m+1) else 0 : Nat) : ℝ) ≤
            (n : ℝ)*M*bkE A n (m+1) := by
          by_cases hts : m+1 < n-1+2
          · rw [if_pos hts]; exact hC _ (by omega)
          · rw [if_neg hts]; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hM0) (bkE_nonneg _ _ _)
        have hmul := mul_le_mul_of_nonneg_left hcPrev hW
        conv_lhs => rw [Nat.succ_sub_one, ← hpred, fpEllipCoeff]
        simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, Nat.le_add_left, true_and, add_zero]
        rw [if_pos (by omega : m < n-1+2)]
        simp only [hpred]
        push_cast
        push_cast at ht0
        rw [he]
        by_cases hm0 : m = 0
        · subst m
          have hb1 := bkCdiv_upper (2*A n*tryFail) 1000 (by decide)
          have hb2 := bkCdiv_upper (2*A n*wallisNum 0*(fpEllipCoeff A fresh tryLeaf tryInt tryFail tailUp (n-1) 0 + tryInt)) (1000*wallisDen 0) (Nat.mul_pos (by decide) (wallisDen_pos 0))
          simp only [wallisNum,wallisDen,bkE_zero] at hb2 hmul he hcPrev
          simp only [if_true, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, wallisNum,wallisDen]
          push_cast at hb1 hb2
          have hB : (tryFail : ℝ) + tryInt + 1000 ≤ M := by linarith
          have hpart : (2*(A n : ℝ)/1000)*(tryFail + tryInt + 1000) ≤ (2*(A n : ℝ)/1000)*M :=
            mul_le_mul_of_nonneg_left hB (by positivity)
          have ha : (1 : ℝ) ≤ (A n : ℝ)/1000 := by
            have hh : (1000 : ℝ) ≤ A n := by exact_mod_cast hA n (by omega)
            linarith
          have hnE := bkE_nonneg A n 1
          have he0 : (0 : ℝ) ≤ M * bkE A n 1 := mul_nonneg hM0 hnE
          norm_num [bkE_zero] at hb1 hb2 hmul ht0 he0 ⊢
          nlinarith only [hb1,hb2,hmul,ht0,he0,hpart,ha]
        · have hb := bkCdiv_upper (2*A n*wallisNum m*fpEllipCoeff A fresh tryLeaf tryInt tryFail tailUp (n-1) m) (1000*wallisDen m) (Nat.mul_pos (by decide) (wallisDen_pos m))
          have hm1 : ¬ m+1 = 1 := by omega
          simp only [hm0, hm1, if_false, add_zero, Nat.cast_zero, zero_add]
          push_cast at hb
          -- rewrite the ceiling's linear term to the weighted old coefficient
          have hb' : (natCdiv (2*A n*wallisNum m*fpEllipCoeff A fresh tryLeaf tryInt tryFail tailUp (n-1) m) (1000*wallisDen m) : ℝ) ≤
              (2*(A n : ℝ)/1000 * ((wallisNum m : ℝ)/wallisDen m)) *
                (fpEllipCoeff A fresh tryLeaf tryInt tryFail tailUp (n-1) m : ℝ) + 1 := by
            convert hb using 1 <;> field_simp <;> ring
          have hslack' : (2 : ℝ) ≤ M * (bkE A n (m+1) + (2*(A n : ℝ)/1000 * ((wallisNum m : ℝ)/wallisDen m))*bkE A n m) := by rwa [he] at hslack
          nlinarith [ht0, hmul, hb', hslack']

/-- The order-independent total bound on the actual verifier polynomial. -/
theorem bkz_total_sym_bound (A : Nat → Nat) (fresh tryLeaf tryInt tryFail tailUp : Nat)
    (n : Nat) (hn : 1 ≤ n) (hn24 : n ≤ 32) (hA : ∀ r < n, 1000 ≤ A r) :
    (fpEllipTotal A fresh tryLeaf tryInt tryFail tailUp (n-1) : ℝ) ≤
      (n : ℝ) * bkCostM fresh tryLeaf tryInt tryFail tailUp * ∑ m ∈ Finset.range (n+1), bkE A n m := by
  unfold fpEllipTotal
  rw [show n-1+2 = n+1 by omega, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun m hm =>
    bkz_coeff_sym_bound A fresh tryLeaf tryInt tryFail tailUp n hn hn24 hA m (by have := Finset.mem_range.mp hm; omega)

#print axioms bkz_total_sym_bound
#print axioms bkz_coeff_sym_bound
end HermiteSVP.Gen
