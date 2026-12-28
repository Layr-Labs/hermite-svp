import Submission.BkzMath.ZubrilinaCert

/-! Radix packing for exact interval-polynomial checks. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.Bkz.PackedInterval
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

def evalI : List Int → Int → Int
  | [], _ => 0
  | a :: p, x => a + x * evalI p x

def normI : List Int → Nat
  | [] => 0
  | a :: p => a.natAbs + normI p

private theorem eval_add (p q : List Int) (x : Int) :
    evalI (polyAddI p q) x = evalI p x + evalI q x := by
  induction p generalizing q with
  | nil => simp [polyAddI, evalI]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAddI, evalI]
    | cons b q => simp only [polyAddI, evalI, ih]; ring

private theorem eval_scale (a : Int) (p : List Int) (x : Int) :
    evalI (polyScaleI a p) x = a * evalI p x := by
  induction p with
  | nil => simp [polyScaleI, evalI]
  | cons b p ih =>
    change evalI (a*b :: polyScaleI a p) x = _
    simp only [evalI, ih]; ring

private theorem eval_mul (p q : List Int) (x : Int) :
    evalI (polyMulI p q) x = evalI p x * evalI q x := by
  induction p with
  | nil => simp [polyMulI, evalI]
  | cons a p ih => simp only [polyMulI, eval_add, eval_scale, evalI, ih]; ring

private theorem norm_add (p q : List Int) :
    normI (polyAddI p q) ≤ normI p + normI q := by
  induction p generalizing q with
  | nil => simp [polyAddI, normI]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAddI, normI]
    | cons b q =>
      simp only [polyAddI, normI]
      have h := Int.natAbs_add_le a b
      have hp := ih q
      omega

private theorem norm_scale (a : Int) (p : List Int) :
    normI (polyScaleI a p) = a.natAbs * normI p := by
  induction p with
  | nil => simp [polyScaleI, normI]
  | cons b p ih =>
    change normI (a*b :: polyScaleI a p) = _
    simp only [normI, Int.natAbs_mul, ih, Nat.mul_add]

private theorem norm_mul (p q : List Int) :
    normI (polyMulI p q) ≤ normI p * normI q := by
  induction p with
  | nil => simp [polyMulI, normI]
  | cons a p ih =>
    simp only [polyMulI]
    refine (norm_add _ _).trans ?_
    simp only [norm_scale, normI, Int.natAbs_zero, zero_add, Nat.add_mul]
    exact Nat.add_le_add_left ih _

private theorem len_add (p q : List Int) : (polyAddI p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [polyAddI]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAddI]
    | cons b q => simp [polyAddI, ih]

private theorem len_scale (a : Int) (p : List Int) : (polyScaleI a p).length = p.length := by simp [polyScaleI]

private theorem len_mul_linear (a b : Int) (p : List Int) (hp : p ≠ []) :
    (polyMulI [a,b] p).length = p.length + 1 := by
  have h : 0 < p.length := List.length_pos_iff.mpr hp
  simp only [polyMulI, len_add, len_scale, List.length_cons, List.length_nil]
  omega

private theorem len_pair (lo hi den : Nat) : ∀ p : List Int,
    (polyMobiusIntervalPair lo hi den p).1.length = p.length ∧
    (polyMobiusIntervalPair lo hi den p).2.length = max 1 p.length
  | [] => by simp [polyMobiusIntervalPair]
  | [a] => by simp [polyMobiusIntervalPair]
  | a :: b :: p => by
    have ih := len_pair lo hi den (b :: p)
    let res := polyMobiusIntervalPair lo hi den (b :: p)
    have h1 : res.1 ≠ [] := by intro h; have := ih.1; simp [res] at h; rw [h] at this; simp at this
    have h2 : res.2 ≠ [] := by intro h; have := ih.2; simp [res] at h; rw [h] at this; simp at this
    change (polyAddI (polyScaleI a (polyMulI [(den : Int), (den : Int)] res.2))
      (polyMulI [(lo : Int), (hi : Int)] res.1)).length = _ ∧
      (polyMulI [(den : Int), (den : Int)] res.2).length = _
    rw [len_add, len_scale, len_mul_linear _ _ _ h1, len_mul_linear _ _ _ h2]
    change res.1.length = (b :: p).length ∧ res.2.length = max 1 (b :: p).length at ih
    rw [ih.1, ih.2]
    simp

private theorem norm_pair (lo hi den : Nat) : ∀ p : List Int,
    let M := max (lo + hi) (den + den)
    normI (polyMobiusIntervalPair lo hi den p).1 ≤ normI p * M ^ (p.length - 1) ∧
    normI (polyMobiusIntervalPair lo hi den p).2 ≤ M ^ (p.length - 1)
  | [] => by simp [polyMobiusIntervalPair, normI]
  | [a] => by simp [polyMobiusIntervalPair, normI]
  | a :: b :: p => by
    let M := max (lo + hi) (den + den)
    let res := polyMobiusIntervalPair lo hi den (b :: p)
    have ih := norm_pair lo hi den (b :: p)
    change normI res.1 ≤ normI (b :: p) * M ^ p.length ∧ normI res.2 ≤ M ^ p.length at ih
    have hd : normI [(den : Int), (den : Int)] ≤ M := by
      simp only [normI, Int.natAbs_natCast, add_zero, M]; exact le_max_right _ _
    have hn : normI [(lo : Int), (hi : Int)] ≤ M := by
      simp only [normI, Int.natAbs_natCast, add_zero, M]; exact le_max_left _ _
    have hdp : normI (polyMulI [(den : Int), (den : Int)] res.2) ≤ M ^ (p.length + 1) := by
      calc
        _ ≤ normI [(den : Int), (den : Int)] * normI res.2 := norm_mul _ _
        _ ≤ M * M ^ p.length := Nat.mul_le_mul hd ih.2
        _ = M ^ (p.length + 1) := by rw [pow_succ']
    have hnp : normI (polyMulI [(lo : Int), (hi : Int)] res.1) ≤ normI (b :: p) * M ^ (p.length + 1) := by
      calc
        _ ≤ normI [(lo : Int), (hi : Int)] * normI res.1 := norm_mul _ _
        _ ≤ M * (normI (b :: p) * M ^ p.length) := Nat.mul_le_mul hn ih.1
        _ = normI (b :: p) * M ^ (p.length + 1) := by rw [pow_succ']; ring
    change normI (polyAddI (polyScaleI a (polyMulI [(den : Int), (den : Int)] res.2))
      (polyMulI [(lo : Int), (hi : Int)] res.1)) ≤ normI (a :: b :: p) * M ^ (p.length + 1) ∧
      normI (polyMulI [(den : Int), (den : Int)] res.2) ≤ M ^ (p.length + 1)
    refine ⟨(norm_add _ _).trans ?_, hdp⟩
    rw [norm_scale, normI, Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hdp) hnp

/-- Homogeneous Horner evaluation at a packed integer. -/
def packedPair (num den : Int) : List Int → Int × Int
  | [] => (0, 1)
  | [a] => (a, 1)
  | a :: b :: p =>
    let (q, dp) := packedPair num den (b :: p)
    (a * (den * dp) + num * q, den * dp)

private theorem eval_pair (lo hi den : Nat) (x : Int) : ∀ p : List Int,
    (evalI (polyMobiusIntervalPair lo hi den p).1 x,
      evalI (polyMobiusIntervalPair lo hi den p).2 x) =
      packedPair ((lo : Int) + x * hi) ((den : Int) + x * den) p
  | [] => by simp [polyMobiusIntervalPair, packedPair, evalI]
  | [a] => by simp [polyMobiusIntervalPair, packedPair, evalI]
  | a :: b :: p => by
    have ih := eval_pair lo hi den x (b :: p)
    have h1 := congrArg Prod.fst ih
    have h2 := congrArg Prod.snd ih
    simp only at h1 h2
    simp only [polyMobiusIntervalPair, packedPair, eval_add, eval_scale, eval_mul, evalI, mul_zero, add_zero]
    rw [h1, h2]

private theorem eval_injective {B : Nat} {p q : List Int}
    (hlen : p.length = q.length) (hsmall : normI p + normI q < B)
    (heq : evalI p B = evalI q B) : p = q := by
  induction p generalizing q with
  | nil => cases q <;> simp_all
  | cons a p ih =>
    cases q with
    | nil => simp at hlen
    | cons b q =>
      have hB : (B : Int) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
      simp only [evalI] at heq
      have hdiv : (B : Int) ∣ a-b := ⟨evalI q B - evalI p B, by linarith⟩
      have hab : (a-b).natAbs < ((B : Nat) : Int).natAbs := by
        rw [Int.natAbs_natCast]
        have h := Int.natAbs_sub_le a b
        simp only [normI] at hsmall
        omega
      have hab0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv hab
      have hhead : a = b := sub_eq_zero.mp hab0
      subst b
      have ht : evalI p B = evalI q B := mul_left_cancel₀ hB (by linarith)
      have hs : normI p + normI q < B := by simp only [normI] at hsmall; omega
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [ih hlen hs ht]

/-- The radix exceeds the sum of absolute coefficient bounds of both lists.
Every digit is therefore distinguished, including negative coefficients. -/
def packedCheck (p q : List Int) (lo hi den : Nat) : Bool :=
  let M := max (lo + hi) (den + den)
  let B := 1 + normI p * M ^ (p.length - 1) + normI q
  (p.length == q.length) &&
    (evalI q (B : Int) == (packedPair ((lo : Int) + (B : Int) * hi)
      ((den : Int) + (B : Int) * den) p).1)

theorem packedCheck_sound (p q : List Int) (lo hi den : Nat)
    (h : packedCheck p q lo hi den = true) : polyMobiusIntervalI p lo hi den = q := by
  let M := max (lo + hi) (den + den)
  let B := 1 + normI p * M ^ (p.length - 1) + normI q
  simp only [packedCheck, Bool.and_eq_true, beq_iff_eq] at h
  have hn := (norm_pair lo hi den p).1
  have hp := congrArg Prod.fst (eval_pair lo hi den (B : Int) p)
  simp only at hp
  unfold polyMobiusIntervalI
  apply eval_injective (B := B)
  · rw [(len_pair lo hi den p).1]; exact h.1
  · dsimp only [B, M]; omega
  · rw [hp]; exact h.2.symm

/-- A packed check for the special SOS witness with a coefficientwise
nonnegative remainder. Its conclusion is the original certified bin test. -/
def packedBinCheck (c : ZubCertI) (P : List Int) (b : Nat) : Bool :=
  let tDen := c.tau0Den * c.eDen
  let lo := c.tau0Num * c.eNums.getD b 0
  let hi := c.tau0Num * c.eNums.getD (b + 1) 0
  let gamNum := c.gamNums.getD b 0
  let rNum := c.rNums.getD b 0
  let w := c.wBins.getD b ⟨0, [], [], [], []⟩
  let q := polyOfNat w.R
  let (eN, eD) := expSeriesNumDen lo (2 * tDen * c.expSplit) c.expTerms
  packedCheck (binPolyI P lo tDen gamNum c.gamDen) q lo hi tDen &&
    checkSosI q w &&
    decide (gamNum * c.rDen * eD ^ c.expSplit ≤ rNum * c.gamDen * eN ^ c.expSplit)

theorem packedBinCheck_sound (c : ZubCertI) (P : List Int) (b : Nat)
    (h : packedBinCheck c P b = true) : checkZubBinI c P b = true := by
  unfold packedBinCheck at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hp, hs⟩, he⟩
  have hq := packedCheck_sound _ _ _ _ _ hp
  unfold checkZubBinI
  simp only []
  rw [hq, hs, he]
  rfl

#print axioms packedBinCheck_sound

/-- Decode a nonnegative packed integer into radix digits. -/
def radixDigits (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => x % B :: radixDigits B n (x / B)

private theorem radixDigits_length (B n x : Nat) : (radixDigits B n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [radixDigits, ih]

/-- Compute a radix witness without storing the expanded polynomial. An
explicit norm bound and re-encoding comparison verify all the digits. -/
def packedSignCheck (p : List Int) (lo hi den : Nat) : Bool :=
  let C := normI p * (max (lo + hi) (den + den)) ^ (p.length - 1)
  let B : Nat := 2 ^ (Nat.log2 (2 * C + 1) + 1)
  let E := (packedPair ((lo : Int) + (B : Int) * hi)
    ((den : Int) + (B : Int) * den) p).1
  let q := polyOfNat (radixDigits B p.length E.toNat)
  decide (2 * C < B) && decide (normI q ≤ C) && (evalI q B == E)

theorem packedSignCheck_sound (p : List Int) (lo hi den : Nat)
    (h : packedSignCheck p lo hi den = true) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ polyEvalR (polyMobiusIntervalI p lo hi den) y := by
  let C := normI p * (max (lo + hi) (den + den)) ^ (p.length - 1)
  let B : Nat := 2 ^ (Nat.log2 (2 * C + 1) + 1)
  let E := (packedPair ((lo : Int) + (B : Int) * hi)
    ((den : Int) + (B : Int) * den) p).1
  let ds := radixDigits B p.length E.toNat
  let q := polyOfNat ds
  change (decide (2 * C < B) && decide (normI q ≤ C) && (evalI q B == E)) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hn : normI (polyMobiusIntervalI p lo hi den) ≤ C := (norm_pair lo hi den p).1
  have hp := congrArg Prod.fst (eval_pair lo hi den (B : Int) p)
  have heq : polyMobiusIntervalI p lo hi den = q := by
    apply eval_injective (B := B)
    · change (polyMobiusIntervalPair lo hi den p).1.length = q.length
      rw [(len_pair lo hi den p).1]
      simp [q, ds, polyOfNat, radixDigits_length]
    · omega
    · change evalI (polyMobiusIntervalPair lo hi den p).1 B = evalI q B
      rw [h.2]
      exact hp
  rw [heq]
  exact polyEvalR_ofNat_nonneg ds hy

private theorem continuous_eval (p : List Int) : Continuous (polyEvalR p) := by
  induction p with
  | nil => exact continuous_const
  | cons a as ih => exact continuous_const.add (continuous_id.mul ih)

/-- The packed sign check certifies all points of the closed interval. -/
theorem packedInterval_nonneg (p : List Int) (lo hi den : Nat) (hd : 0 < den)
    (hlt : lo < hi) (h : packedSignCheck p lo hi den = true)
    (x : ℝ) (hlo : (lo : ℝ) / den ≤ x) (hhi : x ≤ (hi : ℝ) / den) :
    0 ≤ polyEvalR p x := by
  have hdR : (0 : ℝ) < den := by exact_mod_cast hd
  have hhalf : ∀ t : ℝ, (lo : ℝ) / den ≤ t → t < (hi : ℝ) / den → 0 ≤ polyEvalR p t := by
    intro t hl hh
    let y : ℝ := (t - (lo : ℝ) / den) / ((hi : ℝ) / den - t)
    have hy : 0 ≤ y := div_nonneg (by linarith) (by linarith)
    have hv := packedSignCheck_sound p lo hi den h hy
    rw [polyEvalR_mobiusIntervalI p lo hi den hd hy] at hv
    have h1 : 1 + y ≠ 0 := by linarith
    have hsub : (hi : ℝ) - t * den ≠ 0 := by
      have := (lt_div_iff₀ hdR).mp hh
      linarith
    have heq : ((lo : ℝ) + (hi : ℝ) * y) / ((den : ℝ) * (1 + y)) = t := by
      rw [div_eq_iff (mul_ne_zero hdR.ne' h1)]
      dsimp only [y]
      field_simp
      <;> ring
    rw [heq] at hv
    exact nonneg_of_mul_nonneg_right hv (pow_pos (mul_pos hdR (by linarith)) _)
  by_cases hltx : x < (hi : ℝ) / den
  · exact hhalf x hlo hltx
  · have hx : x = (hi : ℝ) / den := le_antisymm hhi (not_lt.mp hltx)
    have hgap : (lo : ℝ) / den < x := by
      rw [hx]
      exact div_lt_div_of_pos_right (by exact_mod_cast hlt) hdR
    by_contra hn
    push Not at hn
    have hc := (continuous_eval p).continuousAt (x := x)
    rw [Metric.continuousAt_iff] at hc
    obtain ⟨δ, hδ, hc⟩ := hc (-polyEvalR p x) (by linarith)
    let step : ℝ := min (δ / 2) ((x - (lo : ℝ) / den) / 2)
    have hs : 0 < step := lt_min (by linarith) (by linarith)
    have hsδ : step < δ := (min_le_left _ _).trans_lt (by linarith)
    have hlow : (lo : ℝ) / den ≤ x - step := by
      have := min_le_right (δ / 2) ((x - (lo : ℝ) / den) / 2)
      dsimp [step]; linarith
    have hv := hhalf (x-step) hlow (by linarith)
    have hdist : dist (x-step) x < δ := by
      rw [Real.dist_eq, show x-step-x = -step by ring, abs_neg, abs_of_pos hs]
      exact hsδ
    have hclose := (abs_lt.mp (by simpa [Real.dist_eq] using hc hdist)).2
    linarith

/-- Consecutive packed checks cover a finite interval. -/
theorem packedCover_nonneg (p : List Int) (edges : List Nat) (den n : Nat)
    (hd : 0 < den)
    (h : ∀ b, b < n → edges.getD b 0 < edges.getD (b+1) 0 ∧
      packedSignCheck p (edges.getD b 0) (edges.getD (b+1) 0) den = true)
    (x : ℝ) (hlo : (edges.getD 0 0 : ℝ) / den ≤ x)
    (hhi : x ≤ (edges.getD n 0 : ℝ) / den) (hn : 0 < n) : 0 ≤ polyEvalR p x := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hc := h n (by omega)
    by_cases hx : x ≤ (edges.getD n 0 : ℝ) / den
    · by_cases hn0 : n = 0
      · subst n
        exact packedInterval_nonneg p _ _ den hd hc.1 hc.2 x hlo hhi
      · exact ih (fun b hb => h b (by omega)) hx (by omega)
    · exact packedInterval_nonneg p _ _ den hd hc.1 hc.2 x (le_of_lt (not_le.mp hx)) hhi

#print axioms packedSignCheck_sound

private theorem all_nonneg_eval (p : List Int) (h : p.all (fun a => decide (0 ≤ a)) = true)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ polyEvalR p x := by
  induction p with
  | nil => simp [polyEvalR]
  | cons a p ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [polyEvalR]
    exact add_nonneg (by exact_mod_cast h.1) (mul_nonneg hx (ih h.2))

/-- At a sufficiently large integer endpoint, a simple shift has
nonnegative coefficients and certifies the entire remaining half-line. -/
theorem shiftTail_nonneg (p : List Int) (n : Nat)
    (h : (polyShiftScaleI p n 1 1).all (fun a => decide (0 ≤ a)) = true)
    (x : ℝ) (hx : (n : ℝ) ≤ x) : 0 ≤ polyEvalR p x := by
  have hv := all_nonneg_eval _ h (x := x - n) (by linarith)
  rw [polyEvalR_shiftScaleI p n 1 1 (by decide)] at hv
  simpa using hv

end HermiteSVP.Bkz.PackedInterval
