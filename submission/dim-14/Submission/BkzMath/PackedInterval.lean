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

/-! The original left Möbius transform uses repeated polynomial powers.
The interval transform at left endpoint zero has the same coefficients. -/

private theorem len_mul_nonempty (p q : List Int) (hp : p ≠ []) (hq : q ≠ []) :
    (polyMulI p q).length = p.length + q.length - 1 := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    have hqpos := List.length_pos_iff.mpr hq
    cases p with
    | nil => simp [polyMulI, len_add, len_scale]; omega
    | cons b p =>
      rw [polyMulI, len_add, len_scale]
      simp only [List.length_cons]
      have he := ih (by simp : b :: p ≠ [])
      simp only [List.length_cons] at he
      omega

private theorem len_pow_ones (n : Nat) : (polyPowI [1, 1] n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : polyPowI [1, 1] n ≠ [] := by
      intro h
      rw [h] at ih
      simp at ih
    rw [polyPowI, len_mul_nonempty _ _ hn (by simp), ih]
    simp

private theorem len_leftGo (N lo den j : Nat) (acc cs : List Int)
    (hj : j + cs.length ≤ N + 1) :
    (polyMobiusLeftGo N lo den j acc cs).length =
      max acc.length (if cs = [] then 0 else N + 1) := by
  induction cs generalizing j acc with
  | nil => simp [polyMobiusLeftGo]
  | cons a cs ih =>
    simp only [List.length_cons] at hj
    simp only [polyMobiusLeftGo]
    rw [ih (j + 1) _ (by omega)]
    rw [len_add, len_scale, List.length_append, List.length_replicate, len_pow_ones]
    simp only [List.cons_ne_nil, ↓reduceIte]
    by_cases h : cs = []
    · simp [h]; omega
    · simp [h]; omega

private theorem len_left (p : List Int) (lo den : Nat) :
    (polyMobiusLeftI p lo den).length = p.length := by
  unfold polyMobiusLeftI
  rw [len_leftGo _ _ _ _ _ _ (by omega)]
  cases p <;> simp

private theorem evalI_cast (p : List Int) (x : Int) :
    (evalI p x : ℝ) = polyEvalR p (x : ℝ) := by
  induction p with
  | nil => simp [evalI, polyEvalR]
  | cons a p ih => simp [evalI, polyEvalR, ih]

private theorem eq_of_nonneg_evals (p q : List Int) (hlen : p.length = q.length)
    (h : ∀ y : ℝ, 0 ≤ y → polyEvalR p y = polyEvalR q y) : p = q := by
  let B := normI p + normI q + 1
  apply eval_injective (B := B) hlen (by dsimp [B]; omega)
  have he := h (B : ℝ) (by positivity)
  have he' : (evalI p (B : Int) : ℝ) = (evalI q (B : Int) : ℝ) := by
    simpa only [evalI_cast, Int.cast_natCast] using he
  exact_mod_cast he'

/-- Replace the left transform by the interval transform at zero. -/
theorem mobiusLeft_eq_interval (p : List Int) (lo den : Nat) (hden : 0 < den) :
    polyMobiusLeftI p lo den = polyMobiusIntervalI p 0 lo den := by
  apply eq_of_nonneg_evals
  · rw [len_left, polyMobiusIntervalI, (len_pair 0 lo den p).1]
  · intro y hy
    rw [polyEvalR_mobiusLeftI p lo den hden hy,
      polyEvalR_mobiusIntervalI p 0 lo den hden hy]
    simp

/-! Homogeneous Horner transform for a shift and scale. -/

def shiftHorner (lo den sc : Nat) : List Int → List Int
  | [] => []
  | [a] => [a]
  | a :: b :: p =>
    polyAddI [a * ((den ^ (p.length + 1) : Nat) : Int)]
      (polyMulI [(lo : Int), ((den * sc : Nat) : Int)] (shiftHorner lo den sc (b :: p)))

private theorem len_shiftHorner (lo den sc : Nat) : ∀ p : List Int,
    (shiftHorner lo den sc p).length = p.length
  | [] => rfl
  | [a] => rfl
  | a :: b :: p => by
    have h := len_shiftHorner lo den sc (b :: p)
    have hn : shiftHorner lo den sc (b :: p) ≠ [] := by
      intro he
      simp [he] at h
    rw [shiftHorner, len_add, len_mul_linear _ _ _ hn, h]
    simp

private theorem len_shiftGo (N lo den sc j : Nat) (cur acc cs : List Int)
    (hcur : cur.length = j + 1) (hacc : acc.length = j) :
    (polyShiftScaleGo N lo den sc j cur acc cs).length = j + cs.length := by
  induction cs generalizing j cur acc with
  | nil => simp [polyShiftScaleGo, hacc]
  | cons a cs ih =>
    have hn : cur ≠ [] := by
      intro he
      simp [he] at hcur
    have hc : (polyMulI cur [(lo : Int), ((den * sc : Nat) : Int)]).length =
        (j + 1) + 1 := by
      rw [len_mul_nonempty _ _ hn (by simp), hcur]
      simp
    have ha : (polyAddI acc (polyScaleI (a * ((den ^ (N - j) : Nat) : Int)) cur)).length =
        j + 1 := by
      rw [len_add, len_scale, hacc, hcur]
      omega
    rw [polyShiftScaleGo, ih (j + 1) _ _ hc ha]
    simp; omega

private theorem eval_shiftHorner (lo den sc : Nat) (hden : 0 < den) (y : ℝ) :
    ∀ p : List Int, polyEvalR (shiftHorner lo den sc p) y =
      (den : ℝ) ^ (p.length - 1) *
        polyEvalR p (((lo : ℝ) + (den : ℝ) * (sc : ℝ) * y) / (den : ℝ))
  | [] => by simp [shiftHorner, polyEvalR]
  | [a] => by simp [shiftHorner, polyEvalR]
  | a :: b :: p => by
    rw [shiftHorner, polyEvalR_add, polyEvalR_mul, eval_shiftHorner lo den sc hden y (b :: p)]
    have hd : (den : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hden)
    simp only [polyEvalR, Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Nat.cast_mul,
      List.length_cons, Nat.add_sub_cancel, mul_zero, add_zero]
    rw [pow_succ (den : ℝ) p.length]
    field_simp [hd]
    push_cast
    ring

theorem shiftScale_eq_horner (p : List Int) (lo den sc : Nat) (hden : 0 < den) :
    polyShiftScaleI p lo den sc = shiftHorner lo den sc p := by
  apply eq_of_nonneg_evals
  · unfold polyShiftScaleI
    have h := len_shiftGo (p.length - 1) lo den sc 0 [1] [] p (by simp) (by simp)
    rw [h, len_shiftHorner, Nat.zero_add]
  · intro y hy
    rw [polyEvalR_shiftScaleI p lo den sc hden y, eval_shiftHorner lo den sc hden y p]

private theorem norm_shiftHorner (lo den sc : Nat) : ∀ p : List Int,
    normI (shiftHorner lo den sc p) ≤
      normI p * (max (lo + den * sc) den) ^ (p.length - 1)
  | [] => by simp [shiftHorner, normI]
  | [a] => by simp [shiftHorner, normI]
  | a :: b :: p => by
    let M := max (lo + den * sc) den
    have hden : den ≤ M := le_max_right _ _
    have hlin : normI [(lo : Int), ((den * sc : Nat) : Int)] ≤ M := by
      simp only [normI, Int.natAbs_natCast, add_zero, M]
      exact le_max_left _ _
    have ih := norm_shiftHorner lo den sc (b :: p)
    change normI (shiftHorner lo den sc (b :: p)) ≤ normI (b :: p) * M ^ p.length at ih
    have ha : normI [a * ((den ^ (p.length + 1) : Nat) : Int)] ≤
        a.natAbs * M ^ (p.length + 1) := by
      simp only [normI, Int.natAbs_mul, Int.natAbs_natCast, add_zero]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hden _)
    have hb : normI (polyMulI [(lo : Int), ((den * sc : Nat) : Int)] (shiftHorner lo den sc (b :: p))) ≤
        normI (b :: p) * M ^ (p.length + 1) := by
      calc
        _ ≤ normI [(lo : Int), ((den * sc : Nat) : Int)] * normI (shiftHorner lo den sc (b :: p)) := norm_mul _ _
        _ ≤ M * (normI (b :: p) * M ^ p.length) := Nat.mul_le_mul hlin ih
        _ = normI (b :: p) * M ^ (p.length + 1) := by rw [pow_succ']; ring
    change normI (polyAddI [a * ((den ^ (p.length + 1) : Nat) : Int)]
        (polyMulI [(lo : Int), ((den * sc : Nat) : Int)] (shiftHorner lo den sc (b :: p)))) ≤
          normI (a :: b :: p) * M ^ (p.length + 1)
    refine (norm_add _ _).trans ?_
    change _ ≤ (a.natAbs + normI (b :: p)) * M ^ (p.length + 1)
    rw [Nat.add_mul]
    exact Nat.add_le_add ha hb

private theorem packedPair_snd (num den : Int) : ∀ p : List Int,
    (packedPair num den p).2 = den ^ (p.length - 1)
  | [] => by simp [packedPair]
  | [a] => by simp [packedPair]
  | a :: b :: p => by
    simp only [packedPair, List.length_cons, Nat.add_sub_cancel]
    rw [packedPair_snd num den (b :: p)]
    simp [pow_succ']

private theorem eval_shiftHorner_packed (lo den sc : Nat) (x : Int) : ∀ p : List Int,
    evalI (shiftHorner lo den sc p) x =
      (packedPair ((lo : Int) + x * ((den * sc : Nat) : Int)) (den : Int) p).1
  | [] => by simp [shiftHorner, evalI, packedPair]
  | [a] => by simp [shiftHorner, evalI, packedPair]
  | a :: b :: p => by
    rw [shiftHorner, eval_add, eval_mul, eval_shiftHorner_packed lo den sc x (b :: p)]
    simp only [packedPair, evalI, mul_zero, add_zero]
    rw [packedPair_snd]
    simp only [List.length_cons, Nat.add_sub_cancel, Nat.cast_pow]
    rw [pow_succ']

/-- Radix check for the homogeneous affine shift used in the global SOS tests. -/
def packedShiftCheck (p q : List Int) (lo den sc : Nat) : Bool :=
  let M := max (lo + den * sc) den
  let B := 1 + normI p * M ^ (p.length - 1) + normI q
  (p.length == q.length) &&
    (evalI q (B : Int) == (packedPair ((lo : Int) + (B : Int) * ((den * sc : Nat) : Int))
      (den : Int) p).1)

theorem packedShiftCheck_sound (p q : List Int) (lo den sc : Nat)
    (hden : 0 < den) (h : packedShiftCheck p q lo den sc = true) :
    polyShiftScaleI p lo den sc = q := by
  let M := max (lo + den * sc) den
  let B := 1 + normI p * M ^ (p.length - 1) + normI q
  simp only [packedShiftCheck, Bool.and_eq_true, beq_iff_eq] at h
  have hn := norm_shiftHorner lo den sc p
  rw [shiftScale_eq_horner p lo den sc hden]
  apply eval_injective (B := B)
  · rw [len_shiftHorner]; exact h.1
  · dsimp only [B, M]; omega
  · rw [eval_shiftHorner_packed]; exact h.2.symm

end HermiteSVP.Bkz.PackedInterval
