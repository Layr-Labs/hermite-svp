import Submission.BkzMath.CohnElkiesCert

/-! Linear-time coefficient recurrence for the integer-scaled Laguerre basis.
The recurrence is proved against the original coefficient definition, so it
can accelerate kernel checks without altering the analytic verifier. -/
set_option autoImplicit false
namespace HermiteSVP.Bkz.PackedInterval
open HermiteSVP.Bkz.CohnElkiesCert

private def lagCoeff (d k j : Nat) : Nat :=
  2 ^ j * Nat.choose k j * fallEven d k (k-j)

private theorem lagCoeff_succ (d k j : Nat) (hd : 0 < d) (hj : j < k) :
    lagCoeff d k (j+1) = (lagCoeff d k j * (2 * (k-j))) / ((j+1) * (d+2*j)) := by
  have hsub : k-j = (k-(j+1)) + 1 := by omega
  have hf : fallEven d k (k-j) = fallEven d k (k-(j+1)) * (d+2*j) := by
    conv_lhs => rw [hsub, fallEven]
    congr 1
    omega
  have hc := Nat.choose_succ_right_eq k j
  have hm : lagCoeff d k (j+1) * ((j+1)*(d+2*j)) = lagCoeff d k j * (2*(k-j)) := by
    unfold lagCoeff
    rw [pow_succ]
    calc
      2 ^ j * 2 * k.choose (j+1) * fallEven d k (k-(j+1)) * ((j+1)*(d+2*j)) =
          2 ^ j * 2 * (k.choose (j+1)*(j+1)) * (fallEven d k (k-(j+1))*(d+2*j)) := by ring
      _ = 2 ^ j * k.choose j * fallEven d k (k-j) * (2*(k-j)) := by rw [hc, ← hf]; ring
  rw [← hm, Nat.mul_div_cancel _ (by positivity)]

private def signedCoeff (j c : Nat) : Int := if j % 2 == 0 then (c : Int) else -(c : Int)

private def lagCoeffsGo (d k : Nat) : Nat → Nat → Nat → List Int
  | 0, _, _ => []
  | n+1, j, c => signedCoeff j c :: lagCoeffsGo d k n (j+1)
      (c * (2*(k-j)) / ((j+1)*(d+2*j)))

private theorem lagCoeffsGo_eq (d k : Nat) (hd : 0 < d) (n j : Nat) (h : j+n ≤ k+1) :
    lagCoeffsGo d k n j (lagCoeff d k j) =
      (List.range' j n).map (fun i => signedCoeff i (lagCoeff d k i)) := by
  induction n generalizing j with
  | zero => simp [lagCoeffsGo]
  | succ n ih =>
    simp only [lagCoeffsGo, List.range'_succ, List.map_cons]
    congr 1
    by_cases hn : n = 0
    · subst n; rfl
    · rw [← lagCoeff_succ d k j hd (by omega)]
      simpa using ih (j+1) (by omega)

def scaledLaguerreFast (d k : Nat) : List Int := lagCoeffsGo d k (k+1) 0 (fallEven d k k)

theorem scaledLaguerreFast_eq (d k : Nat) (hd : 0 < d) : scaledLaguerreFast d k = scaledLaguerreI d k := by
  have h0 : lagCoeff d k 0 = fallEven d k k := by simp [lagCoeff]
  unfold scaledLaguerreFast scaledLaguerreI
  rw [← h0, lagCoeffsGo_eq d k hd (k+1) 0 (by omega), List.range_eq_range']
  rfl

def laguerreFastAux (d : Nat) (alt : Bool) : Nat → List Int → List Int
  | _, [] => []
  | k, a :: as =>
    let ak := if alt && k % 2 == 1 then -a else a
    polyAddI (polyScaleI ak (scaledLaguerreFast d k)) (laguerreFastAux d alt (k+1) as)

def laguerreFast (d : Nat) (alt : Bool) (a : List Int) : List Int := laguerreFastAux d alt 0 a

private theorem laguerreFastAux_eq (d : Nat) (hd : 0 < d) (alt : Bool) (a : List Int) (k : Nat) :
    laguerreFastAux d alt k a = buildLaguerreCombAux d alt k a := by
  induction a generalizing k with
  | nil => rfl
  | cons a as ih => simp only [laguerreFastAux, buildLaguerreCombAux, scaledLaguerreFast_eq d k hd, ih]

theorem laguerreFast_eq (d : Nat) (hd : 0 < d) (alt : Bool) (a : List Int) :
    laguerreFast d alt a = buildLaguerreComb d alt a := laguerreFastAux_eq d hd alt a 0

#print axioms laguerreFast_eq
end HermiteSVP.Bkz.PackedInterval
