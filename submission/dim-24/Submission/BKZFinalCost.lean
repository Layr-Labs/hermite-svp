import Submission.BKZFinalEnvelope
import Submission.BKZDriverRanks
namespace HermiteSVP.Gen
open HermiteSVP.FP HermiteSVP.BKZ
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def bkFinalAxis (r : Nat) : Nat := (1001*bkAxisMilli (r+1)+999)/1000+1

noncomputable def bkActualAxis {k : Nat} (B : Fin k → Fin k → Int) (R : ℝ) (r : Nat) : Nat :=
  if hr : r < k then ⌈1001*max 1 (Real.sqrt (R/(gsSqQ B r hr:ℝ)))⌉₊ else 1000

theorem bkActualAxis_ge {k : Nat} (B : Fin k → Fin k → Int) (R : ℝ) (r : Nat) :
    1000  ≤  bkActualAxis B R r := by
  unfold bkActualAxis
  split_ifs with hr
  · have hh := Nat.le_ceil (1001*max 1 (Real.sqrt (R/(gsSqQ B r hr:ℝ))))
    have hm : (1:ℝ)  ≤  max 1 (Real.sqrt (R/(gsSqQ B r hr:ℝ))) := le_max_left _ _
    exact_mod_cast (show (1000:ℝ)  ≤  (⌈1001*max 1 (Real.sqrt (R/(gsSqQ B r hr:ℝ)))⌉₊ : Nat) by linarith)
  · exact le_rfl

theorem bkActualAxis_pad {k : Nat} (B : Fin k → Fin k → Int) (R : ℝ) {r : Nat} (hr : r < k) :
    (bkActualAxis B R r:ℝ)/1000  ≤  paddedAxis B R (1001/1000) (1/1000) r := by
  simp only [bkActualAxis,paddedAxis,dif_pos hr]
  have hm : (0:ℝ)  ≤  1001*max 1 (Real.sqrt (R/(gsSqQ B r hr:ℝ))) := by positivity
  have hh := Nat.ceil_lt_add_one hm
  linarith

theorem bkFinalAxis_ge {r : Nat} (hr : r < 24) : 1000  ≤  bkFinalAxis r := by
  interval_cases r <;> decide

theorem bkFinalAxis_pad {k : Nat} {B : Fin k → Fin k → Int} {r : Nat} (hr : r < k) (hk : k  ≤  24)
    {R : ℝ} (h : Real.sqrt (R/(gsSqQ B r hr:ℝ))  ≤  (bkAxisMilli (r+1):ℝ)/1000) :
    paddedAxis B R (1001/1000) (1/1000) r  ≤  (bkFinalAxis r:ℝ)/1000 := by
  have hA : 1000  ≤  bkAxisMilli (r+1) := by
    have : r<24 := by omega
    interval_cases r <;> decide
  have hAR : (1:ℝ)  ≤  (bkAxisMilli (r+1):ℝ)/1000 := by
    have hh : (1000:ℝ) ≤ (bkAxisMilli (r+1):ℝ) := by exact_mod_cast hA
    linarith
  have hmax := max_le hAR h
  have hC := Nat.div_add_mod (1001*bkAxisMilli (r+1)+999) 1000
  have hm := Nat.mod_lt (1001*bkAxisMilli (r+1)+999) (by decide : 0<1000)
  have hceil : 1001*bkAxisMilli (r+1)  ≤  1000*((1001*bkAxisMilli (r+1)+999)/1000) := by omega
  have hceilR : (1001:ℝ)*bkAxisMilli (r+1)  ≤  1000*((1001*bkAxisMilli (r+1)+999)/1000:Nat) := by exact_mod_cast hceil
  unfold bkFinalAxis paddedAxis
  rw [dif_pos hr]
  push_cast
  linarith

theorem bkz_final_axis_sound {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : 2 ≤ k) (hk24 : k ≤ 24) (inv : FPCholeskyInv B MU D k FP_P fpParams32.alpha)
    (gs : ∀ i (hi : i<k), gsSqQ B i hi ≤ fpParams32.M_sq_0) {R : ℝ}
    (hR : (gsSqQ B 0 (by omega):ℝ) ≤ R) :
    ∀ r<k, Real.sqrt (fpRTop FP_P D 0 k/(D r:ℝ)) ≤ (bkActualAxis B R r:ℝ)/1000 := by
  obtain ⟨hp,hu,hl,_,_,_⟩ := inv_D_bounds_block (a:=0) (q:=k) (by omega) (by omega : k ≤ 32) (by omega) inv gs
  simp only [zero_add] at hp hu hl
  have htop := (bkz_rtop_bound (by omega : 1 ≤ k) (by omega : k ≤ 32) (rfl : FP_P=256) hp hu hl).2
  intro r hr
  have hDpos : (0:ℝ)<D r := by exact_mod_cast hp r hr
  have hBpos : (0:ℝ)<gsSqQ B r hr := by exact_mod_cast (bStar_props B inv.hdet r hr).2.1
  have h0 := (bkz_D_rel (by omega : k ≤ 32) inv (r:=0) (by omega)).2
  have h1 := (bkz_D_rel (by omega : k ≤ 32) inv hr).1
  have h0R : (D 0:ℝ)/(2:ℝ)^FP_P ≤ (10001/10000:ℝ)*(gsSqQ B 0 (by omega):ℝ) := by
    have hh := (Rat.cast_le (K:=ℝ)).mpr h0
    push_cast at hh
    exact hh
  have h1R : (9999/10000:ℝ)*(gsSqQ B r hr:ℝ) ≤ (D r:ℝ)/(2:ℝ)^FP_P := by
    have hh := (Rat.cast_le (K:=ℝ)).mpr h1
    push_cast at hh
    exact hh
  have hD0R : (D 0:ℝ) ≤ (10001/10000:ℝ)*(gsSqQ B 0 (by omega):ℝ)*(2:ℝ)^FP_P := (div_le_iff₀ (by positivity)).mp h0R
  have hDrR : (9999/10000:ℝ)*(gsSqQ B r hr:ℝ)*(2:ℝ)^FP_P ≤ (D r:ℝ) := (le_div_iff₀ (by positivity)).mp h1R
  have hRat : fpRTop FP_P D 0 k/(D r:ℝ) ≤ (1001/1000:ℝ)^2*(R/(gsSqQ B r hr:ℝ)) := by
    calc _  ≤  (10012/10000:ℝ)*(D 0:ℝ)/(D r:ℝ) := div_le_div_of_nonneg_right htop hDpos.le
      _  ≤  ((10012/10000:ℝ)*((10001/10000:ℝ)*(gsSqQ B 0 (by omega):ℝ)*(2:ℝ)^FP_P))/((9999/10000:ℝ)*(gsSqQ B r hr:ℝ)*(2:ℝ)^FP_P) := by
        apply div_le_div₀
        · have hh := (bStar_props B inv.hdet 0 (by omega)).2.1
          have hB0 : (0:ℝ) < gsSqQ B 0 (by omega) := by exact_mod_cast hh
          positivity
        · exact mul_le_mul_of_nonneg_left hD0R (by norm_num)
        · positivity
        · exact hDrR
      _ = ((10012/10000:ℝ)*(10001/9999:ℝ))*((gsSqQ B 0 (by omega):ℝ)/(gsSqQ B r hr:ℝ)) := by field_simp
      _  ≤  (1001/1000:ℝ)^2*(R/(gsSqQ B r hr:ℝ)) := by
        have hB0 : (0:ℝ) ≤ gsSqQ B 0 (by omega) := by exact_mod_cast (bStar_props B inv.hdet 0 (by omega)).2.1.le
        exact mul_le_mul (by norm_num) (div_le_div_of_nonneg_right hR hBpos.le) (by positivity) (by positivity)
  have hsqrt := Real.sqrt_le_sqrt hRat
  rw [Real.sqrt_mul (by positivity : 0 ≤ (1001/1000:ℝ)^2),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1001/1000)] at hsqrt
  simp only [bkActualAxis,dif_pos hr]
  have hc := Nat.le_ceil (1001*max 1 (Real.sqrt (R/(gsSqQ B r hr:ℝ))))
  have hm := le_max_right 1 (Real.sqrt (R/(gsSqQ B r hr:ℝ)))
  linarith

theorem bkAxes_axisList (A : Nat → Nat) (k : Nat) : bkAxes A k=axisList (fun r => (A r:ℝ)/1000) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [bkAxes,axisList,ih]

theorem bkz_final_sym {k : Nat} {B E : Fin k → Fin k → Int} (hk : 0<k) (hk24 : k ≤ 24)
    (trace : LLLGSOTrace B E) (hd : (Matrix.of B).det ≠ 0)
    (axes : ∀ r (hr : r<k), Real.sqrt ((gsSqQ B 0 hk:ℝ)/(gsSqQ B r hr:ℝ)) ≤ (bkAxisMilli (r+1):ℝ)/1000)
    (m : Nat) :
    bkE (bkActualAxis E (gsSqQ B 0 hk:ℝ)) k m  ≤  bkE bkFinalAxis k m := by
  unfold bkE
  apply mul_le_mul_of_nonneg_left _ (bkWeight_nonneg m)
  rw [bkAxes_axisList,bkAxes_axisList]
  apply le_trans (axisList_mono (fun i hi => by positivity) (fun i hi => bkActualAxis_pad E _ hi) m)
  apply le_trans (trace_padded_sym trace (by exact_mod_cast (bStar_props B hd 0 hk).2.1) (by norm_num) (by norm_num) m)
  exact axisList_mono (fun i hi => paddedAxis_nonneg B _ (by norm_num) (by norm_num) i)
    (fun i hi => bkFinalAxis_pad hi hk24 (axes i hi)) m

#print axioms bkz_final_axis_sound
#print axioms bkz_final_sym
end HermiteSVP.Gen
