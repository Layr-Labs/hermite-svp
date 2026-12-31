import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 896` Hermite Multiplier (`gamma = 28067375 / 10000 = 2806.737500`)

Certifies the complete Wave-16 outer schedule (`130x250 -> 169x3 -> 170x12 -> 171x7 -> 172x3` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `266414248` (`gamma_exact = 2806.696106 <= 2806.737500`).

Strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`.
-/

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W14.HermiteTarget

open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem HermiteSVP.W8.Poly180
open HermiteSVP.W14.SdbkzChord HermiteSVP.W14.OuterSched

def W14_EPS_PRE   : Nat := 1024
def W14_EPS_172   : Nat := 44000
def W14_D_FIN     : Nat := 172
def W14_GAMMA_NUM : Nat := 28067375
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 250 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 12 W14_EPS_172
  , .primal 171 7 W14_EPS_172
  , .primal 172 3 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨685, 172, W14_EPS_172⟩
  , ⟨514, 172, W14_EPS_172⟩
  , ⟨343, 172, W14_EPS_172⟩
  , ⟨172, 172, W14_EPS_172⟩
  ]

/-! ### Section 1: Generic Zero-Division `Nat` Super-Fixed-Point & Perron Contraction Engine -/

private def ListRealBound (S F E : List Nat) (α : ℝ) : Prop :=
  ∀ r, (S.getD r 0 : ℝ) ≤ (F.getD r 0 : ℝ) + α * (E.getD r 0 : ℝ)

private theorem ListRealBound_cons {a f e : Nat} {as fs es : List Nat} {α : ℝ}
    (h0 : (a : ℝ) ≤ (f : ℝ) + α * (e : ℝ)) (htl : ListRealBound as fs es α) :
    ListRealBound (a :: as) (f :: fs) (e :: es) α := by
  intro r
  cases r with
  | zero => simpa [List.getD] using h0
  | succ r' => simpa [List.getD] using htl r'

private theorem ListRealBound_drop {S F E : List Nat} {α : ℝ} (b : Nat)
    (h : ListRealBound S F E α) :
    ListRealBound (S.drop b) (F.drop b) (E.drop b) α := by
  intro r
  have hr := h (b + r)
  simpa [List.getD, List.getElem?_drop] using hr

private theorem ListRealBound_reverse {A F E : List Nat} {α : ℝ} (hα : 0 ≤ α)
    (hAF : A.length = F.length) (hAE : A.length = E.length)
    (h : ListRealBound A F E α) :
    ListRealBound A.reverse F.reverse E.reverse α := by
  intro r
  by_cases hr : r < A.length
  · have hidx : A.length - 1 - r < A.length := by omega
    have h1 : A.reverse.getD r 0 = A.getD (A.length - 1 - r) 0 := by
      simp only [List.getD, List.getElem?_eq_getElem (by simp; omega : r < A.reverse.length),
        List.getElem?_eq_getElem hidx, List.getElem_reverse, Option.getD_some]
    have h2 : F.reverse.getD r 0 = F.getD (A.length - 1 - r) 0 := by
      have hFr : r < F.reverse.length := by simp [← hAF, hr]
      have hFi : A.length - 1 - r < F.length := by omega
      simp only [List.getD, List.getElem?_eq_getElem hFr, List.getElem?_eq_getElem hFi,
        List.getElem_reverse, Option.getD_some]
      congr 1; omega
    have h3 : E.reverse.getD r 0 = E.getD (A.length - 1 - r) 0 := by
      have hEr : r < E.reverse.length := by simp [← hAE, hr]
      have hEi : A.length - 1 - r < E.length := by omega
      simp only [List.getD, List.getElem?_eq_getElem hEr, List.getElem?_eq_getElem hEi,
        List.getElem_reverse, Option.getD_some]
      congr 1; omega
    rw [h1, h2, h3]
    exact h (A.length - 1 - r)
  · have h0 : A.reverse.getD r 0 = 0 := by
      simp only [List.getD, List.getElem?_eq_none (by simp; omega : A.reverse.length ≤ r), Option.getD_none]
    rw [h0]
    positivity

private theorem nat_div_cast_le (a b : Nat) (hb : 0 < b) :
    ((a / b : Nat) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private def checkFPTail : Nat → List Nat → Nat → List Nat → Bool
  | _, [], _, [_] => true
  | L, c :: cs, fPrev, fCur :: fs =>
    let l1 := Nat.sub L 1
    match Nat.ble (Nat.add (Nat.add (Nat.mul l1 fPrev) l1) (Nat.mul L c)) (Nat.mul L fCur) with
    | true => checkFPTail l1 cs fCur fs
    | false => false
  | _, _, _, _ => false

private def checkFPBulk (b b1 cTerm : Nat) (tailC : List Nat) : Nat → Nat → List Nat → List Nat → Bool
  | 0, fPrev, fs, _ => checkFPTail b tailC fPrev fs
  | Nat.succ rem, fPrev, fCur :: fs, t :: ts =>
    match Nat.ble (Nat.add (Nat.add (Nat.mul b1 fPrev) t) cTerm) (Nat.mul b fCur) with
    | true => checkFPBulk b b1 cTerm tailC rem fCur fs ts
    | false => false
  | Nat.succ _, _, _, _ => false

private def checkEigenTail (p : Nat) : Nat → List Nat → Nat → List Nat → Bool
  | _, [], _, [_] => true
  | L, _ :: cs, ePrev, eCur :: es =>
    let l1 := Nat.sub L 1
    match Nat.ble (Nat.mul (Nat.mul l1 p) ePrev) (Nat.mul (Nat.mul L p) eCur) with
    | true => checkEigenTail p l1 cs eCur es
    | false => false
  | _, _, _, _ => false

private def checkEigenBulk (b b1p bp q : Nat) (tailC : List Nat) : Nat → Nat → List Nat → List Nat → Bool
  | 0, ePrev, es, _ => checkEigenTail (Nat.div bp b) b tailC ePrev es
  | Nat.succ rem, ePrev, eCur :: es, t :: ts =>
    match Nat.ble (Nat.add (Nat.mul b1p ePrev) (Nat.mul q t)) (Nat.mul bp eCur) with
    | true => checkEigenBulk b b1p bp q tailC rem eCur es ts
    | false => false
  | Nat.succ _, _, _, _ => false

private theorem perron_step_real {L l1 c prev t fPrev ft fCur ePrev et eCur p q : Nat} {α : ℝ}
    (hL : 0 < L) (_hl1 : l1 = L - 1) (hq : 0 < q) (hα : 0 ≤ α)
    (hprev : (prev : ℝ) ≤ (fPrev : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (ePrev : ℝ))
    (ht : (t : ℝ) ≤ (ft : ℝ) + α * (et : ℝ))
    (hfp : l1 * fPrev + ft + l1 + L * c ≤ L * fCur)
    (heig : l1 * p * ePrev + q * et ≤ L * p * eCur) :
    (((l1 * prev + t + l1) / L + c : Nat) : ℝ) ≤
      (fCur : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (eCur : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hdiv : (((l1 * prev + t + l1) / L : Nat) : ℝ) ≤ ((l1 * prev + t + l1 : Nat) : ℝ) / (L : ℝ) :=
    nat_div_cast_le _ L hL
  have hfpR : (l1 : ℝ) * (fPrev : ℝ) + (ft : ℝ) + (l1 : ℝ) + (L : ℝ) * (c : ℝ) ≤ (L : ℝ) * (fCur : ℝ) := by
    exact_mod_cast hfp
  have heigR : (l1 : ℝ) * (p : ℝ) * (ePrev : ℝ) + (q : ℝ) * (et : ℝ) ≤ (L : ℝ) * (p : ℝ) * (eCur : ℝ) := by
    exact_mod_cast heig
  have hmul : (L : ℝ) * ((((l1 * prev + t + l1) / L + c : Nat) : ℝ)) ≤
      (l1 : ℝ) * (prev : ℝ) + (t : ℝ) + (l1 : ℝ) + (L : ℝ) * (c : ℝ) := by
    have h1 : ((((l1 * prev + t + l1) / L + c : Nat) : ℝ)) ≤
        ((l1 * prev + t + l1 : Nat) : ℝ) / (L : ℝ) + (c : ℝ) := by
      rw [Nat.cast_add]; linarith
    have h2 : (L : ℝ) * (((l1 * prev + t + l1 : Nat) : ℝ) / (L : ℝ) + (c : ℝ)) =
        (l1 : ℝ) * (prev : ℝ) + (t : ℝ) + (l1 : ℝ) + (L : ℝ) * (c : ℝ) := by
      rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hL_pos)]; push_cast; ring
    nlinarith
  have hcomb : (l1 : ℝ) * (prev : ℝ) + (t : ℝ) + (l1 : ℝ) + (L : ℝ) * (c : ℝ) ≤
      (L : ℝ) * ((fCur : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (eCur : ℝ)) := by
    have h1 : (l1 : ℝ) * (prev : ℝ) ≤ (l1 : ℝ) * ((fPrev : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (ePrev : ℝ)) :=
      mul_le_mul_of_nonneg_left hprev (Nat.cast_nonneg l1)
    have h2 : (α / (q : ℝ)) * ((l1 : ℝ) * (p : ℝ) * (ePrev : ℝ) + (q : ℝ) * (et : ℝ)) ≤
        (α / (q : ℝ)) * ((L : ℝ) * (p : ℝ) * (eCur : ℝ)) :=
      mul_le_mul_of_nonneg_left heigR (div_nonneg hα (le_of_lt hq_pos))
    have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    have hid1 : (l1 : ℝ) * ((fPrev : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (ePrev : ℝ)) + ((ft : ℝ) + α * (et : ℝ)) +
        (l1 : ℝ) + (L : ℝ) * (c : ℝ) =
        ((l1 : ℝ) * (fPrev : ℝ) + (ft : ℝ) + (l1 : ℝ) + (L : ℝ) * (c : ℝ)) +
        (α / (q : ℝ)) * ((l1 : ℝ) * (p : ℝ) * (ePrev : ℝ) + (q : ℝ) * (et : ℝ)) := by
      field_simp [hq_ne]; ring
    have hid2 : (L : ℝ) * (fCur : ℝ) + (α / (q : ℝ)) * ((L : ℝ) * (p : ℝ) * (eCur : ℝ)) =
        (L : ℝ) * ((fCur : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (eCur : ℝ)) := by
      field_simp [hq_ne]
    linarith
  nlinarith

private theorem reverseAux_singleton {α : Type _} (x : α) (xs : List α) :
    List.reverseAux [x] xs = x :: xs := rfl

private theorem reverseAux_nil_eq_reverse {α : Type _} (xs : List α) :
    List.reverseAux xs [] = xs.reverse := rfl

private theorem reverseAux_singleton_eq_reverse_cons {α : Type _} (xs : List α) (x : α) :
    List.reverseAux xs [x] = (x :: xs).reverse := rfl

private theorem gsTailRaw_perron (p q : Nat) (hq : 0 < q) (α : ℝ) (hα : 0 ≤ α) :
    ∀ (L : Nat) (cs : List Nat) (prev fPrev ePrev : Nat)
      (rest fRest eRest fs es : List Nat),
      cs.length < L →
      rest.length = fRest.length →
      rest.length = eRest.length →
      ListRealBound (prev :: rest) (fPrev :: fRest) (ePrev :: eRest) ((p : ℝ) / (q : ℝ) * α) →
      checkFPTail L cs fPrev fs = true →
      checkEigenTail p L cs ePrev es = true →
      ListRealBound (gsTailRaw L cs (prev :: rest))
        (List.reverseAux (fPrev :: fRest) fs)
        (List.reverseAux (ePrev :: eRest) es)
        ((p : ℝ) / (q : ℝ) * α)
  | _, [], prev, fPrev, ePrev, rest, fRest, eRest, fs, es, _, hlenF, hlenE, hacc, hfp, heig => by
    cases fs with
    | nil => simp [checkFPTail] at hfp
    | cons fLast fs' =>
      cases fs' with
      | cons _ _ => simp [checkFPTail] at hfp
      | nil =>
        cases es with
        | nil => simp [checkEigenTail] at heig
        | cons eLast es' =>
          cases es' with
          | cons _ _ => simp [checkEigenTail] at heig
          | nil =>
            unfold gsTailRaw
            rw [reverseAux_nil_eq_reverse, reverseAux_singleton_eq_reverse_cons,
              reverseAux_singleton_eq_reverse_cons]
            have hρ : 0 ≤ (p : ℝ) / (q : ℝ) * α := by positivity
            have h0 : ListRealBound (0 :: prev :: rest) (fLast :: fPrev :: fRest) (eLast :: ePrev :: eRest)
                ((p : ℝ) / (q : ℝ) * α) :=
              ListRealBound_cons (by simp; positivity) hacc
            exact ListRealBound_reverse hρ (by simp [hlenF]) (by simp [hlenE]) h0
  | L, c :: cs, prev, fPrev, ePrev, rest, fRest, eRest, fs, es, hlen, hlenF, hlenE, hacc, hfp, heig => by
    cases fs with
    | nil => simp [checkFPTail] at hfp
    | cons fCur fs' =>
      cases es with
      | nil => simp [checkEigenTail] at heig
      | cons eCur es' =>
        simp only [checkFPTail] at hfp
        split at hfp
        · rename_i hfp_step
          simp only [checkEigenTail] at heig
          split at heig
          · rename_i heig_step
            have hfp_nat : (L - 1) * fPrev + 0 + (L - 1) + L * c ≤ L * fCur := by
              have h := Nat.le_of_ble_eq_true hfp_step
              change ((L - 1) * fPrev + (L - 1)) + L * c ≤ L * fCur at h
              omega
            have heig_nat : (L - 1) * p * ePrev + q * 0 ≤ L * p * eCur := by
              have h := Nat.le_of_ble_eq_true heig_step
              change ((L - 1) * p) * ePrev ≤ (L * p) * eCur at h
              omega
            have hprev : (prev : ℝ) ≤ (fPrev : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (ePrev : ℝ) := by
              simpa [List.getD] using hacc 0
            have hval : ((((L - 1) * prev + 0 + (L - 1)) / L + c : Nat) : ℝ) ≤
                (fCur : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (eCur : ℝ) :=
              perron_step_real (by simp at hlen; omega) rfl hq hα hprev (by simp) hfp_nat heig_nat
            have hval' : ((Nat.add (Nat.div (Nat.add (Nat.mul (Nat.sub L 1) prev) (Nat.sub L 1)) L) c : Nat) : ℝ) ≤
                (fCur : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (eCur : ℝ) := by
              change ((((L - 1) * prev + (L - 1)) / L + c : Nat) : ℝ) ≤ _
              simpa [Nat.add_zero] using hval
            have hacc' := ListRealBound_cons hval' hacc
            simp only [gsTailRaw]
            exact gsTailRaw_perron p q hq α hα (Nat.sub L 1) cs _ fCur eCur
              (prev :: rest) (fPrev :: fRest) (ePrev :: eRest) fs' es'
              (by change cs.length < L - 1; simp at hlen; omega)
              (by simp [hlenF]) (by simp [hlenE]) hacc' hfp heig
          · simp at heig
        · simp at hfp

private theorem gsBulkRaw_perron (b b1 cBulk cTerm b1p bp p q : Nat) (tailC : List Nat)
    (hb : 1 ≤ b) (hb1 : b1 = b - 1) (hcTerm : cTerm = b1 + b * cBulk)
    (hb1p : b1p = b1 * p) (hbp : bp = b * p) (hq : 0 < q)
    (htail : tailC.length < b) (α : ℝ) (hα : 0 ≤ α) :
    ∀ (rem prev fPrev ePrev : Nat) (rest fRest eRest fs es sTail fTail eTail : List Nat),
      rest.length = fRest.length →
      rest.length = eRest.length →
      ListRealBound (prev :: rest) (fPrev :: fRest) (ePrev :: eRest) ((p : ℝ) / (q : ℝ) * α) →
      ListRealBound sTail fTail eTail α →
      checkFPBulk b b1 cTerm tailC rem fPrev fs fTail = true →
      checkEigenBulk b b1p bp q tailC rem ePrev es eTail = true →
      ListRealBound (gsTailRaw b tailC (gsBulkRaw b b1 cBulk rem sTail (prev :: rest)))
        (List.reverseAux (fPrev :: fRest) fs)
        (List.reverseAux (ePrev :: eRest) es)
        ((p : ℝ) / (q : ℝ) * α)
  | 0, prev, fPrev, ePrev, rest, fRest, eRest, fs, es, sTail, fTail, eTail,
      hlenF, hlenE, hacc, _, hfp, heig => by
    simp only [gsBulkRaw, checkFPBulk, checkEigenBulk] at hfp heig ⊢
    have hdiv : Nat.div bp b = p := by
      rw [hbp]; exact Nat.mul_div_cancel_left p (by omega)
    rw [hdiv] at heig
    exact gsTailRaw_perron p q hq α hα b tailC prev fPrev ePrev rest fRest eRest fs es
      htail hlenF hlenE hacc hfp heig
  | Nat.succ rem, prev, fPrev, ePrev, rest, fRest, eRest, fs, es, sTail, fTail, eTail,
      hlenF, hlenE, hacc, htailB, hfp, heig => by
    cases fs with
    | nil => simp [checkFPBulk] at hfp
    | cons fCur fs' =>
      cases fTail with
      | nil => simp [checkFPBulk] at hfp
      | cons ft fts =>
        cases es with
        | nil => simp [checkEigenBulk] at heig
        | cons eCur es' =>
          cases eTail with
          | nil => simp [checkEigenBulk] at heig
          | cons et ets =>
            simp only [checkFPBulk] at hfp
            split at hfp
            · rename_i hfp_step
              simp only [checkEigenBulk] at heig
              split at heig
              · rename_i heig_step
                have hfp_nat : b1 * fPrev + ft + b1 + b * cBulk ≤ b * fCur := by
                  have h := Nat.le_of_ble_eq_true hfp_step
                  change (b1 * fPrev + ft) + cTerm ≤ b * fCur at h
                  omega
                have heig_nat : b1 * p * ePrev + q * et ≤ b * p * eCur := by
                  have h := Nat.le_of_ble_eq_true heig_step
                  change b1p * ePrev + q * et ≤ bp * eCur at h
                  rw [hb1p, hbp] at h; exact h
                have hprev : (prev : ℝ) ≤ (fPrev : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (ePrev : ℝ) := by
                  simpa [List.getD] using hacc 0
                cases sTail with
                | nil =>
                  have hval : (((b1 * prev + 0 + b1) / b + cBulk : Nat) : ℝ) ≤
                      (fCur : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (eCur : ℝ) :=
                    perron_step_real (by omega) hb1 hq hα hprev (by simp; positivity) hfp_nat heig_nat
                  have hval' : ((Nat.add (Nat.div (Nat.add (Nat.mul b1 prev) b1) b) cBulk : Nat) : ℝ) ≤
                      (fCur : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (eCur : ℝ) := by
                    change (((b1 * prev + b1) / b + cBulk : Nat) : ℝ) ≤ _
                    simpa [Nat.add_zero] using hval
                  have hacc' := ListRealBound_cons hval' hacc
                  have htailB' : ListRealBound [] fts ets α := fun r => by simp [List.getD]; positivity
                  simp only [gsBulkRaw]
                  exact gsBulkRaw_perron b b1 cBulk cTerm b1p bp p q tailC hb hb1 hcTerm hb1p hbp hq htail α hα
                    rem _ fCur eCur (prev :: rest) (fPrev :: fRest) (ePrev :: eRest) fs' es' [] fts ets
                    (by simp [hlenF]) (by simp [hlenE]) hacc' htailB' hfp heig
                | cons t ts =>
                  have ht : (t : ℝ) ≤ (ft : ℝ) + α * (et : ℝ) := by
                    simpa [List.getD] using htailB 0
                  have hval : (((b1 * prev + t + b1) / b + cBulk : Nat) : ℝ) ≤
                      (fCur : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (eCur : ℝ) :=
                    perron_step_real (by omega) hb1 hq hα hprev ht hfp_nat heig_nat
                  have hval' : ((Nat.add (Nat.div (Nat.add (Nat.add (Nat.mul b1 prev) t) b1) b) cBulk : Nat) : ℝ) ≤
                      (fCur : ℝ) + ((p : ℝ) / (q : ℝ) * α) * (eCur : ℝ) := hval
                  have hacc' := ListRealBound_cons hval' hacc
                  have htailB' : ListRealBound ts fts ets α := fun r => by
                    simpa [List.getD] using htailB (r + 1)
                  simp only [gsBulkRaw]
                  exact gsBulkRaw_perron b b1 cBulk cTerm b1p bp p q tailC hb hb1 hcTerm hb1p hbp hq htail α hα
                    rem _ fCur eCur (prev :: rest) (fPrev :: fRest) (ePrev :: eRest) fs' es' ts fts ets
                    (by simp [hlenF]) (by simp [hlenE]) hacc' htailB' hfp heig
              · simp at heig
            · simp at hfp

private theorem mkTailCRaw_length (epsP : Nat) : ∀ b, 1 ≤ b → (mkTailCRaw epsP b).length = b - 1
  | 0, h => by omega
  | 1, _ => rfl
  | b' + 2, _ => by simp [mkTailCRaw, mkTailCRaw_length epsP (b' + 1) (by omega)]

private theorem gsPrimalTourEps_perron
    {s b epsP s_sub_b b1 cBulk cTerm b1p bp p q : Nat} {tailC : List Nat}
    {f0 e0 : Nat} {fTail eTail : List Nat}
    (hb : 1 ≤ b) (hbs : b ≤ s)
    (hsb : s_sub_b = s - b) (hb1 : b1 = b - 1)
    (hc : cBulk = lnGbHiLit180 b + epsP) (ht : tailC = mkTailCRaw epsP b)
    (hcTerm : cTerm = b1 + b * cBulk) (hb1p : b1p = b1 * p) (hbp : bp = b * p) (hq : 0 < q)
    (hfp : checkFPBulk b b1 cTerm tailC s_sub_b f0 fTail ((f0 :: fTail).drop b) = true)
    (heig : checkEigenBulk b b1p bp q tailC s_sub_b e0 eTail ((e0 :: eTail).drop b) = true)
    {S : List Nat} {α : ℝ} (hα : 0 ≤ α)
    (hS : ListRealBound S (f0 :: fTail) (e0 :: eTail) α) :
    ListRealBound (gsPrimalTourEps s b epsP S) (f0 :: fTail) (e0 :: eTail) ((p : ℝ) / (q : ℝ) * α) := by
  rw [gsPrimalTourEps_eq_raw hb hbs hsb hb1 hc ht S]
  unfold gsTourRaw
  have htail_len : tailC.length < b := by rw [ht, mkTailCRaw_length epsP b hb]; omega
  have hacc0 : ListRealBound [0] [f0] [e0] ((p : ℝ) / (q : ℝ) * α) := by
    intro r; cases r with
    | zero => simp [List.getD]; positivity
    | succ _ => simp [List.getD]
  have hres := gsBulkRaw_perron b b1 cBulk cTerm b1p bp p q tailC hb hb1 hcTerm hb1p hbp hq htail_len α hα
    s_sub_b 0 f0 e0 [] [] [] fTail eTail (S.drop b) ((f0 :: fTail).drop b) ((e0 :: eTail).drop b)
    rfl rfl hacc0 (ListRealBound_drop b hS) hfp heig
  rw [reverseAux_singleton, reverseAux_singleton] at hres
  exact hres

private theorem runPrimalTours_perron
    {s b epsP s_sub_b b1 cBulk cTerm b1p bp p q : Nat} {tailC : List Nat}
    {f0 e0 : Nat} {fTail eTail : List Nat}
    (hb : 1 ≤ b) (hbs : b ≤ s)
    (hsb : s_sub_b = s - b) (hb1 : b1 = b - 1)
    (hc : cBulk = lnGbHiLit180 b + epsP) (ht : tailC = mkTailCRaw epsP b)
    (hcTerm : cTerm = b1 + b * cBulk) (hb1p : b1p = b1 * p) (hbp : bp = b * p) (hq : 0 < q)
    (hfp : checkFPBulk b b1 cTerm tailC s_sub_b f0 fTail ((f0 :: fTail).drop b) = true)
    (heig : checkEigenBulk b b1p bp q tailC s_sub_b e0 eTail ((e0 :: eTail).drop b) = true) :
    ∀ (t : Nat) {S : List Nat} {α : ℝ}, 0 ≤ α →
      ListRealBound S (f0 :: fTail) (e0 :: eTail) α →
      ListRealBound (runPrimalTours s b epsP t S) (f0 :: fTail) (e0 :: eTail) (((p : ℝ) / (q : ℝ)) ^ t * α)
  | 0, _, _, _, hS => by simpa [runPrimalTours] using hS
  | t + 1, S, α, hα, hS => by
    unfold runPrimalTours
    have h1 := gsPrimalTourEps_perron hb hbs hsb hb1 hc ht hcTerm hb1p hbp hq hfp heig hα hS
    have h2 := runPrimalTours_perron hb hbs hsb hb1 hc ht hcTerm hb1p hbp hq hfp heig t (by positivity) h1
    have hpow : ((p : ℝ) / (q : ℝ)) ^ t * ((p : ℝ) / (q : ℝ) * α) = ((p : ℝ) / (q : ℝ)) ^ (t + 1) * α := by ring
    rwa [hpow] at h2

private def checkInitBound (D A : Nat) : List Nat → List Nat → List Nat → Bool
  | [], _, _ => true
  | s :: ss, f :: fs, e :: es =>
    match Nat.ble (Nat.mul D s) (Nat.add (Nat.mul D f) (Nat.mul A e)) with
    | true => checkInitBound D A ss fs es
    | false => false
  | _ :: _, _, _ => false

private theorem checkInitBound_sound {D A : Nat} (hD : 0 < D) :
    ∀ (S F E : List Nat), checkInitBound D A S F E = true →
      ListRealBound S F E ((A : ℝ) / (D : ℝ))
  | [], F, E, _ => fun r => by simp [List.getD]; positivity
  | s :: ss, f :: fs, e :: es, h => by
    simp only [checkInitBound] at h
    split at h
    · rename_i hstep
      have hnat : D * s ≤ D * f + A * e := Nat.le_of_ble_eq_true hstep
      have h0 : (s : ℝ) ≤ (f : ℝ) + ((A : ℝ) / (D : ℝ)) * (e : ℝ) := by
        have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
        have hR : (D : ℝ) * (s : ℝ) ≤ (D : ℝ) * (f : ℝ) + (A : ℝ) * (e : ℝ) := by exact_mod_cast hnat
        have hR2 : (D : ℝ) * (s : ℝ) ≤ (D : ℝ) * ((f : ℝ) + ((A : ℝ) / (D : ℝ)) * (e : ℝ)) := by
          rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hD_pos)]
          exact hR
        nlinarith
      exact ListRealBound_cons h0 (checkInitBound_sound hD ss fs es h)
    · simp at h
  | _ :: _, [], _, h => by simp [checkInitBound] at h
  | _ :: _, _ :: _, [], h => by simp [checkInitBound] at h

private def checkOutBound (D B : Nat) : List Nat → List Nat → List Nat → Bool
  | [], [], _ => true
  | f :: fs, e :: es, u :: us =>
    match Nat.ble (Nat.add (Nat.mul D f) (Nat.mul B e)) (Nat.mul D u) with
    | true => checkOutBound D B fs es us
    | false => false
  | _, _, _ => false

private theorem checkOutBound_sound {D B : Nat} (hD : 0 < D) :
    ∀ (F E U : List Nat), checkOutBound D B F E U = true →
      ∀ r, (F.getD r 0 : ℝ) + ((B : ℝ) / (D : ℝ)) * (E.getD r 0 : ℝ) ≤ (U.getD r 0 : ℝ)
  | [], [], U, _ => fun r => by simp [List.getD]
  | f :: fs, e :: es, u :: us, h => by
    simp only [checkOutBound] at h
    split at h
    · rename_i hstep
      have hnat : D * f + B * e ≤ D * u := Nat.le_of_ble_eq_true hstep
      have h0 : (f : ℝ) + ((B : ℝ) / (D : ℝ)) * (e : ℝ) ≤ (u : ℝ) := by
        have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
        have hR : (D : ℝ) * (f : ℝ) + (B : ℝ) * (e : ℝ) ≤ (D : ℝ) * (u : ℝ) := by exact_mod_cast hnat
        have hR2 : (D : ℝ) * ((f : ℝ) + ((B : ℝ) / (D : ℝ)) * (e : ℝ)) ≤ (D : ℝ) * (u : ℝ) := by
          rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hD_pos)]
          exact hR
        nlinarith
      intro r
      cases r with
      | zero => simpa [List.getD] using h0
      | succ r' => simpa [List.getD] using checkOutBound_sound hD fs es us h r'
    · simp at h
  | [], _ :: _, _, h => by simp [checkOutBound] at h
  | _ :: _, [], _, h => by simp [checkOutBound] at h
  | _ :: _, _ :: _, [], h => by simp [checkOutBound] at h

private theorem perron_stage_le
    {s b epsP s_sub_b b1 cBulk cTerm b1p bp p q D A B t : Nat} {tailC : List Nat}
    {f0 e0 : Nat} {fTail eTail S_in U : List Nat}
    (hb : 1 ≤ b) (hbs : b ≤ s)
    (hsb : s_sub_b = s - b) (hb1 : b1 = b - 1)
    (hc : cBulk = lnGbHiLit180 b + epsP) (ht : tailC = mkTailCRaw epsP b)
    (hcTerm : cTerm = b1 + b * cBulk) (hb1p : b1p = b1 * p) (hbp : bp = b * p)
    (hq : 0 < q) (hD : 0 < D)
    (hfp : checkFPBulk b b1 cTerm tailC s_sub_b f0 fTail ((f0 :: fTail).drop b) = true)
    (heig : checkEigenBulk b b1p bp q tailC s_sub_b e0 eTail ((e0 :: eTail).drop b) = true)
    (hinit : checkInitBound D A S_in (f0 :: fTail) (e0 :: eTail) = true)
    (hpow : A * p ^ t ≤ B * q ^ t)
    (hout : checkOutBound D B (f0 :: fTail) (e0 :: eTail) U = true) :
    ∀ r ≤ s, (runPrimalTours s b epsP t S_in).getD r 0 ≤ U.getD r 0 := by
  have hS0 := checkInitBound_sound hD S_in (f0 :: fTail) (e0 :: eTail) hinit
  have hSt := runPrimalTours_perron hb hbs hsb hb1 hc ht hcTerm hb1p hbp hq hfp heig t (by positivity) hS0
  have hcoef : ((p : ℝ) / (q : ℝ)) ^ t * ((A : ℝ) / (D : ℝ)) ≤ (B : ℝ) / (D : ℝ) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) ^ t := pow_pos (Nat.cast_pos.mpr hq) t
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hpowR : (A : ℝ) * (p : ℝ) ^ t ≤ (B : ℝ) * (q : ℝ) ^ t := by exact_mod_cast hpow
    rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (mul_pos hq_pos hD_pos) hD_pos]
    nlinarith
  have houtR := checkOutBound_sound hD (f0 :: fTail) (e0 :: eTail) U hout
  intro r _
  have h1 := hSt r
  have h2 : ((p : ℝ) / (q : ℝ)) ^ t * ((A : ℝ) / (D : ℝ)) * ((e0 :: eTail).getD r 0 : ℝ) ≤
      ((B : ℝ) / (D : ℝ)) * ((e0 :: eTail).getD r 0 : ℝ) :=
    mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
  have h3 := houtR r
  exact_mod_cast (show ((runPrimalTours s b epsP t S_in).getD r 0 : ℝ) ≤ (U.getD r 0 : ℝ) by linarith)

/-! ### Section 2: Pure-`Nat` Super-Fixed-Point Lemma for Stage 1 (`52 × 20`) -/

private theorem gsTailRaw_superFP :
    ∀ (L : Nat) (cs : List Nat) (prev fPrev : Nat) (rest fRest fs : List Nat),
      cs.length < L →
      rest.length = fRest.length →
      (∀ r, (prev :: rest).getD r 0 ≤ (fPrev :: fRest).getD r 0) →
      checkFPTail L cs fPrev fs = true →
      ∀ r, (gsTailRaw L cs (prev :: rest)).getD r 0 ≤ (List.reverseAux (fPrev :: fRest) fs).getD r 0
  | _, [], prev, fPrev, rest, fRest, fs, _, hlenF, hacc, hfp => by
    cases fs with
    | nil => simp [checkFPTail] at hfp
    | cons fLast fs' =>
      cases fs' with
      | cons _ _ => simp [checkFPTail] at hfp
      | nil =>
        unfold gsTailRaw
        rw [reverseAux_nil_eq_reverse, reverseAux_singleton_eq_reverse_cons]
        have haccR : ListRealBound (0 :: prev :: rest) (fLast :: fPrev :: fRest) (fLast :: fPrev :: fRest) 0 := by
          intro r
          cases r with
          | zero => simp [List.getD]
          | succ r' =>
            have hr := hacc r'
            simpa [List.getD] using (Nat.cast_le (α := ℝ).mpr hr)
        have hrev := ListRealBound_reverse (le_refl 0) (by simp [hlenF]) (by simp [hlenF]) haccR
        intro r
        have hr := hrev r
        simp only [zero_mul, add_zero] at hr
        exact_mod_cast hr
  | L, c :: cs, prev, fPrev, rest, fRest, fs, hlen, hlenF, hacc, hfp => by
    cases fs with
    | nil => simp [checkFPTail] at hfp
    | cons fCur fs' =>
      simp only [checkFPTail] at hfp
      split at hfp
      · rename_i hfp_step
        have hLpos : 0 < L := by simp at hlen; omega
        have hfp_nat : (L - 1) * fPrev + (L - 1) + L * c ≤ L * fCur := Nat.le_of_ble_eq_true hfp_step
        have hprev : prev ≤ fPrev := by simpa [List.getD] using hacc 0
        have hsum : (L - 1) * prev + (L - 1) + L * c ≤ L * fCur := by
          have := Nat.mul_le_mul_left (L - 1) hprev
          omega
        have hval : ((L - 1) * prev + (L - 1)) / L + c ≤ fCur := by
          rw [← Nat.add_mul_div_left _ _ hLpos]
          exact Nat.le_trans (Nat.div_le_div_right hsum) (by rw [Nat.mul_div_cancel_left _ hLpos])
        have hacc' : ∀ r, (Nat.add (Nat.div (Nat.add (Nat.mul (Nat.sub L 1) prev) (Nat.sub L 1)) L) c :: prev :: rest).getD r 0 ≤
            (fCur :: fPrev :: fRest).getD r 0 := by
          intro r; cases r with
          | zero => change ((L - 1) * prev + (L - 1)) / L + c ≤ fCur; exact hval
          | succ r' => simpa [List.getD] using hacc r'
        simp only [gsTailRaw]
        exact gsTailRaw_superFP (Nat.sub L 1) cs _ fCur (prev :: rest) (fPrev :: fRest) fs'
          (by change cs.length < L - 1; simp at hlen; omega) (by simp [hlenF]) hacc' hfp
      · simp at hfp

private theorem gsBulkRaw_superFP (b b1 cBulk cTerm : Nat) (tailC : List Nat)
    (hb : 1 ≤ b) (hb1 : b1 = b - 1) (hcTerm : cTerm = b1 + b * cBulk) (htail : tailC.length < b) :
    ∀ (rem prev fPrev : Nat) (rest fRest fs sTail fTail : List Nat),
      rest.length = fRest.length →
      (∀ r, (prev :: rest).getD r 0 ≤ (fPrev :: fRest).getD r 0) →
      (∀ r, sTail.getD r 0 ≤ fTail.getD r 0) →
      checkFPBulk b b1 cTerm tailC rem fPrev fs fTail = true →
      ∀ r, (gsTailRaw b tailC (gsBulkRaw b b1 cBulk rem sTail (prev :: rest))).getD r 0 ≤
        (List.reverseAux (fPrev :: fRest) fs).getD r 0
  | 0, prev, fPrev, rest, fRest, fs, _, _, hlenF, hacc, _, hfp => by
    simp only [gsBulkRaw, checkFPBulk] at hfp ⊢
    exact gsTailRaw_superFP b tailC prev fPrev rest fRest fs htail hlenF hacc hfp
  | Nat.succ rem, prev, fPrev, rest, fRest, fs, sTail, fTail, hlenF, hacc, htailLe, hfp => by
    cases fs with
    | nil => simp [checkFPBulk] at hfp
    | cons fCur fs' =>
      cases fTail with
      | nil => simp [checkFPBulk] at hfp
      | cons ft fts =>
        simp only [checkFPBulk] at hfp
        split at hfp
        · rename_i hfp_step
          have hbpos : 0 < b := by omega
          have hfp_nat : b1 * fPrev + ft + b1 + b * cBulk ≤ b * fCur := by
            have h := Nat.le_of_ble_eq_true hfp_step
            change (b1 * fPrev + ft) + cTerm ≤ b * fCur at h
            omega
          have hprev : prev ≤ fPrev := by simpa [List.getD] using hacc 0
          cases sTail with
          | nil =>
            have hsum : b1 * prev + b1 + b * cBulk ≤ b * fCur := by
              have := Nat.mul_le_mul_left b1 hprev
              omega
            have hval : (b1 * prev + b1) / b + cBulk ≤ fCur := by
              rw [← Nat.add_mul_div_left _ _ hbpos]
              exact Nat.le_trans (Nat.div_le_div_right hsum) (by rw [Nat.mul_div_cancel_left _ hbpos])
            have hacc' : ∀ r, (Nat.add (Nat.div (Nat.add (Nat.mul b1 prev) b1) b) cBulk :: prev :: rest).getD r 0 ≤
                (fCur :: fPrev :: fRest).getD r 0 := by
              intro r; cases r with
              | zero => change (b1 * prev + b1) / b + cBulk ≤ fCur; exact hval
              | succ r' => simpa [List.getD] using hacc r'
            simp only [gsBulkRaw]
            exact gsBulkRaw_superFP b b1 cBulk cTerm tailC hb hb1 hcTerm htail
              rem _ fCur (prev :: rest) (fPrev :: fRest) fs' [] fts
              (by simp [hlenF]) hacc' (fun r => by simp [List.getD]) hfp
          | cons t ts =>
            have ht : t ≤ ft := by simpa [List.getD] using htailLe 0
            have hsum : b1 * prev + t + b1 + b * cBulk ≤ b * fCur := by
              have := Nat.mul_le_mul_left b1 hprev
              omega
            have hval : (b1 * prev + t + b1) / b + cBulk ≤ fCur := by
              rw [← Nat.add_mul_div_left _ _ hbpos]
              exact Nat.le_trans (Nat.div_le_div_right hsum) (by rw [Nat.mul_div_cancel_left _ hbpos])
            have hacc' : ∀ r, (Nat.add (Nat.div (Nat.add (Nat.add (Nat.mul b1 prev) t) b1) b) cBulk :: prev :: rest).getD r 0 ≤
                (fCur :: fPrev :: fRest).getD r 0 := by
              intro r; cases r with
              | zero => change (b1 * prev + t + b1) / b + cBulk ≤ fCur; exact hval
              | succ r' => simpa [List.getD] using hacc r'
            have htailLe' : ∀ r, ts.getD r 0 ≤ fts.getD r 0 := fun r => by
              simpa [List.getD] using htailLe (r + 1)
            simp only [gsBulkRaw]
            exact gsBulkRaw_superFP b b1 cBulk cTerm tailC hb hb1 hcTerm htail
              rem _ fCur (prev :: rest) (fPrev :: fRest) fs' ts fts
              (by simp [hlenF]) hacc' htailLe' hfp
        · simp at hfp

private theorem runPrimalTours_mono_same {n β epsP : Nat} (hn : 2 ≤ n) (hβ2 : 2 ≤ β) (hβ180 : β ≤ 180) :
    ∀ (t : Nat) {S1 S2 : List Nat},
      (∀ r ≤ n, S1.getD r 0 ≤ S2.getD r 0) →
      ∀ r ≤ n, (runPrimalTours n β epsP t S1).getD r 0 ≤ (runPrimalTours n β epsP t S2).getD r 0
  | 0, _, _, hle => hle
  | t + 1, _, _, hle =>
    runPrimalTours_mono_same hn hβ2 hβ180 t
      (gsPrimalTourEps_mono hn (le_refl n) hβ2 hβ180 hle).2.2

private theorem runPrimalTours_superFP_of_one {n β epsP : Nat} (hn : 2 ≤ n) (hβ2 : 2 ≤ β) (hβ180 : β ≤ 180)
    {S : List Nat} (h1 : ∀ r ≤ n, (gsPrimalTourEps n β epsP S).getD r 0 ≤ S.getD r 0) :
    ∀ t r, r ≤ n → (runPrimalTours n β epsP t S).getD r 0 ≤ S.getD r 0
  | 0, _, _ => le_refl _
  | t + 1, r, hr =>
    Nat.le_trans
      (runPrimalTours_mono_same hn hβ2 hβ180 t h1 r hr)
      (runPrimalTours_superFP_of_one hn hβ2 hβ180 h1 t r hr)

private theorem runPrimalTours_add (k β epsP t1 t2 : Nat) (S : List Nat) :
    runPrimalTours k β epsP (t1 + t2) S = runPrimalTours k β epsP t2 (runPrimalTours k β epsP t1 S) := by
  induction t1 generalizing S with
  | zero => simp [runPrimalTours]
  | succ n ih => rw [Nat.succ_add, runPrimalTours, runPrimalTours, ih]

/-! ### Section 3: Witness Data -/

private def s0Lit : List Nat :=
[0, 2260669760, 4516287744, 6766853952, 9012368384, 11252831040, 13488241920, 15718601024, 17943908352, 20164163904,
  22379367680, 24589519680, 26794619904, 28994668352, 31189665024, 33379609920, 35564503040, 37744344384, 39919133952, 42088871744,
  44253557760, 46413192000, 48567774464, 50717305152, 52861784064, 55001211200, 57135586560, 59264910144, 61389181952, 63508401984,
  65622570240, 67731686720, 69835751424, 71934764352, 74028725504, 76117634880, 78201492480, 80280298304, 82354052352, 84422754624,
  86486405120, 88545003840, 90598550784, 92647045952, 94690489344, 96728880960, 98762220800, 100790508864, 102813745152, 104831929664,
  106845062400, 108853143360, 110856172544, 112854149952, 114847075584, 116834949440, 118817771520, 120795541824, 122768260352, 124735927104,
  126698542080, 128656105280, 130608616704, 132556076352, 134498484224, 136435840320, 138368144640, 140295397184, 142217597952, 144134746944,
  146046844160, 147953889600, 149855883264, 151752825152, 153644715264, 155531553600, 157413340160, 159290074944, 161161757952, 163028389184,
  164889968640, 166746496320, 168597972224, 170444396352, 172285768704, 174122089280, 175953358080, 177779575104, 179600740352, 181416853824,
  183227915520, 185033925440, 186834883584, 188630789952, 190421644544, 192207447360, 193988198400, 195763897664, 197534545152, 199300140864,
  201060684800, 202816176960, 204566617344, 206312005952, 208052342784, 209787627840, 211517861120, 213243042624, 214963172352, 216678250304,
  218388276480, 220093250880, 221793173504, 223488044352, 225177863424, 226862630720, 228542346240, 230217009984, 231886621952, 233551182144,
  235210690560, 236865147200, 238514552064, 240158905152, 241798206464, 243432456000, 245061653760, 246685799744, 248304893952, 249918936384,
  251527927040, 253131865920, 254730753024, 256324588352, 257913371904, 259497103680, 261075783680, 262649411904, 264217988352, 265781513024,
  267339985920, 268893407040, 270441776384, 271985093952, 273523359744, 275056573760, 276584736000, 278107846464, 279625905152, 281138912064,
  282646867200, 284149770560, 285647622144, 287140421952, 288628169984, 290110866240, 291588510720, 293061103424, 294528644352, 295991133504,
  297448570880, 298900956480, 300348290304, 301790572352, 303227802624, 304659981120, 306087107840, 307509182784, 308926205952, 310338177344,
  311745096960, 313146964800, 314543780864, 315935545152, 317322257664, 318703918400, 320080527360, 321452084544, 322818589952, 324180043584,
  325536445440, 326887795520, 328234093824, 329575340352, 330911535104, 332242678080, 333568769280, 334889808704, 336205796352, 337516732224,
  338822616320, 340123448640, 341419229184, 342709957952, 343995634944, 345276260160, 346551833600, 347822355264, 349087825152, 350348243264,
  351603609600, 352853924160, 354099186944, 355339397952, 356574557184, 357804664640, 359029720320, 360249724224, 361464676352, 362674576704,
  363879425280, 365079222080, 366273967104, 367463660352, 368648301824, 369827891520, 371002429440, 372171915584, 373336349952, 374495732544,
  375650063360, 376799342400, 377943569664, 379082745152, 380216868864, 381345940800, 382469960960, 383588929344, 384702845952, 385811710784,
  386915523840, 388014285120, 389107994624, 390196652352, 391280258304, 392358812480, 393432314880, 394500765504, 395564164352, 396622511424,
  397675806720, 398724050240, 399767241984, 400805381952, 401838470144, 402866506560, 403889491200, 404907424064, 405920305152, 406928134464,
  407930912000, 408928637760, 409921311744, 410908933952, 411891504384, 412869023040, 413841489920, 414808905024, 415771268352, 416728579904,
  417680839680, 418628047680, 419570203904, 420507308352, 421439361024, 422366361920, 423288311040, 424205208384, 425117053952, 426023847744,
  426925589760, 427822280000, 428713918464, 429600505152, 430482040064, 431358523200, 432229954560, 433096334144, 433957661952, 434813937984,
  435665162240, 436511334720, 437352455424, 438188524352, 439019541504, 439845506880, 440666420480, 441482282304, 442293092352, 443098850624,
  443899557120, 444695211840, 445485814784, 446271365952, 447051865344, 447827312960, 448597708800, 449363052864, 450123345152, 450878585664,
  451628774400, 452373911360, 453113996544, 453849029952, 454579011584, 455303941440, 456023819520, 456738645824, 457448420352, 458153143104,
  458852814080, 459547433280, 460237000704, 460921516352, 461600980224, 462275392320, 462944752640, 463609061184, 464268317952, 464922522944,
  465571676160, 466215777600, 466854827264, 467488825152, 468117771264, 468741665600, 469360508160, 469974298944, 470583037952, 471186725184,
  471785360640, 472378944320, 472967476224, 473550956352, 474129384704, 474702761280, 475271086080, 475834359104, 476392580352, 476945749824,
  477493867520, 478036933440, 478574947584, 479107909952, 479635820544, 480158679360, 480676486400, 481189241664, 481696945152, 482199596864,
  482697196800, 483189744960, 483677241344, 484159685952, 484637078784, 485109419840, 485576709120, 486038946624, 486496132352, 486948266304,
  487395348480, 487837378880, 488274357504, 488706284352, 489133159424, 489554982720, 489971754240, 490383473984, 490790141952, 491191758144,
  491588322560, 491979835200, 492366296064, 492747705152, 493124062464, 493495368000, 493861621760, 494222823744, 494578973952, 494930072384,
  495276119040, 495617113920, 495953057024, 496283948352, 496609787904, 496930575680, 497246311680, 497556995904, 497862628352, 498163209024,
  498458737920, 498749215040, 499034640384, 499315013952, 499590335744, 499860605760, 500125824000, 500385990464, 500641105152, 500891168064,
  501136179200, 501376138560, 501611046144, 501840901952, 502065705984, 502285458240, 502500158720, 502709807424, 502914404352, 503113949504,
  503308442880, 503497884480, 503682274304, 503861612352, 504035898624, 504205133120, 504369315840, 504528446784, 504682525952, 504831553344,
  504975528960, 505114452800, 505248324864, 505377145152, 505500913664, 505619630400, 505733295360, 505841908544, 505945469952, 506043979584,
  506137437440, 506225843520, 506309197824, 506387500352, 506460751104, 506528950080, 506592097280, 506650192704, 506703236352, 506751228224,
  506794168320, 506832056640, 506864893184, 506892677952, 506915410944, 506933092160, 506945721600, 506953299264, 506955825152, 506953299264,
  506945721600, 506933092160, 506915410944, 506892677952, 506864893184, 506832056640, 506794168320, 506751228224, 506703236352, 506650192704,
  506592097280, 506528950080, 506460751104, 506387500352, 506309197824, 506225843520, 506137437440, 506043979584, 505945469952, 505841908544,
  505733295360, 505619630400, 505500913664, 505377145152, 505248324864, 505114452800, 504975528960, 504831553344, 504682525952, 504528446784,
  504369315840, 504205133120, 504035898624, 503861612352, 503682274304, 503497884480, 503308442880, 503113949504, 502914404352, 502709807424,
  502500158720, 502285458240, 502065705984, 501840901952, 501611046144, 501376138560, 501136179200, 500891168064, 500641105152, 500385990464,
  500125824000, 499860605760, 499590335744, 499315013952, 499034640384, 498749215040, 498458737920, 498163209024, 497862628352, 497556995904,
  497246311680, 496930575680, 496609787904, 496283948352, 495953057024, 495617113920, 495276119040, 494930072384, 494578973952, 494222823744,
  493861621760, 493495368000, 493124062464, 492747705152, 492366296064, 491979835200, 491588322560, 491191758144, 490790141952, 490383473984,
  489971754240, 489554982720, 489133159424, 488706284352, 488274357504, 487837378880, 487395348480, 486948266304, 486496132352, 486038946624,
  485576709120, 485109419840, 484637078784, 484159685952, 483677241344, 483189744960, 482697196800, 482199596864, 481696945152, 481189241664,
  480676486400, 480158679360, 479635820544, 479107909952, 478574947584, 478036933440, 477493867520, 476945749824, 476392580352, 475834359104,
  475271086080, 474702761280, 474129384704, 473550956352, 472967476224, 472378944320, 471785360640, 471186725184, 470583037952, 469974298944,
  469360508160, 468741665600, 468117771264, 467488825152, 466854827264, 466215777600, 465571676160, 464922522944, 464268317952, 463609061184,
  462944752640, 462275392320, 461600980224, 460921516352, 460237000704, 459547433280, 458852814080, 458153143104, 457448420352, 456738645824,
  456023819520, 455303941440, 454579011584, 453849029952, 453113996544, 452373911360, 451628774400, 450878585664, 450123345152, 449363052864,
  448597708800, 447827312960, 447051865344, 446271365952, 445485814784, 444695211840, 443899557120, 443098850624, 442293092352, 441482282304,
  440666420480, 439845506880, 439019541504, 438188524352, 437352455424, 436511334720, 435665162240, 434813937984, 433957661952, 433096334144,
  432229954560, 431358523200, 430482040064, 429600505152, 428713918464, 427822280000, 426925589760, 426023847744, 425117053952, 424205208384,
  423288311040, 422366361920, 421439361024, 420507308352, 419570203904, 418628047680, 417680839680, 416728579904, 415771268352, 414808905024,
  413841489920, 412869023040, 411891504384, 410908933952, 409921311744, 408928637760, 407930912000, 406928134464, 405920305152, 404907424064,
  403889491200, 402866506560, 401838470144, 400805381952, 399767241984, 398724050240, 397675806720, 396622511424, 395564164352, 394500765504,
  393432314880, 392358812480, 391280258304, 390196652352, 389107994624, 388014285120, 386915523840, 385811710784, 384702845952, 383588929344,
  382469960960, 381345940800, 380216868864, 379082745152, 377943569664, 376799342400, 375650063360, 374495732544, 373336349952, 372171915584,
  371002429440, 369827891520, 368648301824, 367463660352, 366273967104, 365079222080, 363879425280, 362674576704, 361464676352, 360249724224,
  359029720320, 357804664640, 356574557184, 355339397952, 354099186944, 352853924160, 351603609600, 350348243264, 349087825152, 347822355264,
  346551833600, 345276260160, 343995634944, 342709957952, 341419229184, 340123448640, 338822616320, 337516732224, 336205796352, 334889808704,
  333568769280, 332242678080, 330911535104, 329575340352, 328234093824, 326887795520, 325536445440, 324180043584, 322818589952, 321452084544,
  320080527360, 318703918400, 317322257664, 315935545152, 314543780864, 313146964800, 311745096960, 310338177344, 308926205952, 307509182784,
  306087107840, 304659981120, 303227802624, 301790572352, 300348290304, 298900956480, 297448570880, 295991133504, 294528644352, 293061103424,
  291588510720, 290110866240, 288628169984, 287140421952, 285647622144, 284149770560, 282646867200, 281138912064, 279625905152, 278107846464,
  276584736000, 275056573760, 273523359744, 271985093952, 270441776384, 268893407040, 267339985920, 265781513024, 264217988352, 262649411904,
  261075783680, 259497103680, 257913371904, 256324588352, 254730753024, 253131865920, 251527927040, 249918936384, 248304893952, 246685799744,
  245061653760, 243432456000, 241798206464, 240158905152, 238514552064, 236865147200, 235210690560, 233551182144, 231886621952, 230217009984,
  228542346240, 226862630720, 225177863424, 223488044352, 221793173504, 220093250880, 218388276480, 216678250304, 214963172352, 213243042624,
  211517861120, 209787627840, 208052342784, 206312005952, 204566617344, 202816176960, 201060684800, 199300140864, 197534545152, 195763897664,
  193988198400, 192207447360, 190421644544, 188630789952, 186834883584, 185033925440, 183227915520, 181416853824, 179600740352, 177779575104,
  175953358080, 174122089280, 172285768704, 170444396352, 168597972224, 166746496320, 164889968640, 163028389184, 161161757952, 159290074944,
  157413340160, 155531553600, 153644715264, 151752825152, 149855883264, 147953889600, 146046844160, 144134746944, 142217597952, 140295397184,
  138368144640, 136435840320, 134498484224, 132556076352, 130608616704, 128656105280, 126698542080, 124735927104, 122768260352, 120795541824,
  118817771520, 116834949440, 114847075584, 112854149952, 110856172544, 108853143360, 106845062400, 104831929664, 102813745152, 100790508864,
  98762220800, 96728880960, 94690489344, 92647045952, 90598550784, 88545003840, 86486405120, 84422754624, 82354052352, 80280298304,
  78201492480, 76117634880, 74028725504, 71934764352, 69835751424, 67731686720, 65622570240, 63508401984, 61389181952, 59264910144,
  57135586560, 55001211200, 52861784064, 50717305152, 48567774464, 46413192000, 44253557760, 42088871744, 39919133952, 37744344384,
  35564503040, 33379609920, 31189665024, 28994668352, 26794619904, 24589519680, 22379367680, 20164163904, 17943908352, 15718601024,
  13488241920, 11252831040, 9012368384, 6766853952, 4516287744, 2260669760, 0]

private def tailC_130_1024 : List Nat :=
[46408076, 46292180, 46186112, 46068677, 45934212, 45809538, 45683941, 45651022, 45446577, 45323821,
  45200160, 45075581, 44950070, 44823613, 44696196, 44567805, 44432522, 44302089, 44170634, 44038141,
  43904594, 43769975, 43628077, 43491213, 43353223, 43214101, 43073803, 42925855, 42783116, 42639166,
  42493957, 42347480, 42199713, 42050634, 41900218, 41741515, 41588289, 41433652, 41277576, 41120034,
  40961000, 40888219, 40888219, 40712221, 40549254, 40369660, 40188107, 40019944, 39834547, 39647093,
  39552560, 39361911, 39169056, 38973974, 38776581, 38576838, 38374705, 38187242, 37980314, 37770820,
  37558659, 37361798, 37144367, 36924101, 36719606, 36493634, 36322151, 36110138, 35875749, 35638060,
  35396934, 35152292, 34924886, 34673212, 34417704, 34158267, 33894734, 33649475, 33377784, 33101598,
  32820789, 32569502, 32297784, 31969339, 31689241, 31391890, 31066671, 30776340, 30436138, 30140935,
  29782515, 29455427, 29111036, 28757464, 28400016, 28030905, 27649326, 27262270, 26865667, 26459253,
  26044455, 25613456, 25195102, 24739803, 24271054, 23788058, 23289655, 22774482, 22242139, 21690187,
  21118169, 20523786, 19916684, 19269078, 18592421, 17883913, 17139811, 16356044, 15528408, 14650881,
  13721208, 12719931, 11643102, 10477479, 9205217, 7805231, 6243849, 4480664, 2456062]

private def tailC_169_44000 : List Nat :=
[50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153, 49829983, 49735283, 49640045,
  49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762, 48839834, 48739360, 48647499,
  48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395, 47816652, 47704974, 47602348,
  47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293, 46685646, 46566144, 46451052,
  46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998, 45489553, 45366797, 45243136,
  45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065, 44213610, 44081117, 43947570,
  43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831, 42826092, 42682142, 42536933,
  42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628, 41320552, 41163010, 41003976,
  40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920, 39877523, 39690069, 39595536,
  39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218, 38023290, 37813796, 37601635,
  37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114, 35918725, 35681036, 35439910,
  35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451, 33420760, 33144574, 32863765,
  32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316, 30479114, 30183911, 29825491,
  29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246, 26908643, 26502229, 26087431,
  25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458, 22285115, 21733163, 21161145,
  20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020, 15571384, 14693857, 13764184,
  12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640, 2499038]

private def tailC_170_44000 : List Nat :=
[50416069, 50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153, 49829983, 49735283,
  49640045, 49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762, 48839834, 48739360,
  48647499, 48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395, 47816652, 47704974,
  47602348, 47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293, 46685646, 46566144,
  46451052, 46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998, 45489553, 45366797,
  45243136, 45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065, 44213610, 44081117,
  43947570, 43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831, 42826092, 42682142,
  42536933, 42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628, 41320552, 41163010,
  41003976, 40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920, 39877523, 39690069,
  39595536, 39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218, 38023290, 37813796,
  37601635, 37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114, 35918725, 35681036,
  35439910, 35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451, 33420760, 33144574,
  32863765, 32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316, 30479114, 30183911,
  29825491, 29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246, 26908643, 26502229,
  26087431, 25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458, 22285115, 21733163,
  21161145, 20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020, 15571384, 14693857,
  13764184, 12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640, 2499038]

private def tailC_171_44000 : List Nat :=
[50505050, 50416069, 50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153, 49829983,
  49735283, 49640045, 49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762, 48839834,
  48739360, 48647499, 48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395, 47816652,
  47704974, 47602348, 47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293, 46685646,
  46566144, 46451052, 46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998, 45489553,
  45366797, 45243136, 45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065, 44213610,
  44081117, 43947570, 43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831, 42826092,
  42682142, 42536933, 42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628, 41320552,
  41163010, 41003976, 40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920, 39877523,
  39690069, 39595536, 39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218, 38023290,
  37813796, 37601635, 37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114, 35918725,
  35681036, 35439910, 35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451, 33420760,
  33144574, 32863765, 32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316, 30479114,
  30183911, 29825491, 29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246, 26908643,
  26502229, 26087431, 25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458, 22285115,
  21733163, 21161145, 20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020, 15571384,
  14693857, 13764184, 12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640, 2499038]

private def tailC_172_44000 : List Nat :=
[50593546, 50505050, 50416069, 50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153,
  49829983, 49735283, 49640045, 49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762,
  48839834, 48739360, 48647499, 48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395,
  47816652, 47704974, 47602348, 47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293,
  46685646, 46566144, 46451052, 46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998,
  45489553, 45366797, 45243136, 45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065,
  44213610, 44081117, 43947570, 43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831,
  42826092, 42682142, 42536933, 42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628,
  41320552, 41163010, 41003976, 40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920,
  39877523, 39690069, 39595536, 39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218,
  38023290, 37813796, 37601635, 37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114,
  35918725, 35681036, 35439910, 35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451,
  33420760, 33144574, 32863765, 32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316,
  30479114, 30183911, 29825491, 29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246,
  26908643, 26502229, 26087431, 25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458,
  22285115, 21733163, 21161145, 20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020,
  15571384, 14693857, 13764184, 12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640,
  2499038]

private def sStar130 : List Nat :=
[0, 322615299, 644511093, 965687381, 1286144164, 1605881442, 1924899215, 2243197483, 2560776246, 2877635503,
  3193775255, 3509195503, 3823896246, 4137877484, 4451139217, 4763681445, 5075504168, 5386607387, 5696991101, 6006655310,
  6315600015, 6623825215, 6931330911, 7238117102, 7544183789, 7849530972, 8154158650, 8458066824, 8761255494, 9063724659,
  9365474320, 9666504477, 9966815130, 10266406279, 10565277924, 10863430064, 11160862700, 11457575832, 11753569460, 12048843584,
  12343398204, 12637233320, 12930348932, 13222745040, 13514421644, 13805378744, 14095616339, 14385134430, 14673933017, 14962012100,
  15249371679, 15536011753, 15821932323, 16107133388, 16391614949, 16675377005, 16958419557, 17240742604, 17522346146, 17803230184,
  18083394717, 18362839745, 18641565268, 18919571286, 19196857798, 19473424805, 19749272307, 20024400303, 20298808794, 20572497779,
  20845467258, 21117717231, 21389247698, 21660058659, 21930150114, 22199522063, 22468174506, 22736107442, 23003320872, 23269814795,
  23535589211, 23800644121, 24064979524, 24328595420, 24591491809, 24853668690, 25115126064, 25375863931, 25635882291, 25895181143,
  26153760488, 26411620326, 26668760656, 26925181479, 27180882794, 27435864601, 27690126901, 27943669693, 28196492978, 28448596755,
  28699981025, 28950645788, 29200591043, 29449816791, 29698323032, 29946109766, 30193176993, 30439524713, 30685152926, 30930061632,
  31174250832, 31417720526, 31660470713, 31902501394, 32143812570, 32384404240, 32624276405, 32863429064, 33101862218, 33339575868,
  33576570013, 33812844654, 34048399791, 34283235424, 34517351554, 34750748180, 34983425303, 35215382924, 35446621042, 35677139658,
  35906938772, 36136018384, 36364378495, 36592019105, 36818940214, 37045141822, 37270623930, 37495386537, 37719429644, 37942753251,
  38165357359, 38387241967, 38608407076, 38828852685, 39048578795, 39267585406, 39485872518, 39703440131, 39920288244, 40136416858,
  40351825973, 40566515589, 40780485706, 40993736324, 41206267442, 41418079060, 41629171179, 41839543798, 42049196916, 42258130534,
  42466344651, 42673839267, 42880614382, 43086669995, 43292006106, 43496622715, 43700519821, 43903697424, 44106155523, 44307894118,
  44508913209, 44709212795, 44908792875, 45107653449, 45305794517, 45503216077, 45699918130, 45895900675, 46091163711, 46285707238,
  46479531255, 46672635761, 46865020756, 47056686240, 47247632212, 47437858671, 47627365617, 47816153050, 48004220969, 48191569373,
  48378198262, 48564107635, 48749297492, 48933767833, 49117518657, 49300549964, 49482861754, 49664454026, 49845326780, 50025480016,
  50204913733, 50383627931, 50561622611, 50738897772, 50915453414, 51091289537, 51266406142, 51440803228, 51614480795, 51787438844,
  51959677375, 52131196388, 52301995884, 52472075863, 52641436326, 52810077273, 52977998704, 53145200621, 53311683024, 53477445914,
  53642489291, 53806813157, 53970417512, 54133302357, 54295467694, 54456913523, 54617639846, 54777646663, 54936933976, 55095501787,
  55253350096, 55410478905, 55566888216, 55722578029, 55877548347, 56031799170, 56185330501, 56338142341, 56490234691, 56641607553,
  56792260928, 56942194818, 57091409225, 57239904150, 57387679594, 57534735559, 57681072047, 57826689058, 57971586594, 58115764656,
  58259223246, 58401962364, 58543982011, 58685282188, 58825862896, 58965724135, 59104865906, 59243288208, 59380991042, 59517974408,
  59654238305, 59789782733, 59924607692, 60058713180, 60192099197, 60324765742, 60456712813, 60587940409, 60718448528, 60848237168,
  60977306328, 61105656006, 61233286199, 61360196905, 61486388122, 61611859847, 61736612077, 61860644810, 61983958043, 62106551773,
  62228425997, 62349580712, 62470015914, 62589731601, 62708727769, 62827004415, 62944561536, 63061399128, 63177517188, 63292915713,
  63407594700, 63521554145, 63634794045, 63747314397, 63859115198, 63970196445, 64080558135, 64190200266, 64299122834, 64407325837,
  64514809273, 64621573140, 64727617435, 64832942156, 64937547302, 65041432871, 65144598861, 65247045272, 65348772102, 65449779350,
  65550067016, 65649635100, 65748483601, 65846612520, 65944021857, 66040711613, 66136681788, 66231932384, 66326463403, 66420274845,
  66513366713, 66605739010, 66697391737, 66788324898, 66878538496, 66968032534, 67056807016, 67144861945, 67232197326, 67318813164,
  67404709463, 67489886228, 67574343465, 67658081179, 67741099376, 67823398061, 67904977242, 67985836924, 68065977115, 68145397821,
  68224099050, 68302080808, 68379343103, 68455885943, 68531709335, 68606813288, 68681197809, 68754862906, 68827808587, 68900034861,
  68971541735, 69042329217, 69112397316, 69181746039, 69250375395, 69318285391, 69385476034, 69451947332, 69517699293, 69582731923,
  69647045228, 69710639215, 69773513890, 69835669258, 69897105324, 69957822092, 70017819566, 70077097749, 70135656644, 70193496253,
  70250616576, 70307017613, 70362699363, 70417661824, 70471904993, 70525428865, 70578233435, 70630318695, 70681684637, 70732331251,
  70782258524, 70831466443, 70879954993, 70927724157, 70974773918, 71021104257, 71066715155, 71111606592, 71155778546, 71199230996,
  71241963921, 71283977298, 71325271104, 71365845318, 71405699916, 71444834877, 71483250178, 71520945797, 71557921713, 71594177905,
  71629714352, 71664531034, 71698627932, 71732005027, 71764662301, 71796599738, 71827817321, 71858315035, 71888092866, 71917150802,
  71945488830, 71973106940, 72000005122, 72026183368, 72051641671, 72076380025, 72100398426, 72123696871, 72146275358, 72168133887,
  72189272459, 72209691076, 72229389743, 72248368465, 72266627249, 72284166104, 72300985040, 72317084068, 72332463202, 72347122457,
  72361061848, 72374281394, 72386781113, 72398561026, 72409621155, 72419961523, 72429582155, 72438483076, 72446664314, 72454125896,
  72460867853, 72466890214, 72472193012, 72476776279, 72480640048, 72483784354, 72486209233, 72487914720, 72488900852, 72489167667,
  72488715203, 72487543498, 72485652592, 72483042524, 72479713333, 72475665059, 72470897743, 72465411424, 72459206142, 72452281936,
  72444638846, 72436276911, 72427196169, 72417396658, 72406878415, 72395641477, 72383685878, 72371011653, 72357618835, 72343507455,
  72328677543, 72313129127, 72296862234, 72279876889, 72262173114, 72243750929, 72224610352, 72204751398, 72184174079, 72162878404,
  72140864379, 72118132007, 72094681286, 72070512212, 72045624776, 72020018965, 71993694761, 71966652141, 71938891077, 71910411536,
  71881213480, 71851296863, 71820661635, 71789307738, 71757235107, 71724443670, 71690933347, 71656704049, 71621755680, 71586088133,
  71549701292, 71512595031, 71474769213, 71436223689, 71396958297, 71356972863, 71316267199, 71274841100, 71232694346, 71189826698,
  71146237937, 71101927860, 71056896283, 71011143037, 70964667970, 70917470945, 70869551846, 70820910568, 70771547020, 70721461126,
  70670652824, 70619122065, 70566868814, 70513893049, 70460194760, 70405773949, 70350630629, 70294764826, 70238176575, 70180865924,
  70122832929, 70064077656, 70004600181, 69944400590, 69883478976, 69821835441, 69759470095, 69696383055, 69632574446, 69568044400,
  69502793056, 69436820558, 69370127056, 69302712706, 69234577670, 69165722112, 69096146203, 69025850118, 68954834034, 68883098133,
  68810642604, 68737467650, 68663573474, 68588960280, 68513628274, 68437577662, 68360808650, 68283321445, 68205116251, 68126193278,
  68046552734, 67966194825, 67885119754, 67803327722, 67720818927, 67637593564, 67553651824, 67468993894, 67383619957, 67297530191,
  67210724770, 67123203862, 67034967629, 66946016227, 66856349807, 66765968514, 66674872487, 66583061857, 66490536747, 66397297270,
  66303343530, 66208675623, 66113293634, 66017197636, 65920387693, 65822863856, 65724626166, 65625674649, 65526009321, 65425630181,
  65324537218, 65222730407, 65120209704, 65016975052, 64913026377, 64808363586, 64702986572, 64596895206, 64490089344, 64382568819,
  64274333445, 64165383016, 64055717302, 63945336051, 63834238988, 63722425813, 63609896200, 63496649797, 63382686225, 63268005075,
  63152605909, 63036488260, 62919651627, 62802095477, 62683819240, 62564822310, 62445104042, 62324663751, 62203500711, 62081614151,
  61959003253, 61835667152, 61711604931, 61586815619, 61461298188, 61335051549, 61208074548, 61080365962, 60951924495, 60822748773,
  60692837337, 60562188635, 60430801016, 60298672720, 60165801864, 60032186432, 59897824254, 59762712986, 59626850074, 59490237640,
  59352877852, 59214772758, 59075924245, 58936334245, 58796004654, 58654938051, 58513135654, 58370599290, 58227330748, 58083331781,
  57938604102, 57793149390, 57646969284, 57500065387, 57352439219, 57204092307, 57055026142, 56905242177, 56754741826, 56603526466,
  56451597387, 56298955891, 56145603240, 55991540659, 55836769333, 55681290359, 55525104845, 55368213860, 55210618434, 55052319557,
  54893318180, 54733615213, 54573211527, 54412107898, 54250305117, 54087803931, 53924605048, 53760709134, 53596116813, 53430829342,
  53264848494, 53098174633, 52930808195, 52762749457, 52593998651, 52424556082, 52254421891, 52083596173, 51912079708, 51739872492,
  51566974473, 51393385551, 51219105578, 51044134356, 50868471637, 50692117255, 50515070859, 50337332045, 50158900358, 49979775425,
  49799956680, 49619443501, 49438235354, 49256331501, 49073731588, 48890434903, 48706440523, 48521747463, 48336354673, 48150261038,
  47963465539, 47775966925, 47587763877, 47398855004, 47209238843, 47018914028, 46827878942, 46636131891, 46443671098, 46250494969,
  46056601696, 45861988983, 45666654864, 45470597184, 45273813519, 45076301662, 44878058962, 44679083059, 44479371040, 44278920176,
  44077727540, 43875790065, 43673104587, 43469667778, 43265476141, 43060526060, 42854813764, 42648335325, 42441086660, 42233063471,
  42024261460, 41814675938, 41604302007, 41393134549, 41181168209, 40968397380, 40754816193, 40540418488, 40325197803, 40109147347,
  39892260062, 39674528391, 39455944361, 39236499544, 39016185011, 38794991281, 38572908266, 38349925198, 38126030578, 37901211990,
  37675456026, 37448748136, 37221072424, 36992411403, 36762745632, 36532053266, 36300309396, 36067484324, 35834183604, 35600415158,
  35366165607, 35131415966, 34896174178, 34660437361, 34424296211, 34187576427, 33950358296, 33712638805, 33474414902, 33235683491,
  32996441435, 32756685551, 32516412614, 32275613448, 32034290641, 31792440824, 31550060581, 31307146444, 31063694893, 30819696167,
  30575152838, 30330061224, 30084417601, 29838218159, 29591452577, 29344123414, 29096226706, 28847758397, 28598714380, 28349090478,
  28098882449, 27848085976, 27596689745, 27344696230, 27092100892, 26838899112, 26585086190, 26330657345, 26075695483, 25820268982,
  25564196504, 25307487661, 25050122174, 24792094542, 24533414553, 24274061119, 24014028447, 23753405653, 23492091545, 23230079942,
  22967364568, 22703938985, 22439796638, 22174930849, 21909351916, 21643035677, 21375975010, 21108162599, 20839608998, 20570288528,
  20300193399, 20029334319, 19757684350, 19485292685, 19212112464, 18938115433, 18663292586, 18387634645, 18111132114, 17833796103,
  17555595701, 17276520626, 16996560338, 16715703956, 16433962792, 16151302831, 15867712218, 15583178764, 15297724211, 15011319409,
  14723898975, 14435503457, 14146106383, 13855670638, 13564222081, 13271700552, 12978141475, 12683470455, 12387708692, 12090827395,
  11792805742, 11493627822, 11193269362, 10891704885, 10588915493, 10284877552, 9979566563, 9672958801, 9365021955, 9055751989,
  8745093572, 8433014875, 8119482339, 7804460231, 7487910357, 7169792936, 6850064413, 6528679363, 6205588447, 5880750219,
  5554092815, 5225554436, 4895068055, 4562560149, 4227950029, 3891149269, 3552059309, 3210574587, 2866564010, 2519886612,
  2170380291, 1817855461, 1462089601, 1102811051, 739688032, 372300079, 0]

private def eVec130 : List Nat :=
[0, 4402896, 8801009, 13194290, 17582687, 21966152, 26344635, 30718085, 35086454, 39449693,
  43807751, 48160580, 52508130, 56850353, 61187200, 65518623, 69844572, 74165000, 78479858, 82789097,
  87092670, 91390529, 95682626, 99968914, 104249344, 108523869, 112792443, 117055017, 121311545, 125561980,
  129806274, 134044382, 138276257, 142501852, 146721121, 150934018, 155140496, 159340510, 163534015, 167720963,
  171901311, 176075012, 180242021, 184402294, 188555784, 192702448, 196842240, 200975117, 205101032, 209219943,
  213331805, 217436574, 221534205, 225624656, 229707883, 233783841, 237852489, 241913781, 245967677, 250014131,
  254053102, 258084548, 262108424, 266124690, 270133302, 274134220, 278127400, 282112800, 286090380, 290060098,
  294021912, 297975781, 301921664, 305859520, 309789309, 313710988, 317624519, 321529860, 325426972, 329315814,
  333196346, 337068529, 340932322, 344787687, 348634584, 352472974, 356302818, 360124077, 363936711, 367740684,
  371535955, 375322487, 379100242, 382869181, 386629268, 390380463, 394122730, 397856031, 401580328, 405295586,
  409001767, 412698833, 416386750, 420065479, 423734985, 427395231, 431046182, 434687802, 438320054, 441942904,
  445556317, 449160256, 452754686, 456339574, 459914884, 463480581, 467036631, 470583000, 474119654, 477646558,
  481163680, 484670984, 488168439, 491656009, 495133663, 498601368, 502059089, 505506796, 508944454, 512372033,
  515789499, 519196820, 522593966, 525980903, 529357601, 532724027, 536080152, 539425943, 542761370, 546086403,
  549401009, 552705160, 555998825, 559281973, 562554575, 565816601, 569068022, 572308808, 575538929, 578758358,
  581967064, 585165018, 588352194, 591528561, 594694092, 597848758, 600992532, 604125386, 607247292, 610358222,
  613458151, 616547049, 619624892, 622691651, 625747299, 628791812, 631825162, 634847323, 637858270, 640857976,
  643846417, 646823566, 649789398, 652743888, 655687012, 658618745, 661539061, 664447937, 667345349, 670231271,
  673105682, 675968555, 678819869, 681659600, 684487724, 687304219, 690109061, 692902229, 695683698, 698453448,
  701211455, 703957699, 706692156, 709414805, 712125626, 714824595, 717511693, 720186899, 722850191, 725501549,
  728140952, 730768380, 733383813, 735987231, 738578615, 741157944, 743725199, 746280362, 748823412, 751354331,
  753873100, 756379701, 758874115, 761356324, 763826310, 766284055, 768729542, 771162752, 773583669, 775992275,
  778388553, 780772487, 783144060, 785503255, 787850056, 790184446, 792506411, 794815934, 797112999, 799397591,
  801669695, 803929295, 806176377, 808410926, 810632928, 812842367, 815039230, 817223503, 819395171, 821554221,
  823700640, 825834414, 827955530, 830063974, 832159735, 834242799, 836313153, 838370787, 840415686, 842447840,
  844467236, 846473863, 848467709, 850448764, 852417015, 854372452, 856315064, 858244841, 860161772, 862065847,
  863957055, 865835387, 867700833, 869553384, 871393029, 873219760, 875033568, 876834443, 878622378, 880397363,
  882159389, 883908450, 885644536, 887367641, 889077755, 890774872, 892458984, 894130084, 895788165, 897433221,
  899065243, 900684227, 902290165, 903883052, 905462881, 907029647, 908583343, 910123965, 911651507, 913165964,
  914667331, 916155604, 917630776, 919092845, 920541806, 921977654, 923400385, 924809997, 926206485, 927589846,
  928960076, 930317173, 931661133, 932991954, 934309633, 935614168, 936905556, 938183796, 939448885, 940700821,
  941939604, 943165231, 944377702, 945577015, 946763170, 947936165, 949096000, 950242675, 951376190, 952496544,
  953603737, 954697770, 955778644, 956846358, 957900913, 958942311, 959970553, 960985639, 961987571, 962976352,
  963951981, 964914463, 965863797, 966799988, 967723037, 968632946, 969529719, 970413358, 971283867, 972141248,
  972985505, 973816642, 974634662, 975439569, 976231368, 977010061, 977775654, 978528152, 979267558, 979993877,
  980707116, 981407278, 982094369, 982768394, 983429360, 984077271, 984712134, 985333954, 985942739, 986538494,
  987121226, 987690941, 988247647, 988791350, 989322057, 989839777, 990344515, 990836280, 991315080, 991780922,
  992233815, 992673766, 993100784, 993514878, 993916055, 994304326, 994679698, 995042180, 995391783, 995728515,
  996052386, 996363405, 996661582, 996946928, 997219451, 997479163, 997726074, 997960193, 998181533, 998390103,
  998585915, 998768980, 998939309, 999096913, 999241804, 999373993, 999493494, 999600316, 999694474, 999775978,
  999844842, 999901078, 999944699, 999975717, 999994146, 1000000000, 999993291, 999974033, 999942240, 999897925,
  999841103, 999771787, 999689993, 999595733, 999489024, 999369880, 999238315, 999094345, 998937984, 998769249,
  998588155, 998394717, 998188951, 997970873, 997740499, 997497846, 997242929, 996975766, 996696372, 996404765,
  996100961, 995784978, 995456834, 995116544, 994764127, 994399600, 994022982, 993634289, 993233541, 992820755,
  992395950, 991959143, 991510355, 991049602, 990576905, 990092282, 989595752, 989087335, 988567049, 988034915,
  987490952, 986935179, 986367617, 985788286, 985197205, 984594395, 983979876, 983353669, 982715794, 982066272,
  981405124, 980732371, 980048033, 979352132, 978644689, 977925726, 977195263, 976453323, 975699928, 974935098,
  974158857, 973371225, 972572226, 971761881, 970940213, 970107243, 969262996, 968407492, 967540756, 966662809,
  965773675, 964873376, 963961936, 963039378, 962105725, 961161001, 960205228, 959238431, 958260633, 957271858,
  956272129, 955261471, 954239907, 953207462, 952164159, 951110023, 950045077, 948969347, 947882856, 946785630,
  945677692, 944559068, 943429781, 942289857, 941139321, 939978197, 938806511, 937624287, 936431551, 935228327,
  934014641, 932790519, 931555986, 930311069, 929055794, 927790187, 926514275, 925228085, 923931643, 922624978,
  921308117, 919981087, 918643916, 917296632, 915939264, 914571839, 913194386, 911806934, 910409512, 909002148,
  907584872, 906157713, 904720700, 903273863, 901817231, 900350834, 898874702, 897388865, 895893353, 894388197,
  892873426, 891349072, 889815164, 888271733, 886718811, 885156427, 883584613, 882003399, 880412818, 878812899,
  877203675, 875585176, 873957434, 872320480, 870674346, 869019063, 867354663, 865681178, 863998639, 862307078,
  860606527, 858897018, 857178582, 855451252, 853715060, 851970038, 850216216, 848453629, 846682308, 844902284,
  843113591, 841316260, 839510323, 837695813, 835872762, 834041202, 832201166, 830352685, 828495792, 826630519,
  824756898, 822874962, 820984743, 819086273, 817179585, 815264710, 813341681, 811410529, 809471289, 807523990,
  805568667, 803605350, 801634072, 799654865, 797667761, 795672792, 793669990, 791659388, 789641017, 787614909,
  785581096, 783539610, 781490483, 779433746, 777369432, 775297572, 773218198, 771131342, 769037034, 766935307,
  764826193, 762709722, 760585926, 758454837, 756316485, 754170903, 752018121, 749858171, 747691083, 745516889,
  743335620, 741147306, 738951979, 736749670, 734540409, 732324227, 730101155, 727871222, 725634461, 723390901,
  721140573, 718883506, 716619732, 714349280, 712072181, 709788465, 707498162, 705201301, 702897912, 700588047,
  698271754, 695949083, 693620083, 691284803, 688943290, 686595594, 684241762, 681881840, 679515876, 677143915,
  674766006, 672382192, 669992519, 667597033, 665195778, 662788799, 660376139, 657957842, 655533953, 653104512,
  650669565, 648229152, 645783315, 643332097, 640875540, 638413683, 635946567, 633474234, 630996724, 628514075,
  626026328, 623533522, 621035696, 618532888, 616025137, 613512480, 610994956, 608472602, 605945456, 603413553,
  600876930, 598335625, 595789672, 593239108, 590683968, 588124287, 585560101, 582991443, 580418349, 577840852,
  575258986, 572672786, 570082283, 567487512, 564888505, 562285294, 559677913, 557066393, 554450766, 551831063,
  549207316, 546579557, 543947815, 541312122, 538672507, 536029002, 533381636, 530730438, 528075439, 525416667,
  522754152, 520087922, 517418005, 514744431, 512067227, 509386422, 506702042, 504014116, 501322670, 498627733,
  495929330, 493227488, 490522234, 487813594, 485101594, 482386260, 479667617, 476945692, 474220509, 471492093,
  468760469, 466025662, 463287697, 460546597, 457802387, 455055090, 452304731, 449551333, 446794919, 444035513,
  441273138, 438507815, 435739569, 432968422, 430194395, 427417511, 424637793, 421855261, 419069938, 416281844,
  413491002, 410697432, 407901156, 405102193, 402300566, 399496294, 396689397, 393879897, 391067812, 388253163,
  385435970, 382616252, 379794028, 376969318, 374142141, 371312516, 368480461, 365645996, 362811531, 359977066,
  357142601, 354308136, 351473671, 348639206, 345804741, 342970276, 340135811, 337301346, 334466881, 331632416,
  328797951, 325963486, 323129021, 320294556, 317460091, 314625626, 311791161, 308956696, 306122231, 303287766,
  300453301, 297618836, 294784371, 291949906, 289115441, 286280976, 283446511, 280612046, 277777581, 274943116,
  272108651, 269274186, 266439721, 263605256, 260770791, 257936326, 255101861, 252267396, 249432931, 246598466,
  243764001, 240929536, 238095071, 235260606, 232426141, 229591676, 226757211, 223922746, 221088281, 218253816,
  215419351, 212584886, 209750421, 206915956, 204081491, 201247026, 198412561, 195578096, 192743631, 189909166,
  187074701, 184240236, 181405771, 178571306, 175736841, 172902376, 170067911, 167233446, 164398981, 161564516,
  158730051, 155895586, 153061121, 150226656, 147392191, 144557726, 141723261, 138888796, 136054331, 133219866,
  130385401, 127550936, 124716471, 121882006, 119047541, 116213076, 113378611, 110544146, 107709681, 104875216,
  102040751, 99206286, 96371821, 93537356, 90702891, 87868426, 85033961, 82199496, 79365031, 76530566,
  73696101, 70861636, 68027171, 65192706, 62358241, 59523776, 56689311, 53854846, 51020381, 48185916,
  45351451, 42516986, 39682521, 36848056, 34013591, 31179126, 28344660, 25510194, 22675728, 19841262,
  17006796, 14172330, 11337864, 8503398, 5668932, 2834466, 0]

private def u130 : List Nat :=
[0, 322615300, 644511094, 965687382, 1286144165, 1605881443, 1924899216, 2243197484, 2560776247, 2877635504,
  3193775256, 3509195504, 3823896247, 4137877485, 4451139218, 4763681446, 5075504169, 5386607388, 5696991102, 6006655311,
  6315600016, 6623825216, 6931330912, 7238117103, 7544183790, 7849530973, 8154158651, 8458066825, 8761255495, 9063724660,
  9365474321, 9666504478, 9966815131, 10266406280, 10565277925, 10863430065, 11160862701, 11457575833, 11753569461, 12048843585,
  12343398205, 12637233321, 12930348933, 13222745041, 13514421645, 13805378745, 14095616340, 14385134431, 14673933018, 14962012101,
  15249371680, 15536011754, 15821932324, 16107133389, 16391614950, 16675377006, 16958419558, 17240742605, 17522346147, 17803230186,
  18083394719, 18362839747, 18641565270, 18919571288, 19196857800, 19473424807, 19749272309, 20024400305, 20298808796, 20572497781,
  20845467260, 21117717233, 21389247700, 21660058661, 21930150116, 22199522065, 22468174508, 22736107444, 23003320874, 23269814797,
  23535589213, 23800644123, 24064979526, 24328595422, 24591491811, 24853668692, 25115126066, 25375863933, 25635882293, 25895181145,
  26153760490, 26411620328, 26668760658, 26925181481, 27180882796, 27435864603, 27690126903, 27943669695, 28196492980, 28448596757,
  28699981027, 28950645790, 29200591045, 29449816793, 29698323034, 29946109768, 30193176995, 30439524715, 30685152928, 30930061634,
  31174250834, 31417720528, 31660470715, 31902501396, 32143812572, 32384404242, 32624276407, 32863429066, 33101862220, 33339575870,
  33576570015, 33812844656, 34048399793, 34283235426, 34517351556, 34750748182, 34983425306, 35215382927, 35446621045, 35677139661,
  35906938775, 36136018387, 36364378498, 36592019108, 36818940217, 37045141825, 37270623933, 37495386540, 37719429647, 37942753254,
  38165357362, 38387241970, 38608407079, 38828852688, 39048578798, 39267585409, 39485872521, 39703440134, 39920288247, 40136416861,
  40351825976, 40566515592, 40780485709, 40993736327, 41206267445, 41418079063, 41629171182, 41839543801, 42049196919, 42258130537,
  42466344654, 42673839270, 42880614385, 43086669998, 43292006109, 43496622718, 43700519824, 43903697427, 44106155526, 44307894121,
  44508913212, 44709212798, 44908792878, 45107653452, 45305794520, 45503216080, 45699918133, 45895900678, 46091163714, 46285707241,
  46479531258, 46672635764, 46865020759, 47056686243, 47247632215, 47437858674, 47627365620, 47816153053, 48004220972, 48191569376,
  48378198265, 48564107638, 48749297495, 48933767836, 49117518660, 49300549967, 49482861757, 49664454029, 49845326783, 50025480019,
  50204913736, 50383627934, 50561622614, 50738897775, 50915453417, 51091289540, 51266406145, 51440803231, 51614480798, 51787438848,
  51959677379, 52131196392, 52301995888, 52472075867, 52641436330, 52810077277, 52977998708, 53145200625, 53311683028, 53477445918,
  53642489295, 53806813161, 53970417516, 54133302361, 54295467698, 54456913527, 54617639850, 54777646667, 54936933980, 55095501791,
  55253350100, 55410478909, 55566888220, 55722578033, 55877548351, 56031799174, 56185330505, 56338142345, 56490234695, 56641607557,
  56792260932, 56942194822, 57091409229, 57239904154, 57387679598, 57534735563, 57681072051, 57826689062, 57971586598, 58115764660,
  58259223250, 58401962368, 58543982015, 58685282192, 58825862900, 58965724139, 59104865910, 59243288212, 59380991046, 59517974412,
  59654238309, 59789782737, 59924607696, 60058713184, 60192099201, 60324765746, 60456712817, 60587940413, 60718448532, 60848237172,
  60977306332, 61105656010, 61233286203, 61360196909, 61486388126, 61611859851, 61736612081, 61860644814, 61983958047, 62106551777,
  62228426001, 62349580716, 62470015918, 62589731605, 62708727773, 62827004419, 62944561540, 63061399132, 63177517192, 63292915717,
  63407594704, 63521554149, 63634794049, 63747314401, 63859115202, 63970196449, 64080558139, 64190200270, 64299122838, 64407325841,
  64514809277, 64621573144, 64727617439, 64832942160, 64937547306, 65041432875, 65144598865, 65247045276, 65348772106, 65449779354,
  65550067020, 65649635104, 65748483605, 65846612524, 65944021861, 66040711617, 66136681792, 66231932388, 66326463407, 66420274849,
  66513366717, 66605739014, 66697391741, 66788324902, 66878538500, 66968032538, 67056807020, 67144861949, 67232197330, 67318813168,
  67404709467, 67489886232, 67574343469, 67658081183, 67741099380, 67823398065, 67904977246, 67985836928, 68065977119, 68145397825,
  68224099054, 68302080812, 68379343107, 68455885947, 68531709339, 68606813292, 68681197813, 68754862910, 68827808591, 68900034865,
  68971541739, 69042329221, 69112397320, 69181746043, 69250375399, 69318285395, 69385476038, 69451947336, 69517699297, 69582731927,
  69647045232, 69710639219, 69773513894, 69835669262, 69897105328, 69957822096, 70017819570, 70077097753, 70135656648, 70193496257,
  70250616580, 70307017617, 70362699367, 70417661828, 70471904997, 70525428869, 70578233439, 70630318699, 70681684641, 70732331255,
  70782258528, 70831466447, 70879954997, 70927724161, 70974773922, 71021104261, 71066715159, 71111606596, 71155778550, 71199231000,
  71241963925, 71283977302, 71325271108, 71365845322, 71405699920, 71444834881, 71483250182, 71520945801, 71557921717, 71594177909,
  71629714356, 71664531038, 71698627936, 71732005031, 71764662305, 71796599742, 71827817325, 71858315039, 71888092870, 71917150806,
  71945488834, 71973106944, 72000005126, 72026183372, 72051641675, 72076380029, 72100398430, 72123696875, 72146275362, 72168133891,
  72189272463, 72209691080, 72229389747, 72248368469, 72266627253, 72284166108, 72300985044, 72317084072, 72332463206, 72347122461,
  72361061852, 72374281398, 72386781117, 72398561030, 72409621159, 72419961527, 72429582159, 72438483080, 72446664318, 72454125900,
  72460867857, 72466890218, 72472193016, 72476776283, 72480640052, 72483784358, 72486209237, 72487914724, 72488900856, 72489167671,
  72488715207, 72487543502, 72485652596, 72483042528, 72479713337, 72475665063, 72470897747, 72465411428, 72459206146, 72452281940,
  72444638850, 72436276915, 72427196173, 72417396662, 72406878419, 72395641481, 72383685882, 72371011657, 72357618839, 72343507459,
  72328677547, 72313129131, 72296862238, 72279876893, 72262173118, 72243750933, 72224610356, 72204751402, 72184174083, 72162878408,
  72140864383, 72118132011, 72094681290, 72070512216, 72045624780, 72020018969, 71993694765, 71966652145, 71938891081, 71910411540,
  71881213484, 71851296867, 71820661639, 71789307742, 71757235111, 71724443674, 71690933351, 71656704053, 71621755684, 71586088137,
  71549701296, 71512595035, 71474769217, 71436223693, 71396958301, 71356972867, 71316267203, 71274841104, 71232694350, 71189826702,
  71146237941, 71101927864, 71056896287, 71011143041, 70964667974, 70917470949, 70869551850, 70820910572, 70771547024, 70721461130,
  70670652828, 70619122069, 70566868818, 70513893053, 70460194764, 70405773953, 70350630633, 70294764830, 70238176579, 70180865928,
  70122832933, 70064077660, 70004600185, 69944400594, 69883478980, 69821835445, 69759470099, 69696383059, 69632574450, 69568044404,
  69502793060, 69436820562, 69370127060, 69302712710, 69234577674, 69165722116, 69096146207, 69025850122, 68954834038, 68883098137,
  68810642608, 68737467654, 68663573478, 68588960284, 68513628278, 68437577666, 68360808654, 68283321449, 68205116255, 68126193282,
  68046552738, 67966194829, 67885119758, 67803327726, 67720818931, 67637593568, 67553651828, 67468993898, 67383619961, 67297530195,
  67210724774, 67123203866, 67034967633, 66946016231, 66856349811, 66765968518, 66674872491, 66583061861, 66490536751, 66397297274,
  66303343534, 66208675627, 66113293638, 66017197640, 65920387697, 65822863860, 65724626170, 65625674653, 65526009325, 65425630185,
  65324537222, 65222730411, 65120209708, 65016975056, 64913026381, 64808363590, 64702986576, 64596895210, 64490089348, 64382568823,
  64274333449, 64165383020, 64055717306, 63945336055, 63834238992, 63722425817, 63609896204, 63496649801, 63382686229, 63268005079,
  63152605913, 63036488264, 62919651631, 62802095481, 62683819244, 62564822314, 62445104046, 62324663754, 62203500714, 62081614154,
  61959003256, 61835667155, 61711604934, 61586815622, 61461298191, 61335051552, 61208074551, 61080365965, 60951924498, 60822748776,
  60692837340, 60562188638, 60430801019, 60298672723, 60165801867, 60032186435, 59897824257, 59762712989, 59626850077, 59490237643,
  59352877855, 59214772761, 59075924248, 58936334248, 58796004657, 58654938054, 58513135657, 58370599293, 58227330751, 58083331784,
  57938604105, 57793149393, 57646969287, 57500065390, 57352439222, 57204092310, 57055026145, 56905242180, 56754741829, 56603526469,
  56451597390, 56298955894, 56145603243, 55991540662, 55836769336, 55681290362, 55525104848, 55368213863, 55210618437, 55052319560,
  54893318183, 54733615216, 54573211530, 54412107901, 54250305120, 54087803934, 53924605051, 53760709137, 53596116816, 53430829345,
  53264848497, 53098174636, 52930808198, 52762749460, 52593998654, 52424556085, 52254421894, 52083596176, 51912079711, 51739872495,
  51566974476, 51393385554, 51219105581, 51044134359, 50868471640, 50692117258, 50515070862, 50337332048, 50158900361, 49979775428,
  49799956683, 49619443504, 49438235357, 49256331504, 49073731591, 48890434906, 48706440526, 48521747466, 48336354676, 48150261041,
  47963465542, 47775966928, 47587763880, 47398855007, 47209238846, 47018914031, 46827878945, 46636131894, 46443671101, 46250494971,
  46056601698, 45861988985, 45666654866, 45470597186, 45273813521, 45076301664, 44878058964, 44679083061, 44479371042, 44278920178,
  44077727542, 43875790067, 43673104589, 43469667780, 43265476143, 43060526062, 42854813766, 42648335327, 42441086662, 42233063473,
  42024261462, 41814675940, 41604302009, 41393134551, 41181168211, 40968397382, 40754816195, 40540418490, 40325197805, 40109147349,
  39892260064, 39674528393, 39455944363, 39236499546, 39016185013, 38794991283, 38572908268, 38349925200, 38126030580, 37901211992,
  37675456028, 37448748138, 37221072426, 36992411405, 36762745634, 36532053268, 36300309398, 36067484326, 35834183606, 35600415160,
  35366165609, 35131415968, 34896174180, 34660437363, 34424296213, 34187576429, 33950358298, 33712638807, 33474414904, 33235683493,
  32996441437, 32756685553, 32516412616, 32275613450, 32034290643, 31792440826, 31550060583, 31307146446, 31063694895, 30819696169,
  30575152840, 30330061226, 30084417603, 29838218161, 29591452579, 29344123416, 29096226708, 28847758399, 28598714382, 28349090480,
  28098882451, 27848085978, 27596689747, 27344696232, 27092100894, 26838899114, 26585086192, 26330657347, 26075695484, 25820268983,
  25564196505, 25307487662, 25050122175, 24792094543, 24533414554, 24274061120, 24014028448, 23753405654, 23492091546, 23230079943,
  22967364569, 22703938986, 22439796639, 22174930850, 21909351917, 21643035678, 21375975011, 21108162600, 20839608999, 20570288529,
  20300193400, 20029334320, 19757684351, 19485292686, 19212112465, 18938115434, 18663292587, 18387634646, 18111132115, 17833796104,
  17555595702, 17276520627, 16996560339, 16715703957, 16433962793, 16151302832, 15867712219, 15583178765, 15297724212, 15011319410,
  14723898976, 14435503458, 14146106384, 13855670639, 13564222082, 13271700553, 12978141476, 12683470456, 12387708693, 12090827396,
  11792805743, 11493627823, 11193269363, 10891704886, 10588915494, 10284877553, 9979566564, 9672958802, 9365021956, 9055751990,
  8745093573, 8433014876, 8119482340, 7804460232, 7487910358, 7169792937, 6850064414, 6528679364, 6205588448, 5880750220,
  5554092816, 5225554437, 4895068056, 4562560150, 4227950030, 3891149270, 3552059310, 3210574588, 2866564011, 2519886613,
  2170380292, 1817855462, 1462089602, 1102811052, 739688033, 372300080, 0]

private def c169_out : List Nat :=
[0, 301066053, 601496171, 901290072, 1200447474, 1498968097, 1796851661, 2094097887, 2390706496, 2686677210,
  2982009753, 3276703848, 3570759219, 3864175591, 4156952689, 4449090240, 4740587971, 5031445610, 5321662885, 5611239525,
  5900175260, 6188469821, 6476122938, 6763134344, 7049503771, 7335230952, 7620315621, 7904757513, 8188556362, 8471711905,
  8754223879, 9036092020, 9317316067, 9597895758, 9877830833, 10157121032, 10435766095, 10713765764, 10991119781, 11267827888,
  11543889829, 11819305348, 12094074190, 12368196100, 12641670824, 12914498109, 13186677702, 13458209351, 13729092806, 13999327815,
  14268914129, 14537851498, 14806139674, 15073778409, 15340767456, 15607106569, 15872795501, 16137834007, 16402221843, 16665958765,
  16929044530, 17191478895, 17453261618, 17714392459, 17974871176, 18234697530, 18493871282, 18752392193, 19010260026, 19267474543,
  19524035508, 19779942685, 20035195839, 20289794735, 20543739140, 20797028820, 21049663543, 21301643078, 21552967193, 21803635658,
  22053648243, 22303004719, 22551704857, 22799748430, 23047135211, 23293864974, 23539937492, 23785352541, 24030109897, 24274209335,
  24517650633, 24760433568, 25002557919, 25244023465, 25484829985, 25724977260, 25964465071, 26203293199, 26441461427, 26678969538,
  26915817316, 27152004545, 27387531010, 27622396497, 27856600792, 28090143682, 28323024955, 28555244400, 28786801805, 29017696960,
  29247929656, 29477499683, 29706406833, 29934650899, 30162231673, 30389148949, 30615402522, 30840992186, 31065917737, 31290178971,
  31513775685, 31736707676, 31958974742, 32180576682, 32401513296, 32621784383, 32841389744, 33060329180, 33278602493, 33496209485,
  33713149959, 33929423719, 34145030569, 34359970313, 34574242757, 34787847706, 35000784967, 35213054347, 35424655653, 35635588693,
  35845853275, 36055449209, 36264376304, 36472634371, 36680223220, 36887142662, 37093392508, 37298972571, 37503882663, 37708122598,
  37911692189, 38114591251, 38316819598, 38518377046, 38719263410, 38919478507, 39119022153, 39317894165, 39516094362, 39713622562,
  39910478583, 40106662245, 40302173368, 40497011772, 40691177279, 40884669710, 41077488887, 41269634632, 41461106769, 41651905121,
  41842029513, 42031479770, 42220255716, 42408357178, 42595783983, 42782535957, 42968612928, 43154014725, 43338741176, 43522792111,
  43706167359, 43888866751, 44070890119, 44252237294, 44432908109, 44612902397, 44792219991, 44970860726, 45148824437, 45326110959,
  45502720128, 45678651781, 45853905756, 46028481890, 46202380022, 46375599992, 46548141640, 46720004806, 46891189332, 47061695059,
  47231521830, 47400669488, 47569137878, 47736926844, 47904036231, 48070465885, 48236215652, 48401285380, 48565674916, 48729384109,
  48892412808, 49054760863, 49216428124, 49377414443, 49537719671, 49697343661, 49856286265, 50014547338, 50172126733, 50329024306,
  50485239912, 50640773407, 50795624648, 50949793492, 51103279797, 51256083422, 51408204226, 51559642069, 51710396810, 51860468311,
  52009856433, 52158561038, 52306581989, 52453919148, 52600572379, 52746541545, 52891826511, 53036427142, 53180343303, 53323574860,
  53466121679, 53607983627, 53749160570, 53889652376, 54029458912, 54168580046, 54307015646, 54444765581, 54581829719, 54718207929,
  54853900080, 54988906042, 55123225683, 55256858873, 55389805482, 55522065378, 55653638432, 55784524512, 55914723488, 56044235230,
  56173059606, 56301196484, 56428645733, 56555407221, 56681480816, 56806866385, 56931563795, 57055572914, 57178893608, 57301525744,
  57423469190, 57544723813, 57665289480, 57785166058, 57904353415, 58022851420, 58140659940, 58257778845, 58374208003, 58489947284,
  58604996559, 58719355698, 58833024572, 58946003053, 59058291014, 59169888328, 59280794869, 59391010512, 59500535132, 59609368605,
  59717510808, 59824961619, 59931720917, 60037788582, 60143164494, 60247848535, 60351840587, 60455140533, 60557748259, 60659663649,
  60760886590, 60861416969, 60961254675, 61060399597, 61158851626, 61256610654, 61353676573, 61450049278, 61545728663, 61640714625,
  61735007061, 61828605869, 61921510948, 62013722200, 62105239526, 62196062828, 62286192011, 62375626979, 62464367639, 62552413897,
  62639765662, 62726422842, 62812385348, 62897653091, 62982225982, 63066103935, 63149286864, 63231774683, 63313567307, 63394664654,
  63475066640, 63554773183, 63633784203, 63712099618, 63789719349, 63866643317, 63942871443, 64018403650, 64093239860, 64167379995,
  64240823980, 64313571738, 64385623194, 64456978272, 64527636898, 64597598996, 64666864491, 64735433309, 64803305376, 64870480616,
  64936958955, 65002740318, 65067824630, 65132211816, 65195901800, 65258894506, 65321189857, 65382787776, 65443688186, 65503891007,
  65563396160, 65622203565, 65680313141, 65737724805, 65794438473, 65850454061, 65905771482, 65960390648, 66014311469, 66067533854,
  66120057709, 66171882939, 66223009447, 66273437132, 66323165892, 66372195622, 66420526214, 66468157557, 66515089536, 66561322034,
  66606854930, 66651688098, 66695821410, 66739254731, 66781987923, 66824020843, 66865353342, 66905985266, 66945916454, 66985146739,
  67023675947, 67061503897, 67098630398, 67135055273, 67170778360, 67205799514, 67240118600, 67273735498, 67306650097, 67338862300,
  67370372021, 67401179185, 67431283728, 67460685598, 67489384753, 67517381161, 67544674802, 67571265665, 67597153749, 67622339063,
  67646821625, 67670601463, 67693678615, 67716053126, 67737725051, 67758694454, 67778961407, 67798525991, 67817388296, 67835548420,
  67853006468, 67869762552, 67885816793, 67901169317, 67915820259, 67929769760, 67943017967, 67955565035, 67967411124, 67978556401,
  67989001038, 67998745214, 68007789113, 68016132925, 68023776846, 68030721076, 68036965820, 68042511288, 68047357698, 68051505269,
  68054954225, 68057704795, 68059757210, 68061111706, 68061768523, 68061727905, 68060990098, 68059555352, 68057423921, 68054596060,
  68051072028, 68046852086, 68041936498, 68036325530, 68030019450, 68023018528, 68015323036, 68006933247, 67997849435, 67988071877,
  67977600850, 67966436632, 67954579501, 67942029738, 67928787622, 67914853434, 67900227453, 67884909961, 67868901237, 67852201561,
  67834811212, 67816730469, 67797959612, 67778498927, 67758348697, 67737509204, 67715980728, 67693763546, 67670857933, 67647264162,
  67622982503, 67598013225, 67572356595, 67546012876, 67518982328, 67491265205, 67462861760, 67433772239, 67403996885, 67373535937,
  67342389629, 67310558188, 67278041839, 67244840800, 67210955284, 67176385497, 67141131641, 67105193912, 67068572501, 67031267592,
  66993279361, 66954607977, 66915253601, 66875216388, 66834496483, 66793094024, 66751009140, 66708241951, 66664792567, 66620661091,
  66575847614, 66530352217, 66484174972, 66437315942, 66389775175, 66341552710, 66292648574, 66243062780, 66192795331, 66141846215,
  66090215408, 66037902871, 65984908551, 65931232381, 65876874278, 65821834143, 65766111862, 65709707303, 65652620317, 65594850736,
  65536398374, 65477263025, 65417444464, 65356942445, 65295756700, 65233886939, 65171332847, 65108094086, 65044170292, 64979561074,
  64914266013, 64848284662, 64781616542, 64714261143, 64646217922, 64577486300, 64508065660, 64437955346, 64367154660, 64295662861,
  64223479159, 64150602713, 64077032630, 64002767956, 63927807675, 63852150700, 63775795868, 63698741931, 63620987545, 63542531256,
  63463371477, 63383510066, 63302949224, 63221691299, 63139738068, 63057091286, 62973752662, 62889723909, 62805006719, 62719602762,
  62633513688, 62546741100, 62459286605, 62371151789, 62282338218, 62192847436, 62102680940, 62011840177, 61920326629, 61828141811,
  61735287107, 61641763851, 61547573469, 61452717337, 61357196837, 61261013472, 61164168525, 61066663228, 60968498821, 60869676581,
  60770197704, 60670063366, 60569274720, 60467832899, 60365739013, 60262994181, 60159599501, 60055556018, 59950864756, 59845526746,
  59739542999, 59632914567, 59525642415, 59417727392, 59309170387, 59199972267, 59090134432, 58979657241, 58868541526, 58756788097,
  58644397740, 58531371219, 58417709275, 58303412624, 58188481961, 58072917921, 57956721152, 57839892277, 57722431895, 57604340581,
  57485618886, 57366267301, 57246286327, 57125676443, 57004438100, 56882571726, 56760077685, 56636956354, 56513208084, 56388833199,
  56263831998, 56138204754, 56011951711, 55885073088, 55757569036, 55629439718, 55500685270, 55371305800, 55241301387, 55110672081,
  54979418424, 54847541358, 54715040746, 54581916509, 54448168449, 54313796336, 54178800000, 54043179147, 53906933449, 53770063109,
  53632567729, 53494446877, 53355700086, 53216326854, 53076326644, 52935698881, 52794443056, 52652558518, 52510044579, 52366900512,
  52223125655, 52078719200, 51933680297, 51788008163, 51641701862, 51494760753, 51347183923, 51198970296, 51050118749, 50900628112,
  50750497164, 50599724758, 50448309570, 50296250224, 50143545288, 49990193276, 49836192776, 49681542184, 49526239834, 49370284000,
  49213673092, 49056405359, 48898478672, 48739891155, 48580640786, 48420725336, 48260142741, 48098890594, 47936966711, 47774368481,
  47611093434, 47447138943, 47282502274, 47117180615, 46951171026, 46784470434, 46617075672, 46448983452, 46280190360, 46110692862,
  45940487252, 45769569823, 45597936561, 45425583289, 45252505654, 45078699118, 44904158943, 44728880183, 44552857663, 44376085969,
  44198559427, 44020272150, 43841217860, 43661389950, 43480781454, 43299385011, 43117192825, 42934196620, 42750387586, 42565756336,
  42380292762, 42193985977, 42006824194, 41818794570, 41629883011, 41440073886, 41249349674, 41057690426, 40865072101, 40672064235,
  40478726667, 40285086642, 40091049740, 39896614158, 39701773807, 39506531113, 39310884216, 39114831235, 38918370271, 38721495015,
  38524207919, 38326507023, 38128390344, 37929855881, 37730897089, 37531507337, 37331693669, 37131463211, 36930795351, 36729683231,
  36528143399, 36326168962, 36123762460, 35920945583, 35717682555, 35513966232, 35309799106, 35105188604, 34900122521, 34694598427,
  34488613854, 34282166324, 34075253317, 33867877387, 33660035986, 33451721360, 33242930853, 33033667053, 32823927271, 32613719428,
  32403030141, 32191840424, 31980158215, 31767980631, 31555398364, 31342237111, 31128577156, 30914415483, 30699749036, 30484574718,
  30268889387, 30052689858, 29835972902, 29618729340, 29400961756, 29182666779, 28963840989, 28744480914, 28524583031, 28304137575,
  28083147114, 27861607963, 27639516393, 27416868592, 27193654233, 26969875872, 26745529541, 26520611179, 26295116674, 26069041846,
  25842382448, 25615134159, 25387285659, 25158839417, 24929790890, 24700135455, 24469868406, 24238984956, 24007568006, 23775685929,
  23543157380, 23309991967, 23076169404, 22841684185, 22606546091, 22370734028, 22134242196, 21897159705, 21659385356, 21420912961,
  21181736237, 20941848739, 20701243904, 20459915046, 20217872456, 19975091962, 19731566435, 19487288550, 19242268853, 18996481655,
  18749919156, 18502592054, 18254473402, 18005612383, 17755962126, 17505494366, 17254200085, 17002069994, 16749094585, 16495284955,
  16240610179, 15985059963, 15728623753, 15471290653, 15213071960, 14953933644, 14693863833, 14432850322, 14170914835, 13908028203,
  13644125025, 13379245829, 13113364122, 12846442767, 12578507601, 12309498439, 12039450681, 11768289905, 11496037285, 11222664001,
  10948149198, 10672476935, 10395622904, 10117561592, 9838274063, 9557736642, 9275924786, 8992814725, 8708374098, 8422598816,
  8135433491, 7846846233, 7556803418, 7265269240, 6972205427, 6677572114, 6381325653, 6083420516, 5783807251, 5482444286,
  5179259618, 4874191289, 4567172093, 4258128302, 3946978992, 3633635460, 3317998821, 2999963123, 2679396795, 2356158274,
  2030084690, 1700985435, 1368636555, 1032764242, 693033135, 349015606, 0]

private def c170_out : List Nat :=
[0, 272294853, 543986844, 815075928, 1085562058, 1355445189, 1624725275, 1893402270, 2161476129, 2428946807,
  2695814259, 2962078440, 3227739306, 3492796811, 3757250912, 4021101565, 4284348725, 4546992349, 4809032394, 5070468816,
  5331301572, 5591530618, 5851155912, 6110177411, 6368595073, 6626408855, 6883618715, 7140224611, 7396226502, 7651624345,
  7906418099, 8160607723, 8414193176, 8667174416, 8919551403, 9171324096, 9422492455, 9673056439, 9923016008, 10172371122,
  10421121742, 10669267827, 10916809338, 11163746235, 11410078479, 11655806031, 11900928852, 12145446902, 12389360143, 12632668537,
  12875372044, 13117470627, 13358964247, 13599852865, 13840136444, 14079814945, 14318888331, 14557356563, 14795219604, 15032477416,
  15269129961, 15505177202, 15740619102, 15975455623, 16209686728, 16443312379, 16676332540, 16908747173, 17140556242, 17371759709,
  17602357538, 17832349692, 18061736134, 18290516828, 18518691738, 18746260827, 18973224058, 19199581396, 19425332804, 19650478247,
  19875017688, 20098951092, 20322278423, 20544999646, 20767114725, 20988623625, 21209526310, 21429822746, 21649512898, 21868596730,
  22087074208, 22304945298, 22522209965, 22738868175, 22954919894, 23170365087, 23385203721, 23599435763, 23813061179, 24026079935,
  24238491999, 24450297337, 24661495917, 24872087706, 25082072672, 25291450783, 25500222006, 25708386310, 25915943664, 26122894036,
  26329237395, 26534973710, 26740102950, 26944625085, 27148540084, 27351847918, 27554548556, 27756641970, 27958128130, 28159007007,
  28359278572, 28558942797, 28757999654, 28956449114, 29154291150, 29351525735, 29548152841, 29744172442, 29939584510, 30134389020,
  30328585946, 30522175262, 30715156942, 30907530961, 31099297295, 31290455919, 31481006809, 31670949941, 31860285291, 32049012836,
  32237132552, 32424644418, 32611548411, 32797844508, 32983532688, 33168612930, 33353085212, 33536949514, 33720205815, 33902854095,
  34084894334, 34266326513, 34447150612, 34627366613, 34806974497, 34985974245, 35164365840, 35342149264, 35519324499, 35695891529,
  35871850337, 36047200906, 36221943220, 36396077264, 36569603022, 36742520478, 36914829618, 37086530426, 37257622889, 37428106992,
  37597982721, 37767250062, 37935909003, 38103959530, 38271401630, 38438235290, 38604460498, 38770077241, 38935085508, 39099485286,
  39263276564, 39426459331, 39589033575, 39750999285, 39912356450, 40073105059, 40233245102, 40392776568, 40551699446, 40710013726,
  40867719398, 41024816451, 41181304875, 41337184660, 41492455796, 41647118273, 41801172080, 41954617208, 42107453646, 42259681383,
  42411300410, 42562310716, 42712712290, 42862505121, 43011689199, 43160264512, 43308231050, 43455588800, 43602337751, 43748477890,
  43894009205, 44038931683, 44183245311, 44326950075, 44470045961, 44612532954, 44754411039, 44895680201, 45036340423, 45176391687,
  45315833977, 45454667273, 45592891557, 45730506808, 45867513007, 46003910133, 46139698166, 46274877084, 46409446866, 46543407490,
  46676758934, 46809501176, 46941634195, 47073157968, 47204072473, 47334377688, 47464073592, 47593160162, 47721637377, 47849505216,
  47976763657, 48103412680, 48229452263, 48354882387, 48479703032, 48603914178, 48727515807, 48850507900, 48972890438, 49094663404,
  49215826782, 49336380554, 49456324705, 49575659220, 49694384084, 49812499283, 49930004804, 50046900634, 50163186761, 50278863175,
  50393929864, 50508386820, 50622234033, 50735471495, 50848099199, 50960117138, 51071525307, 51182323700, 51292512314, 51402091146,
  51511060193, 51619419454, 51727168928, 51834308615, 51940838517, 52046758636, 52152068974, 52256769536, 52360860326, 52464341349,
  52567212612, 52669474122, 52771125888, 52872167918, 52972600223, 53072422813, 53171635699, 53270238895, 53368232413, 53465616268,
  53562390475, 53658555049, 53754110007, 53849055367, 53943391147, 54037117365, 54130234042, 54222741198, 54314638854, 54405927032,
  54496605755, 54586675046, 54676134929, 54764985429, 54853226571, 54940858381, 55027880886, 55114294113, 55200098090, 55285292845,
  55369878408, 55453854807, 55537222073, 55619980236, 55702129327, 55783669377, 55864600417, 55944922479, 56024635596, 56103739799,
  56182235122, 56260121597, 56337399256, 56414068133, 56490128261, 56565579673, 56640422402, 56714656481, 56788281943, 56861298821,
  56933707147, 57005506954, 57076698273, 57147281137, 57217255576, 57286621622, 57355379305, 57423528655, 57491069701, 57558002471,
  57624326994, 57690043297, 57755151406, 57819651346, 57883543142, 57946826817, 58009502393, 58071569892, 58133029333, 58193880735,
  58254124115, 58313759489, 58372786871, 58431206273, 58489017706, 58546221179, 58602816700, 58658804273, 58714183901, 58768955586,
  58823119325, 58876675115, 58929622950, 58981962820, 59033694714, 59084818618, 59135334513, 59185242379, 59234542193, 59283233926,
  59331317548, 59378793025, 59425660318, 59471919384, 59517570177, 59562612645, 59607046733, 59650872380, 59694089520, 59736698083,
  59778697991, 59820089162, 59860871507, 59901044931, 59940609332, 59979564601, 60017910620, 60055647264, 60092774398, 60129291879,
  60165199572, 60200497352, 60235185104, 60269262726, 60302730125, 60335587216, 60367833921, 60399470172, 60430495907, 60460911074,
  60490715626, 60519909526, 60548492742, 60576465251, 60603827036, 60630578087, 60656718401, 60682247981, 60707166836, 60731474982,
  60755172441, 60778259240, 60800735413, 60822600998, 60843856040, 60864500591, 60884534706, 60903958447, 60922771879, 60940975074,
  60958568106, 60975551055, 60991924006, 61007687046, 61022840267, 61037383765, 61051317640, 61064641996, 61077356939, 61089462580,
  61100959032, 61111846413, 61122124843, 61131794444, 61140855341, 61149307662, 61157151541, 61164387109, 61171014502, 61177033857,
  61182445312, 61187249008, 61191445088, 61195033696, 61198014977, 61200389077, 61202156145, 61203316329, 61203869779, 61203816645,
  61203157077, 61201891228, 61200019248, 61197541290, 61194457505, 61190768046, 61186473063, 61181572708, 61176067131, 61169956482,
  61163240910, 61155920563, 61147995589, 61139466134, 61130332342, 61120594356, 61110252318, 61099306368, 61087756643, 61075603278,
  61062846411, 61049486181, 61035522724, 61020956175, 61005786663, 60990014316, 60973639257, 60956661606, 60939081478, 60920898988,
  60902114246, 60882727358, 60862738425, 60842147542, 60820954800, 60799160285, 60776764077, 60753766251, 60730166877, 60705966017,
  60681163728, 60655760062, 60629755063, 60603148770, 60575941213, 60548132419, 60519722407, 60490711188, 60461098765, 60430885134,
  60400070282, 60368654188, 60336636823, 60304018147, 60270798112, 60236976660, 60202553723, 60167529225, 60131903077, 60095675181,
  60058845428, 60021413698, 59983379860, 59944743769, 59905505270, 59865664193, 59825220357, 59784173566, 59742523612, 59700270271,
  59657413305, 59613952461, 59569887471, 59525218050, 59479943896, 59434064691, 59387580099, 59340489765, 59292793315, 59244490356,
  59195580474, 59146063236, 59095938185, 59045204843, 58993862707, 58941911249, 58889349917, 58836178132, 58782395286, 58728000742,
  58672993833, 58617373861, 58561140094, 58504291764, 58446828066, 58388748156, 58330051148, 58270736113, 58210802073, 58150248001,
  58089072817, 58027275380, 57964854488, 57901808870, 57838137177, 57773837978, 57708909746, 57643350845, 57577159507, 57510337171,
  57442885258, 57374805532, 57306099906, 57236769728, 57166816326, 57096240986, 57025044999, 56953229638, 56880796158, 56807745795,
  56734079741, 56659799195, 56584905338, 56509399331, 56433282318, 56356555397, 56279219620, 56201276075, 56122725886, 56043570048,
  55963809511, 55883445316, 55802478457, 55720909938, 55638740883, 55555972202, 55472604754, 55388639410, 55304077080, 55218918595,
  55133164767, 55046816390, 54959874238, 54872339065, 54784211637, 54695492700, 54606182950, 54516283062, 54425793724, 54334715603,
  54243049410, 54150795771, 54057955199, 53964528249, 53870515456, 53775917886, 53680735574, 53584969025, 53488618724, 53391685137,
  53294168706, 53196069855, 53097388984, 52998126474, 52898282648, 52797857844, 52696852376, 52595266538, 52493100601, 52390354814,
  52287029366, 52183124462, 52078640282, 51973576984, 51867934703, 51761713512, 51654913499, 51547534728, 51439577238, 51331041044,
  51221926137, 51112232482, 51001960020, 50891108625, 50779678186, 50667668566, 50555079603, 50441911106, 50328162859, 50213835133,
  50098928602, 49983442867, 49867377589, 49750732312, 49633506549, 49515699875, 49397311742, 49278341572, 49158789314, 49038654323,
  48917935920, 48796633394, 48674745999, 48552272957, 48429213454, 48305566741, 48181331931, 48056508102, 47931094292, 47805089609,
  47678493013, 47551303426, 47423519838, 47295141088, 47166166309, 47036594365, 46906423959, 46775653750, 46644282350, 46512308323,
  46379730307, 46246546765, 46112756110, 45978356701, 45843346843, 45707724917, 45571489115, 45434637568, 45297168347, 45159079662,
  45020369562, 44881035723, 44741076072, 44600488394, 44459270267, 44317419436, 44174933306, 44031809504, 43888045233, 43743637839,
  43598584513, 43452882339, 43306528326, 43159519356, 43011852181, 42863523459, 42714529729, 42564867407, 42414532788, 42263522001,
  42111831172, 41959456125, 41806392520, 41652635846, 41498181406, 41343024308, 41187159452, 41030581512, 40873284926, 40715263874,
  40556512325, 40397023860, 40236791733, 40075808843, 39914067697, 39751560370, 39588278462, 39424213040, 39259354601, 39093692924,
  38927217015, 38759914986, 38591773900, 38422779576, 38252916307, 38082166506, 37910510174, 37737923242, 37564948510, 37391584237,
  37217890261, 37043893829, 36869500520, 36694708531, 36519511773, 36343912671, 36167909366, 35991499978, 35814682606, 35637450943,
  35459807440, 35281750137, 35103277051, 34924386181, 34745070982, 34565324823, 34385154748, 34204567883, 34023543616, 33842075089,
  33660178850, 33477848006, 33295085097, 33111911813, 32928292378, 32744219648, 32559696114, 32374729205, 32189306715, 32003426214,
  31817085233, 31630281295, 31443011881, 31255279544, 31067081736, 30878410703, 30689263789, 30499643582, 30309547393, 30118983142,
  29927937448, 29736391323, 29544352707, 29351818716, 29158880042, 28965362382, 28771346019, 28576827939, 28381805085, 28186274360,
  27990232622, 27793676686, 27596603322, 27399003353, 27200879362, 27002227978, 26803045780, 26603329298, 26403075008, 26202273145,
  26000926277, 25799030719, 25596582742, 25393578534, 25190007768, 24985873000, 24781170261, 24575895492, 24370044580, 24163613345,
  23956597540, 23748992843, 23540787936, 23331985287, 23122580353, 22912568510, 22701945053, 22490705196, 22278931839, 22066693355,
  21853808399, 21640286578, 21426107608, 21211265982, 20995771481, 20779603011, 20562754772, 20345315874, 20127185118, 19908356316,
  19688823184, 19468579279, 19247618036, 19025932771, 18803533773, 18580396872, 18356514938, 18131880646, 17906504542, 17680360936,
  17453442029, 17225758520, 16997283461, 16768066034, 16538059370, 16307235202, 16075584514, 15843098016, 15609766199, 15375600162,
  15140568979, 14904662356, 14667869738, 14430180231, 14191605131, 13952110408, 13711684190, 13470314272, 13228022378, 12984779339,
  12740519754, 12495284151, 12249046036, 12001768274, 11753476700, 11504111131, 11253706966, 11002189783, 10749580756, 10495851064,
  10240979854, 9984951184, 9727740746, 9469323027, 9209679091, 8948785263, 8686617000, 8423150531, 8158353497, 7892221808,
  7624700076, 7355756411, 7085357189, 6813466604, 6540046384, 6265056664, 5988453796, 5710192252, 5430222580, 5148503208,
  4864962133, 4579537397, 4292161793, 4002761595, 3711255877, 3417555938, 3121562892, 2823170787, 2522248051, 2218653123,
  1912223132, 1602767470, 1290062183, 973833463, 653745949, 329372013, 0]

private def c171_out : List Nat :=
[0, 268420384, 536244355, 803471896, 1070102991, 1336137624, 1601575779, 1866417440, 2130662591, 2394311216,
  2657363300, 2919818827, 3181677781, 3442940147, 3703605910, 3963675054, 4223147564, 4482023425, 4740302622, 4997985140,
  5255070963, 5511560077, 5767452468, 6022748120, 6277447019, 6531549150, 6785054498, 7037963049, 7290274789, 7541989703,
  7793107777, 8043628997, 8293553349, 8542880818, 8791611391, 9039745053, 9287281791, 9534221590, 9780564437, 10026310317,
  10271459217, 10516011123, 10759966022, 11003323899, 11246084741, 11488248534, 11729815264, 11970784918, 12211157481, 12450932940,
  12690111282, 12928692492, 13166676557, 13404063463, 13640853196, 13877045742, 14112641088, 14347639220, 14582040123, 14815843784,
  15049050189, 15281659324, 15513671175, 15745085727, 15975902967, 16206122881, 16435745455, 16664770674, 16893198525, 17121028993,
  17348262064, 17574897724, 17800935958, 18026376753, 18251220094, 18475465967, 18699114358, 18922165253, 19144618637, 19366474496,
  19587732816, 19808393583, 20028456783, 20247922401, 20466790424, 20685060837, 20902733626, 21119808777, 21336286276, 21552166109,
  21767448262, 21982132721, 22196219473, 22409708503, 22622599798, 22834893344, 23046589128, 23257687136, 23468187355, 23678089771,
  23887394371, 24096101142, 24304210070, 24511721143, 24718634348, 24924949672, 25130667102, 25335786626, 25540308231, 25744231904,
  25947557634, 26150285408, 26352415215, 26553947042, 26754880878, 26955216711, 27154954530, 27354094323, 27552636080, 27750579789,
  27947925440, 28144673022, 28340822524, 28536373936, 28731327248, 28925682450, 29119439532, 29312598484, 29505159297, 29697121961,
  29888486468, 30079252808, 30269420973, 30458990955, 30647962744, 30836336333, 31024111714, 31211288879, 31397867820, 31583848530,
  31769231002, 31954015229, 32138201204, 32321788921, 32504778373, 32687169554, 32868962458, 33050157079, 33230753412, 33410751451,
  33590151191, 33768952627, 33947155754, 34124760568, 34301767064, 34478175238, 34653985086, 34829196604, 35003809789, 35177824637,
  35351241144, 35524059308, 35696279125, 35867900593, 36038923709, 36209348471, 36379174876, 36548402922, 36717032606, 36885063927,
  37052496883, 37219331472, 37385567693, 37551205544, 37716245024, 37880686131, 38044528864, 38207773222, 38370419204, 38532466808,
  38693916034, 38854766880, 39015019346, 39174673431, 39333729133, 39492186452, 39650045386, 39807305935, 39963968097, 40120031871,
  40275497256, 40430364250, 40584632852, 40738303060, 40891374872, 41043848286, 41195723300, 41346999911, 41497678117, 41647757915,
  41797239302, 41946122274, 42094406828, 42242092959, 42389180663, 42535669935, 42681560769, 42826853160, 42971547101, 43115642586,
  43259139607, 43402038156, 43544338225, 43686039804, 43827142883, 43967647451, 44107553496, 44246861007, 44385569970, 44523680371,
  44661192196, 44798105430, 44934420058, 45070136064, 45205253432, 45339772145, 45473692187, 45607013541, 45739736190, 45871860117,
  46003385304, 46134311734, 46264639389, 46394368252, 46523498306, 46652029533, 46779961917, 46907295440, 47034030085, 47160165836,
  47285702677, 47410640592, 47534979565, 47658719580, 47781860623, 47904402679, 48026345734, 48147689774, 48268434786, 48388580757,
  48508127674, 48627075527, 48745424303, 48863173993, 48980324586, 49096876073, 49212828445, 49328181694, 49442935812, 49557090793,
  49670646630, 49783603318, 49895960852, 50007719228, 50118878442, 50229438492, 50339399376, 50448761093, 50557523642, 50665687024,
  50773251239, 50880216290, 50986582179, 51092348909, 51197516485, 51302084911, 51406054193, 51509424337, 51612195350, 51714367241,
  51815940018, 51916913690, 52017288267, 52117063761, 52216240183, 52314817545, 52412795860, 52510175142, 52606955406, 52703136666,
  52798718939, 52893702241, 52988086589, 53081872000, 53175058494, 53267646089, 53359634805, 53451024662, 53541815681, 53632007883,
  53721601290, 53810595925, 53898991811, 53986788971, 54073987429, 54160587210, 54246588338, 54331990839, 54416794739, 54501000064,
  54584606840, 54667615094, 54750024853, 54831836145, 54913048996, 54993663435, 55073679489, 55153097186, 55231916554, 55310137621,
  55387760415, 55464784963, 55541211294, 55617039435, 55692269414, 55766901259, 55840934996, 55914370653, 55987208256, 56059447831,
  56131089404, 56202133000, 56272578643, 56342426358, 56411676169, 56480328098, 56548382167, 56615838398, 56682696810, 56748957424,
  56814620258, 56879685329, 56944152653, 57008022246, 57071294122, 57133968293, 57196044771, 57257523565, 57318404683, 57378688132,
  57438373917, 57497462041, 57555952506, 57613845310, 57671140451, 57727837924, 57783937721, 57839439833, 57894344248, 57948650952,
  58002359928, 58055471155, 58107984611, 58159900270, 58211218102, 58261938076, 58312060155, 58361584301, 58410510470, 58458838615,
  58506568686, 58553700626, 58600234377, 58646169873, 58691507046, 58736245821, 58780386118, 58823927853, 58866870934, 58909215263,
  58950960737, 58992107246, 59032654671, 59072602887, 59111951759, 59150701146, 59188850895, 59226400863, 59263350915, 59299700927,
  59335450784, 59370600382, 59405149627, 59439098431, 59472446715, 59505194408, 59537341446, 59568887771, 59599833335, 59630178095,
  59659922016, 59689065069, 59717607232, 59745548489, 59772888831, 59799628255, 59825766764, 59851304366, 59876241076, 59900576914,
  59924311905, 59947446080, 59969979475, 59991912132, 60013244099, 60033975426, 60054106170, 60073636392, 60092566157, 60110895534,
  60128624596, 60145753420, 60162282087, 60178210681, 60193539290, 60208268006, 60222396923, 60235926139, 60248855755, 60261185875,
  60272916606, 60284048057, 60294580340, 60304513568, 60313847861, 60322583336, 60330720115, 60338258319, 60345198073, 60351539503,
  60357282736, 60362427900, 60366975125, 60370924543, 60374276285, 60377030484, 60379187273, 60380746786, 60381709158, 60382074524,
  60381843018, 60381014775, 60379589931, 60377568620, 60374950976, 60371737132, 60367927222, 60363521378, 60358519732, 60352922414,
  60346729554, 60339941279, 60332557716, 60324578990, 60316005224, 60306836539, 60297073055, 60286714889, 60275762158, 60264214984,
  60252073484, 60239337774, 60226007964, 60212084163, 60197566475, 60182455001, 60166749837, 60150451079, 60133558818, 60116073140,
  60097994126, 60079321853, 60060056393, 60040197812, 60019746170, 59998701524, 59977063923, 59954833411, 59932010026, 59908593800,
  59884584757, 59859982917, 59834788291, 59809000886, 59782620702, 59755647731, 59728081958, 59699923358, 59671171899, 59641827541,
  59611890235, 59581359923, 59550236538, 59518520002, 59486210230, 59453307125, 59419810581, 59385720480, 59351036695, 59315759087,
  59279887506, 59243421790, 59206361764, 59168707241, 59130458022, 59091613892, 59052174626, 59012139981, 58971509703, 58930283520,
  58888461147, 58846042282, 58803026606, 58759413784, 58715203462, 58670395269, 58624988815, 58578983690, 58532379465, 58485175689,
  58437371891, 58388967577, 58339962228, 58290355302, 58240146232, 58189334424, 58137919255, 58085900075, 58033276204, 57980046929,
  57926211505, 57871769152, 57816719053, 57761060352, 57704792151, 57647913509, 57590423439, 57532320904, 57473604813, 57414274017,
  57354327306, 57293763400, 57232580945, 57170778504, 57108354544, 57045307426, 56981635380, 56917339803, 56852422074, 56786883553,
  56720725942, 56653951093, 56586560294, 56518554816, 56449935887, 56380704741, 56310862595, 56240410647, 56169350077, 56097682022,
  56025407625, 55952528013, 55879044294, 55804957557, 55730268847, 55654979164, 55579089544, 55502601057, 55425514648, 55347831216,
  55269551750, 55190677195, 55111208504, 55031146751, 54950492796, 54869247451, 54787411538, 54704985918, 54621971376, 54538368677,
  54454178567, 54369401775, 54284039009, 54198090989, 54111558415, 54024441938, 53936742190, 53848459814, 53759595434, 53670149716,
  53580123244, 53489516488, 53398329962, 53306564159, 53214220100, 53121297781, 53027797667, 52933720202, 52839065812, 52743834900,
  52648027849, 52551645022, 52454686759, 52357153346, 52259045083, 52160362246, 52061105092, 51961273855, 51860868747, 51759889921,
  51658337546, 51556211767, 51453512707, 51350240465, 51246395080, 51141976606, 51036985072, 50931420485, 50825282826, 50718572054,
  50611288101, 50503430875, 50395000219, 50285995990, 50176418021, 50066266117, 49955540059, 49844239599, 49732364976, 49619916828,
  49506894729, 49393298310, 49279127087, 49164380547, 49049058236, 48933159579, 48816683972, 48699631335, 48582000996, 48463792251,
  48345004364, 48225636565, 48105688051, 47985157983, 47864045589, 47742349958, 47620070145, 47497205166, 47373754105, 47249715901,
  47125089453, 46999873731, 46874067551, 46747670025, 46620679996, 46493096148, 46364917120, 46236141505, 46106767849, 45976794770,
  45846220715, 45715044078, 45583263202, 45450876375, 45317881962, 45184278139, 45050063022, 44915234667, 44779791268, 44643730860,
  44507051106, 44369749921, 44231825076, 44093274139, 43954094842, 43814284579, 43673840966, 43532761198, 43391042611, 43248682386,
  43105677600, 42962025254, 42817722224, 42672765255, 42527151000, 42380875994, 42233936648, 42086329255, 41938049940, 41789094828,
  41639459743, 41489140345, 41338132124, 41186430387, 41034030244, 40880926601, 40727114139, 40572587302, 40417340280, 40261367052,
  40104661211, 39947216026, 39789024412, 39630078895, 39470371570, 39309894061, 39148637462, 38986592299, 38823748385, 38660094763,
  38495619590, 38330309976, 38164151797, 37997129411, 37829225306, 37660419571, 37490688250, 37320570859, 37150065667, 36979170934,
  36807946499, 36636419608, 36464495840, 36292173392, 36119446175, 35946316614, 35772782850, 35598843003, 35424495172, 35249733050,
  35074559088, 34898971325, 34722967780, 34546546451, 34369700792, 34192424174, 34014723639, 33836606314, 33658051588, 33479052602,
  33299625903, 33119764600, 32939471232, 32758767488, 32577617593, 32396014403, 32213960410, 32031463041, 31848510091, 31665099130,
  31481227690, 31296893293, 31112093419, 30926830623, 30741102355, 30554900862, 30368223488, 30181072821, 29993446173, 29805351463,
  29616775310, 29427698726, 29238129651, 29048065200, 28857596067, 28666547948, 28475001126, 28282952586, 28090399273, 27897338088,
  27703765890, 27509679494, 27315075671, 27119945243, 26924290793, 26728108950, 26531396293, 26334149352, 26136364603, 25938032281,
  25739154954, 25539728937, 25339750501, 25139215833, 24938114608, 24736449381, 24534216183, 24331410955, 24128029584, 23924067890,
  23719521625, 23514386469, 23308651103, 23102317995, 22895382602, 22687840300, 22479686384, 22270916067, 22061612251, 21851843307,
  21641427892, 21430375612, 21218666182, 21006294097, 20793269137, 20579570208, 20365191509, 20150222152, 19934560936, 19718201674,
  19501138083, 19283363718, 19064872016, 18845656292, 18625726835, 18405059475, 18183647082, 17961482331, 17738575767, 17514901702,
  17290452336, 17065238368, 16839232850, 16612484964, 16384947841, 16156593214, 15927412067, 15697395110, 15466532834, 15234836337,
  15002274695, 14768837613, 14534514536, 14299294570, 14063189011, 13826163829, 13588207152, 13349306774, 13109484420, 12868710922,
  12626920877, 12384154815, 12140386241, 11895578019, 11649755986, 11402859958, 11154925334, 10905877692, 10655738206, 10404478055,
  10152076386, 9898517257, 9643776360, 9387828181, 9130653786, 8872229499, 8612530777, 8351533849, 8089206356, 7825544207,
  7560492016, 7294017892, 7026088211, 6756667167, 6485716488, 6213196309, 5939062982, 5663270978, 5385770847, 5106521016,
  4825449481, 4542494286, 4257588223, 3970657566, 3681621389, 3390390991, 3096867486, 2800944922, 2502491727, 2201366340,
  1897405890, 1590419768, 1280184022, 966424842, 648806868, 326902472, 0]

private def c172_out : List Nat :=
[0, 267314895, 534035991, 800163272, 1065696725, 1330636334, 1594982085, 1858733963, 2121891955, 2384456045,
  2646426220, 2907802465, 3168584766, 3428773109, 3688367480, 3947367865, 4205774250, 4463586622, 4720804966, 4977429269,
  5233459518, 5488895698, 5743737797, 5997985800, 6251639695, 6504699468, 6757165106, 7009036596, 7260313924, 7510997077,
  7761086042, 8010580807, 8259481358, 8507787682, 8755499766, 9002617598, 9249141164, 9495070452, 9740405448, 9985146140,
  10229292515, 10472844561, 10715802264, 10958165612, 11199934592, 11441109191, 11681689396, 11921675194, 12161066573, 12399863519,
  12638066020, 12875674063, 13112687634, 13349106721, 13584931311, 13820161391, 14054796947, 14288837966, 14522284436, 14755136343,
  14987393674, 15219056415, 15450124553, 15680598075, 15910476968, 16139761218, 16368450812, 16596545736, 16824045977, 17050951521,
  17277262355, 17502978466, 17728099839, 17952626462, 18176558320, 18399895400, 18622637689, 18844785173, 19066337838, 19287295671,
  19507658658, 19727426786, 19946600041, 20165178409, 20383161877, 20600550432, 20817344060, 21033542748, 21249146482, 21464155249,
  21678569036, 21892387829, 22105611615, 22318240381, 22530274114, 22741712801, 22952556429, 23162804985, 23372458456, 23581516829,
  23789980092, 23997848232, 24205121237, 24411799094, 24617881791, 24823369316, 25028261657, 25232558801, 25436260737, 25639367453,
  25841878937, 26043795178, 26245116165, 26445841886, 26645972330, 26845507486, 27044447343, 27242791890, 27440541117, 27637695014,
  27834253570, 28030216775, 28225584619, 28420357092, 28614534184, 28808115886, 29001102189, 29193493083, 29385288560, 29576488611,
  29767093227, 29957102399, 30146516119, 30335334379, 30523557172, 30711184489, 30898216323, 31084652666, 31270493511, 31455738852,
  31640388681, 31824442992, 32007901778, 32190765033, 32373032750, 32554704924, 32735781549, 32916262620, 33096148131, 33275438077,
  33454132453, 33632231254, 33809734475, 33986642112, 34162954160, 34338670615, 34513791473, 34688316731, 34862246384, 35035580429,
  35208318863, 35380461682, 35552008883, 35722960463, 35893316419, 36063076749, 36232241449, 36400810518, 36568783952, 36736161750,
  36902943909, 37069130426, 37234721300, 37399716529, 37564116110, 37727920042, 37891128323, 38053740951, 38215757923, 38377179238,
  38538004894, 38698234890, 38857869223, 39016907891, 39175350892, 39333198224, 39490449885, 39647105872, 39803166183, 39958630816,
  40113499767, 40267773034, 40421450614, 40574532503, 40727018698, 40878909195, 41030203990, 41180903079, 41331006458, 41480514121,
  41629426063, 41777742278, 41925462761, 42072587504, 42219116501, 42365049745, 42510387227, 42655128938, 42799274870, 42942825012,
  43085779355, 43228137886, 43369900594, 43511067466, 43651638489, 43791613648, 43930992928, 44069776313, 44207963788, 44345555336,
  44482550940, 44618950582, 44754754245, 44889961911, 45024573562, 45158589179, 45292008744, 45424832238, 45557059643, 45688690939,
  45819726108, 45950165131, 46080007990, 46209254666, 46337905140, 46465959394, 46593417411, 46720279172, 46846544660, 46972213857,
  47097286747, 47221763313, 47345643538, 47468927407, 47591614905, 47713706016, 47835200726, 47956099021, 48076400888, 48196106313,
  48315215284, 48433727789, 48551643817, 48668963357, 48785686399, 48901812933, 49017342951, 49132276444, 49246613405, 49360353826,
  49473497702, 49586045027, 49697995796, 49809350005, 49920107651, 50030268730, 50139833241, 50248801183, 50357172555, 50464947357,
  50572125590, 50678707255, 50784692355, 50890080893, 50994872873, 51099068300, 51202667179, 51305669515, 51408075316, 51509884589,
  51611097342, 51711713584, 51811733324, 51911156573, 52009983342, 52108213642, 52205847485, 52302884885, 52399325855, 52495170409,
  52590418562, 52685070329, 52779125726, 52872584770, 52965447478, 53057713868, 53149383958, 53240457766, 53330935312, 53420816616,
  53510101698, 53598790579, 53686883280, 53774379823, 53861280230, 53947584523, 54033292725, 54118404859, 54202920948, 54286841016,
  54370165087, 54452893185, 54535025334, 54616561558, 54697501882, 54777846330, 54857594927, 54936747697, 55015304665, 55093265855,
  55170631291, 55247400997, 55323574997, 55399153314, 55474135972, 55548522994, 55622314402, 55695510219, 55768110466, 55840115164,
  55911524334, 55982337995, 56052556167, 56122178868, 56191206116, 56259637928, 56327474320, 56394715306, 56461360901, 56527411117,
  56592865966, 56657725458, 56721989603, 56785658408, 56848731879, 56911210021, 56973092837, 57034380328, 57095072494, 57155169333,
  57214670841, 57273577012, 57331887837, 57389603306, 57446723406, 57503248122, 57559177436, 57614511328, 57669249775, 57723392751,
  57776940227, 57829892170, 57882248546, 57934009315, 57985174436, 58035743862, 58085717544, 58135095428, 58183877456, 58232063565,
  58279653689, 58326647756, 58373045689, 58418847406, 58464052819, 58508661835, 58552674355, 58596090273, 58638909476, 58681131845,
  58722757252, 58763785562, 58804216631, 58844050306, 58883286442, 58921924903, 58959965562, 58997408301, 59034253012, 59070499598,
  59106147970, 59141198048, 59175649757, 59209503032, 59242757813, 59275414050, 59307471697, 59338930717, 59369791079, 59400052758,
  59429715736, 59458780002, 59487245550, 59515112380, 59542380498, 59569049916, 59595120652, 59620592728, 59645466172, 59669741017,
  59693417302, 59716495070, 59738974371, 59760855258, 59782137789, 59802822026, 59822908036, 59842395888, 59861285657, 59879577421,
  59897271261, 59914367262, 59930865513, 59946766106, 59962069135, 59976774698, 59990882896, 60004393833, 60017307616, 60029624353,
  60041344156, 60052467138, 60062993417, 60072923111, 60082256340, 60090993225, 60099133889, 60106678456, 60113627053, 60119979807,
  60125736846, 60130898300, 60135464299, 60139434975, 60142810459, 60145590883, 60147776380, 60149367083, 60150363124, 60150764637,
  60150571754, 60149784608, 60148403331, 60146428054, 60143858908, 60140696023, 60136939529, 60132589553, 60127646222, 60122109661,
  60115979995, 60109257346, 60101941834, 60094033578, 60085532694, 60076439297, 60066753502, 60056475427, 60045605188, 60034142896,
  60022088660, 60009442584, 59996204771, 59982375318, 59967954319, 59952941866, 59937338047, 59921142946, 59904356641, 59886979206,
  59869010709, 59850451214, 59831300779, 59811559457, 59791227295, 59770304334, 59748790609, 59726686149, 59703990977, 59680705108,
  59656828552, 59632361314, 59607303390, 59581654770, 59555415436, 59528585361, 59501164511, 59473152843, 59444550307, 59415356842,
  59385572378, 59355196837, 59324230130, 59292672160, 59260522817, 59227781983, 59194449529, 59160525315, 59126009189, 59090900987,
  59055200533, 59018907639, 58982022105, 58944543715, 58906472243, 58867807446, 58828549068, 58788696838, 58748250470, 58707209662,
  58665574095, 58623343433, 58580517324, 58537095396, 58493077261, 58448462509, 58403250711, 58357441419, 58311034162, 58264028447,
  58216423758, 58168219555, 58119415273, 58070010319, 58020004075, 57969395893, 57918185096, 57866370975, 57813952789, 57760929762,
  57707301082, 57653065897, 57598223316, 57542772403, 57486712177, 57430041608, 57372759612, 57314865049, 57256356717, 57197233346,
  57137493591, 57077136025, 57016159129, 56954561276, 56892340711, 56829498819, 56766036969, 56701956510, 56637258774, 56571945432,
  56506018306, 56439478656, 56372327726, 56304566717, 56236196836, 56167219273, 56097635200, 56027445772, 55956652099, 55885255300,
  55813256476, 55740656709, 55667457064, 55593658562, 55519262179, 55444268927, 55368679853, 55292495877, 55215717875, 55138346815,
  55060383617, 54981829213, 54902684653, 54822950775, 54742628370, 54661718238, 54580221219, 54498138076, 54415469553, 54332216378,
  54248379257, 54163958879, 54078955944, 53993371133, 53907205077, 53820458389, 53733131693, 53645225594, 53556740739, 53467677694,
  53378036911, 53287818886, 53197024095, 53105653538, 53013707196, 52921185517, 52828088930, 52734417842, 52640172641, 52545353694,
  52449961346, 52353995923, 52257457696, 52160346948, 52062663941, 51964408916, 51865582093, 51766183669, 51666213784, 51565672592,
  51464560224, 51362876790, 51260622375, 51157797006, 51054400723, 50950433542, 50845895458, 50740786439, 50635106432, 50528855357,
  50422033111, 50314639524, 50206674444, 50098137691, 49989029060, 49879348321, 49769095216, 49658269970, 49546873206, 49434904489,
  49322363441, 49209249568, 49095562349, 48981301321, 48866465902, 48751055479, 48635069961, 48518508669, 48401370892, 48283655887,
  48165362878, 48046491054, 47927039572, 47807007652, 47686394378, 47565198799, 47443419926, 47321056837, 47198108467, 47074573711,
  46950451533, 46825740746, 46700440456, 46574549502, 46448066565, 46320990281, 46193319241, 46065051988, 45936187138, 45806723136,
  45676658375, 45545991198, 45414719892, 45282842820, 45150358158, 45017264023, 44883558471, 44749239697, 44614305736, 44478754255,
  44342583170, 44205790254, 44068373078, 43930329377, 43791656550, 43652352216, 43512413576, 43371837969, 43230622583, 43088764502,
  42946260732, 42803108157, 42659303529, 42514843511, 42369724646, 42223943355, 42077495942, 41930378544, 41782587296, 41634118034,
  41484966434, 41335127999, 41184598053, 41033371722, 40881443931, 40728809378, 40575462530, 40421397596, 40266608579, 40111089098,
  39954832447, 39797831571, 39640079025, 39481566938, 39322286969, 39162230251, 39001387351, 38839748127, 38677301673, 38514036200,
  38349938878, 38184995650, 38019190949, 37852507348, 37684925037, 37516420182, 37347530962, 37178255673, 37008592583, 36838539952,
  36668157619, 36497472830, 36326391163, 36154910816, 35983025701, 35810738242, 35638046580, 35464948834, 35291443105, 35117523085,
  34943191225, 34768445564, 34593284120, 34417704892, 34241701335, 34065266819, 33888408386, 33711133163, 33533420539, 33355263655,
  33176679058, 32997659857, 32818208591, 32638346949, 32458039156, 32277278068, 32096066177, 31914410910, 31732300062, 31549731203,
  31366701865, 31183209570, 30999251798, 30814831104, 30629944938, 30444585547, 30258750275, 30072441710, 29885657163, 29698404555,
  29510670503, 29322436021, 29133709047, 28944486698, 28754859666, 28564653648, 28373948928, 28182742490, 27991031279, 27798812196,
  27606082100, 27412837806, 27219076085, 27024787758, 26829975410, 26634635669, 26438765114, 26242360274, 26045417627, 25847927406,
  25649892180, 25451308265, 25252171930, 25052479364, 24852220241, 24651397115, 24450006019, 24248042892, 24045503622, 23842384030,
  23638679867, 23434386813, 23229493549, 23024002543, 22817909252, 22611209052, 22403897238, 22195969023, 21987507308, 21778580466,
  21569007152, 21358796974, 21147929646, 20936399662, 20724216803, 20511359975, 20297823378, 20083696122, 19868877008, 19653359848,
  19437138359, 19220206096, 19002556496, 18784182873, 18565095518, 18345270260, 18124699968, 17903377318, 17681312856, 17458480893,
  17234873629, 17010501763, 16785338346, 16559432562, 16332737541, 16105225016, 15876885970, 15647711114, 15417690940, 15186836545,
  14955117005, 14722522025, 14489041050, 14254663185, 14019399727, 13783216647, 13546102072, 13308043796, 13069063544, 12829132147,
  12588184204, 12346260243, 12103333771, 11859367651, 11614387720, 11368333794, 11121241271, 10873035731, 10623738347, 10373320298,
  10121760730, 9869043702, 9615144906, 9360038829, 9103706535, 8846124349, 8587267729, 8327112903, 8065627511, 7802807464,
  7538597374, 7272965352, 7005877772, 6737298830, 6467190252, 6195512174, 5922220948, 5647271046, 5370613017, 5092205288,
  4811975855, 4529862762, 4245798801, 3959710246, 3671516171, 3381127875, 3088446471, 2793366008, 2495754915, 2195471629,
  1892353280, 1586209260, 1276815615, 963898537, 647122665, 326060371, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 896 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 766 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 116249898 117151060 1000000 tailC_130_1024 766 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 666217086746 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    666217086746 * 901162 ^ 250 ≤ 4 * 1000000 ^ 250 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 4 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 896, (runPrimalTours 896 130 1024 250 (gsInitList180 896)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 896) (b := 130) (epsP := 1024) (s_sub_b := 766) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 116249898) (bp := 117151060) (p := 901162) (q := 1000000)
    (D := 1000000000) (A := 666217086746) (B := 4) (t := 250)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 896 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 727) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 896 170 44000 12 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 726) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 896 171 44000 7 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 725) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_all : runPrimalTours 896 172 44000 3 c171_out = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 724) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 896 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 896 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) = 266414248 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 896 W14_D_FIN W14_EPS_172 (runCone 896 w14OuterCone c172_out) = 266414248 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 266414248 D24 (28067375 * 28067375) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 896 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 896 896 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 896 896 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 896, (gsSchedUQ24_180 896 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 896 w14OuterStages = (runPrimalTours 896 172 W14_EPS_172 3 (runPrimalTours 896 171 W14_EPS_172 7 (runPrimalTours 896 170 W14_EPS_172 12 (runPrimalTours 896 169 W14_EPS_172 3 (runPrimalTours 896 130 W14_EPS_PRE 250 (gsInitList180 896)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 896 w14OuterStages = (runPrimalTours 896 172 44000 3 (runPrimalTours 896 171 44000 7 (runPrimalTours 896 170 44000 12 (runPrimalTours 896 169 44000 3 (runPrimalTours 896 130 1024 250 (gsInitList180 896)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 896, (runPrimalTours 896 169 44000 3 (runPrimalTours 896 130 1024 250 (gsInitList180 896))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 896, (runPrimalTours 896 170 44000 12 (runPrimalTours 896 169 44000 3 (runPrimalTours 896 130 1024 250 (gsInitList180 896)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 12 h1 r hr
  have h3 : ∀ r ≤ 896, (runPrimalTours 896 171 44000 7 (runPrimalTours 896 170 44000 12 (runPrimalTours 896 169 44000 3 (runPrimalTours 896 130 1024 250 (gsInitList180 896))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 896 →
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
        ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
  intro k hk hkn
  have hsched_k := gsSchedUQ24_180_mono_k hk hkn w14OuterStages_valid
  have hSk0 := gsSchedUQ24_180_getD_k hk w14OuterStages
  have ⟨hCone0_k, hConeMono_k⟩ :=
    runCone_mono_k hk hkn w14OuterCone_valid hSk0 (fun r hr => hsched_k r (by omega))
  have hmono_k :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) hk hkn (by decide) (by decide)
      w14OuterCone_endTop hCone0_k hConeMono_k
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 896) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 896) (le_refl 896)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 896) (le_refl 896)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 266414248 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 896 W14_D_FIN W14_EPS_172
            (runCone 896 w14OuterCone (gsSchedUQ24_180 896 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 896 W14_D_FIN W14_EPS_172 (runCone 896 w14OuterCone c172_out) := hmono_n
      _ = 266414248 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((266414248 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((28067375 * 28067375 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
