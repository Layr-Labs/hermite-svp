import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 1021` Hermite Multiplier (`gamma = 87398886 / 10000 = 8739.888600`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x21 -> 171x3` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `304528372` (`gamma_exact = 8739.888565 <= 8739.888600`).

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
def W14_GAMMA_NUM : Nat := 87398886
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 21 W14_EPS_172
  , .primal 171 3 W14_EPS_172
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
[0, 2576405760, 5147759744, 7714061952, 10275312384, 12831511040, 15382657920, 17928753024, 20469796352, 23005787904,
  25536727680, 28062615680, 30583451904, 33099236352, 35609969024, 38115649920, 40616279040, 43111856384, 45602381952, 48087855744,
  50568277760, 53043648000, 55513966464, 57979233152, 60439448064, 62894611200, 65344722560, 67789782144, 70229789952, 72664745984,
  75094650240, 77519502720, 79939303424, 82354052352, 84763749504, 87168394880, 89567988480, 91962530304, 94352020352, 96736458624,
  99115845120, 101490179840, 103859462784, 106223693952, 108582873344, 110937000960, 113286076800, 115630100864, 117969073152, 120302993664,
  122631862400, 124955679360, 127274444544, 129588157952, 131896819584, 134200429440, 136498987520, 138792493824, 141080948352, 143364351104,
  145642702080, 147916001280, 150184248704, 152447444352, 154705588224, 156958680320, 159206720640, 161449709184, 163687645952, 165920530944,
  168148364160, 170371145600, 172588875264, 174801553152, 177009179264, 179211753600, 181409276160, 183601746944, 185789165952, 187971533184,
  190148848640, 192321112320, 194488324224, 196650484352, 198807592704, 200959649280, 203106654080, 205248607104, 207385508352, 209517357824,
  211644155520, 213765901440, 215882595584, 217994237952, 220100828544, 222202367360, 224298854400, 226390289664, 228476673152, 230558004864,
  232634284800, 234705512960, 236771689344, 238832813952, 240888886784, 242939907840, 244985877120, 247026794624, 249062660352, 251093474304,
  253119236480, 255139946880, 257155605504, 259166212352, 261171767424, 263172270720, 265167722240, 267158121984, 269143469952, 271123766144,
  273099010560, 275069203200, 277034344064, 278994433152, 280949470464, 282899456000, 284844389760, 286784271744, 288719101952, 290648880384,
  292573607040, 294493281920, 296407905024, 298317476352, 300221995904, 302121463680, 304015879680, 305905243904, 307789556352, 309668817024,
  311543025920, 313412183040, 315276288384, 317135341952, 318989343744, 320838293760, 322682192000, 324521038464, 326354833152, 328183576064,
  330007267200, 331825906560, 333639494144, 335448029952, 337251513984, 339049946240, 340843326720, 342631655424, 344414932352, 346193157504,
  347966330880, 349734452480, 351497522304, 353255540352, 355008506624, 356756421120, 358499283840, 360237094784, 361969853952, 363697561344,
  365420216960, 367137820800, 368850372864, 370557873152, 372260321664, 373957718400, 375650063360, 377337356544, 379019597952, 380696787584,
  382368925440, 384036011520, 385698045824, 387355028352, 389006959104, 390653838080, 392295665280, 393932440704, 395564164352, 397190836224,
  398812456320, 400429024640, 402040541184, 403647005952, 405248418944, 406844780160, 408436089600, 410022347264, 411603553152, 413179707264,
  414750809600, 416316860160, 417877858944, 419433805952, 420984701184, 422530544640, 424071336320, 425607076224, 427137764352, 428663400704,
  430183985280, 431699518080, 433209999104, 434715428352, 436215805824, 437711131520, 439201405440, 440686627584, 442166797952, 443641916544,
  445111983360, 446576998400, 448036961664, 449491873152, 450941732864, 452386540800, 453826296960, 455261001344, 456690653952, 458115254784,
  459534803840, 460949301120, 462358746624, 463763140352, 465162482304, 466556772480, 467946010880, 469330197504, 470709332352, 472083415424,
  473452446720, 474816426240, 476175353984, 477529229952, 478878054144, 480221826560, 481560547200, 482894216064, 484222833152, 485546398464,
  486864912000, 488178373760, 489486783744, 490790141952, 492088448384, 493381703040, 494669905920, 495953057024, 497231156352, 498504203904,
  499772199680, 501035143680, 502293035904, 503545876352, 504793665024, 506036401920, 507274087040, 508506720384, 509734301952, 510956831744,
  512174309760, 513386736000, 514594110464, 515796433152, 516993704064, 518185923200, 519373090560, 520555206144, 521732269952, 522904281984,
  524071242240, 525233150720, 526390007424, 527541812352, 528688565504, 529830266880, 530966916480, 532098514304, 533225060352, 534346554624,
  535462997120, 536574387840, 537680726784, 538782013952, 539878249344, 540969432960, 542055564800, 543136644864, 544212673152, 545283649664,
  546349574400, 547410447360, 548466268544, 549517037952, 550562755584, 551603421440, 552639035520, 553669597824, 554695108352, 555715567104,
  556730974080, 557741329280, 558746632704, 559746884352, 560742084224, 561732232320, 562717328640, 563697373184, 564672365952, 565642306944,
  566607196160, 567567033600, 568521819264, 569471553152, 570416235264, 571355865600, 572290444160, 573219970944, 574144445952, 575063869184,
  575978240640, 576887560320, 577791828224, 578691044352, 579585208704, 580474321280, 581358382080, 582237391104, 583111348352, 583980253824,
  584844107520, 585702909440, 586556659584, 587405357952, 588249004544, 589087599360, 589921142400, 590749633664, 591573073152, 592391460864,
  593204796800, 594013080960, 594816313344, 595614493952, 596407622784, 597195699840, 597978725120, 598756698624, 599529620352, 600297490304,
  601060308480, 601818074880, 602570789504, 603318452352, 604061063424, 604798622720, 605531130240, 606258585984, 606980989952, 607698342144,
  608410642560, 609117891200, 609820088064, 610517233152, 611209326464, 611896368000, 612578357760, 613255295744, 613927181952, 614594016384,
  615255799040, 615912529920, 616564209024, 617210836352, 617852411904, 618488935680, 619120407680, 619746827904, 620368196352, 620984513024,
  621595777920, 622201991040, 622803152384, 623399261952, 623990319744, 624576325760, 625157280000, 625733182464, 626304033152, 626869832064,
  627430579200, 627986274560, 628536918144, 629082509952, 629623049984, 630158538240, 630688974720, 631214359424, 631734692352, 632249973504,
  632760202880, 633265380480, 633765506304, 634260580352, 634750602624, 635235573120, 635715491840, 636190358784, 636660173952, 637124937344,
  637584648960, 638039308800, 638488916864, 638933473152, 639372977664, 639807430400, 640236831360, 640661180544, 641080477952, 641494723584,
  641903917440, 642308059520, 642707149824, 643101188352, 643490175104, 643874110080, 644252993280, 644626824704, 644995604352, 645359332224,
  645718008320, 646071632640, 646420205184, 646763725952, 647102194944, 647435612160, 647763977600, 648087291264, 648405553152, 648718763264,
  649026921600, 649330028160, 649628082944, 649921085952, 650209037184, 650491936640, 650769784320, 651042580224, 651310324352, 651573016704,
  651830657280, 652083246080, 652330783104, 652573268352, 652810701824, 653043083520, 653270413440, 653492691584, 653709917952, 653922092544,
  654129215360, 654331286400, 654528305664, 654720273152, 654907188864, 655089052800, 655265864960, 655437625344, 655604333952, 655765990784,
  655922595840, 656074149120, 656220650624, 656362100352, 656498498304, 656629844480, 656756138880, 656877381504, 656993572352, 657104711424,
  657210798720, 657311834240, 657407817984, 657498749952, 657584630144, 657665458560, 657741235200, 657811960064, 657877633152, 657938254464,
  657993824000, 658044341760, 658089807744, 658130221952, 658165584384, 658195895040, 658221153920, 658241361024, 658256516352, 658266619904,
  658271671680, 658271671680, 658266619904, 658256516352, 658241361024, 658221153920, 658195895040, 658165584384, 658130221952, 658089807744,
  658044341760, 657993824000, 657938254464, 657877633152, 657811960064, 657741235200, 657665458560, 657584630144, 657498749952, 657407817984,
  657311834240, 657210798720, 657104711424, 656993572352, 656877381504, 656756138880, 656629844480, 656498498304, 656362100352, 656220650624,
  656074149120, 655922595840, 655765990784, 655604333952, 655437625344, 655265864960, 655089052800, 654907188864, 654720273152, 654528305664,
  654331286400, 654129215360, 653922092544, 653709917952, 653492691584, 653270413440, 653043083520, 652810701824, 652573268352, 652330783104,
  652083246080, 651830657280, 651573016704, 651310324352, 651042580224, 650769784320, 650491936640, 650209037184, 649921085952, 649628082944,
  649330028160, 649026921600, 648718763264, 648405553152, 648087291264, 647763977600, 647435612160, 647102194944, 646763725952, 646420205184,
  646071632640, 645718008320, 645359332224, 644995604352, 644626824704, 644252993280, 643874110080, 643490175104, 643101188352, 642707149824,
  642308059520, 641903917440, 641494723584, 641080477952, 640661180544, 640236831360, 639807430400, 639372977664, 638933473152, 638488916864,
  638039308800, 637584648960, 637124937344, 636660173952, 636190358784, 635715491840, 635235573120, 634750602624, 634260580352, 633765506304,
  633265380480, 632760202880, 632249973504, 631734692352, 631214359424, 630688974720, 630158538240, 629623049984, 629082509952, 628536918144,
  627986274560, 627430579200, 626869832064, 626304033152, 625733182464, 625157280000, 624576325760, 623990319744, 623399261952, 622803152384,
  622201991040, 621595777920, 620984513024, 620368196352, 619746827904, 619120407680, 618488935680, 617852411904, 617210836352, 616564209024,
  615912529920, 615255799040, 614594016384, 613927181952, 613255295744, 612578357760, 611896368000, 611209326464, 610517233152, 609820088064,
  609117891200, 608410642560, 607698342144, 606980989952, 606258585984, 605531130240, 604798622720, 604061063424, 603318452352, 602570789504,
  601818074880, 601060308480, 600297490304, 599529620352, 598756698624, 597978725120, 597195699840, 596407622784, 595614493952, 594816313344,
  594013080960, 593204796800, 592391460864, 591573073152, 590749633664, 589921142400, 589087599360, 588249004544, 587405357952, 586556659584,
  585702909440, 584844107520, 583980253824, 583111348352, 582237391104, 581358382080, 580474321280, 579585208704, 578691044352, 577791828224,
  576887560320, 575978240640, 575063869184, 574144445952, 573219970944, 572290444160, 571355865600, 570416235264, 569471553152, 568521819264,
  567567033600, 566607196160, 565642306944, 564672365952, 563697373184, 562717328640, 561732232320, 560742084224, 559746884352, 558746632704,
  557741329280, 556730974080, 555715567104, 554695108352, 553669597824, 552639035520, 551603421440, 550562755584, 549517037952, 548466268544,
  547410447360, 546349574400, 545283649664, 544212673152, 543136644864, 542055564800, 540969432960, 539878249344, 538782013952, 537680726784,
  536574387840, 535462997120, 534346554624, 533225060352, 532098514304, 530966916480, 529830266880, 528688565504, 527541812352, 526390007424,
  525233150720, 524071242240, 522904281984, 521732269952, 520555206144, 519373090560, 518185923200, 516993704064, 515796433152, 514594110464,
  513386736000, 512174309760, 510956831744, 509734301952, 508506720384, 507274087040, 506036401920, 504793665024, 503545876352, 502293035904,
  501035143680, 499772199680, 498504203904, 497231156352, 495953057024, 494669905920, 493381703040, 492088448384, 490790141952, 489486783744,
  488178373760, 486864912000, 485546398464, 484222833152, 482894216064, 481560547200, 480221826560, 478878054144, 477529229952, 476175353984,
  474816426240, 473452446720, 472083415424, 470709332352, 469330197504, 467946010880, 466556772480, 465162482304, 463763140352, 462358746624,
  460949301120, 459534803840, 458115254784, 456690653952, 455261001344, 453826296960, 452386540800, 450941732864, 449491873152, 448036961664,
  446576998400, 445111983360, 443641916544, 442166797952, 440686627584, 439201405440, 437711131520, 436215805824, 434715428352, 433209999104,
  431699518080, 430183985280, 428663400704, 427137764352, 425607076224, 424071336320, 422530544640, 420984701184, 419433805952, 417877858944,
  416316860160, 414750809600, 413179707264, 411603553152, 410022347264, 408436089600, 406844780160, 405248418944, 403647005952, 402040541184,
  400429024640, 398812456320, 397190836224, 395564164352, 393932440704, 392295665280, 390653838080, 389006959104, 387355028352, 385698045824,
  384036011520, 382368925440, 380696787584, 379019597952, 377337356544, 375650063360, 373957718400, 372260321664, 370557873152, 368850372864,
  367137820800, 365420216960, 363697561344, 361969853952, 360237094784, 358499283840, 356756421120, 355008506624, 353255540352, 351497522304,
  349734452480, 347966330880, 346193157504, 344414932352, 342631655424, 340843326720, 339049946240, 337251513984, 335448029952, 333639494144,
  331825906560, 330007267200, 328183576064, 326354833152, 324521038464, 322682192000, 320838293760, 318989343744, 317135341952, 315276288384,
  313412183040, 311543025920, 309668817024, 307789556352, 305905243904, 304015879680, 302121463680, 300221995904, 298317476352, 296407905024,
  294493281920, 292573607040, 290648880384, 288719101952, 286784271744, 284844389760, 282899456000, 280949470464, 278994433152, 277034344064,
  275069203200, 273099010560, 271123766144, 269143469952, 267158121984, 265167722240, 263172270720, 261171767424, 259166212352, 257155605504,
  255139946880, 253119236480, 251093474304, 249062660352, 247026794624, 244985877120, 242939907840, 240888886784, 238832813952, 236771689344,
  234705512960, 232634284800, 230558004864, 228476673152, 226390289664, 224298854400, 222202367360, 220100828544, 217994237952, 215882595584,
  213765901440, 211644155520, 209517357824, 207385508352, 205248607104, 203106654080, 200959649280, 198807592704, 196650484352, 194488324224,
  192321112320, 190148848640, 187971533184, 185789165952, 183601746944, 181409276160, 179211753600, 177009179264, 174801553152, 172588875264,
  170371145600, 168148364160, 165920530944, 163687645952, 161449709184, 159206720640, 156958680320, 154705588224, 152447444352, 150184248704,
  147916001280, 145642702080, 143364351104, 141080948352, 138792493824, 136498987520, 134200429440, 131896819584, 129588157952, 127274444544,
  124955679360, 122631862400, 120302993664, 117969073152, 115630100864, 113286076800, 110937000960, 108582873344, 106223693952, 103859462784,
  101490179840, 99115845120, 96736458624, 94352020352, 91962530304, 89567988480, 87168394880, 84763749504, 82354052352, 79939303424,
  77519502720, 75094650240, 72664745984, 70229789952, 67789782144, 65344722560, 62894611200, 60439448064, 57979233152, 55513966464,
  53043648000, 50568277760, 48087855744, 45602381952, 43111856384, 40616279040, 38115649920, 35609969024, 33099236352, 30583451904,
  28062615680, 25536727680, 23005787904, 20469796352, 17928753024, 15382657920, 12831511040, 10275312384, 7714061952, 5147759744,
  2576405760, 0]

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

private def sStar130 : List Nat :=
[0, 367506414, 734293323, 1100360727, 1465708625, 1830337018, 2194245906, 2557435289, 2919905167, 3281655540,
  3642686408, 4002997770, 4362589627, 4721461979, 5079614826, 5437048168, 5793762005, 6149756337, 6505031164, 6859586485,
  7213422301, 7566538612, 7918935418, 8270612719, 8621570515, 8971808806, 9321327592, 9670126873, 10018206649, 10365566920,
  10712207686, 11058128947, 11403330703, 11747812954, 12091575700, 12434618941, 12776942677, 13118546908, 13459431634, 13799596855,
  14139042571, 14477768782, 14815775488, 15153062689, 15489630385, 15825478576, 16160607262, 16495016443, 16828706119, 17161676290,
  17493926956, 17825458117, 18156269774, 18486361926, 18815734573, 19144387715, 19472321352, 19799535484, 20126030111, 20451805233,
  20776860850, 21101196962, 21424813569, 21747710672, 22069888270, 22391346363, 22712084951, 23032104034, 23351403612, 23669983685,
  23987844253, 24304985316, 24621406874, 24937108927, 25252091475, 25566354518, 25879898056, 26192722089, 26504826617, 26816211640,
  27126877158, 27436823170, 27746049677, 28054556679, 28362344176, 28669412168, 28975760655, 29281389636, 29586299112, 29890489083,
  30193959549, 30496710509, 30798741964, 31100053914, 31400646359, 31700519298, 31999672732, 32298106660, 32595821083, 32892816001,
  33189091413, 33484647320, 33779483721, 34073600617, 34366998007, 34659675892, 34951634271, 35242873145, 35533392513, 35823192376,
  36112272733, 36400633585, 36688274931, 36975196772, 37261399107, 37546881937, 37831645261, 38115689080, 38399013393, 38681618201,
  38963503504, 39244669301, 39525115593, 39804842379, 40083849660, 40362137436, 40639705706, 40916554471, 41192683731, 41468093486,
  41742783735, 42016754479, 42290005718, 42562537452, 42834349681, 43105442405, 43375815624, 43645469338, 43914403547, 44182618251,
  44450113451, 44716889146, 44982945336, 45248282022, 45512899203, 45776796879, 46039975051, 46302433718, 46564172881, 46825192539,
  47085492693, 47345073343, 47603934488, 47862076129, 48119498266, 48376200899, 48632184028, 48887447652, 49141991772, 49395816388,
  49648921500, 49901307108, 50152973212, 50403919812, 50654146908, 50903654500, 51152442588, 51400511172, 51647860251, 51894489826,
  52140399897, 52385590464, 52630061527, 52873813086, 53116845140, 53359157690, 53600750736, 53841624277, 54081778314, 54321212847,
  54559927875, 54797923398, 55035199417, 55271755931, 55507592940, 55742710444, 55977108443, 56210786937, 56443745926, 56675985410,
  56907505389, 57138305862, 57368386830, 57597748292, 57826390249, 58054312700, 58281515645, 58507999084, 58733763017, 58958807444,
  59183132365, 59406737779, 59629623687, 59851790088, 60073236983, 60293964371, 60513972252, 60733260626, 60951829493, 61169678853,
  61386808706, 61603219052, 61818909891, 62033881222, 62248133046, 62461665363, 62674478172, 62886571474, 63097945268, 63308599555,
  63518534334, 63727749606, 63936245370, 64144021627, 64351078376, 64557415618, 64763033352, 64967931579, 65172110299, 65375569511,
  65578309216, 65780329414, 65981630105, 66182211290, 66382072968, 66581215140, 66779637805, 66977340964, 67174324617, 67370588764,
  67566133406, 67760958542, 67955064173, 68148450299, 68341116920, 68533064037, 68724291649, 68914799757, 69104588362, 69293657463,
  69482007061, 69669637156, 69856547748, 70042738838, 70228210426, 70412962512, 70596995096, 70780308179, 70962901760, 71144775840,
  71325930420, 71506365499, 71686081078, 71865077157, 72043353736, 72220910815, 72397748395, 72573866475, 72749265056, 72923944138,
  73097903720, 73271143803, 73443664387, 73615465472, 73786547058, 73956909145, 74126551733, 74295474822, 74463678411, 74631162501,
  74797927091, 74963972181, 75129297771, 75293903861, 75457790451, 75620957540, 75783405128, 75945133215, 76106141800, 76266430883,
  76426000464, 76584850542, 76742981117, 76900392188, 77057083755, 77213055817, 77368308374, 77522841426, 77676654972, 77829749011,
  77982123543, 78133778567, 78284714083, 78434930091, 78584426589, 78733203577, 78881261055, 79028599022, 79175217478, 79321116422,
  79466295853, 79610755771, 79754496175, 79897517065, 80039818441, 80181400301, 80322262646, 80462405475, 80601828788, 80740532584,
  80878516863, 81015781624, 81152326867, 81288152592, 81423258799, 81557645488, 81691312658, 81824260309, 81956488442, 82087997056,
  82218786151, 82348855727, 82478205785, 82606836324, 82734747345, 82861938848, 82988410833, 83114163301, 83239196252, 83363509686,
  83487103604, 83609978007, 83732132895, 83853568269, 83974284130, 84094280479, 84213557316, 84332114643, 84449952460, 84567070768,
  84683469569, 84799148863, 84914108652, 85028348937, 85141869719, 85254671000, 85366752781, 85478115063, 85588757848, 85698681137,
  85807884932, 85916369234, 86024134045, 86131179367, 86237505200, 86343111547, 86447998409, 86552165787, 86655613683, 86758342099,
  86860351036, 86961640495, 87062210478, 87162060986, 87261192020, 87359603581, 87457295671, 87554268290, 87650521439, 87746055119,
  87840869330, 87934964072, 88028339346, 88120995152, 88212931490, 88304148359, 88394645759, 88484423689, 88573482149, 88661821138,
  88749440654, 88836340696, 88922521263, 89007982354, 89092723966, 89176746098, 89260048747, 89342631912, 89424495590, 89505639779,
  89586064476, 89665769678, 89744755383, 89823021588, 89900568290, 89977395485, 90053503171, 90128891345, 90203560003, 90277509143,
  90350738761, 90423248853, 90495039417, 90566110449, 90636461946, 90706093904, 90775006321, 90843199193, 90910672517, 90977426290,
  91043460509, 91108775171, 91173370273, 91237245813, 91300401788, 91362838196, 91424555034, 91485552300, 91545829993, 91605388110,
  91664226650, 91722345612, 91779744994, 91836424795, 91892385015, 91947625653, 92002146709, 92055948182, 92109030073, 92161392382,
  92213035110, 92263958257, 92314161825, 92363645815, 92412410229, 92460455069, 92507780337, 92554386036, 92600272169, 92645438738,
  92689885747, 92733613200, 92776621101, 92818909454, 92860478263, 92901327533, 92941457270, 92980867478, 93019558163, 93057529331,
  93094780988, 93131313140, 93167125794, 93202218956, 93236592634, 93270246834, 93303181564, 93335396831, 93366892643, 93397669007,
  93427725931, 93457063424, 93485681493, 93513580146, 93540759391, 93567219237, 93592959691, 93617980762, 93642282457, 93665864784,
  93688727751, 93710871366, 93732295636, 93753000568, 93772986169, 93792252446, 93810799405, 93828627051, 93845735390, 93862124427,
  93877794167, 93892744613, 93906975768, 93920487635, 93933280215, 93945353509, 93956707517, 93967342239, 93977257672, 93986453812,
  93994930656, 94002688197, 94009726429, 94016045343, 94021644928, 94026525173, 94030686064, 94034127586, 94036849722, 94038852455,
  94040135766, 94040699636, 94040544044, 94039668970, 94038074392, 94035760288, 94032726636, 94028973414, 94024500599, 94019308169,
  94013396102, 94006764375, 93999412966, 93991341854, 93982551017, 93973040436, 93962810090, 93951859959, 93940190025, 93927800271,
  93914690679, 93900861234, 93886311920, 93871042723, 93855053630, 93838344630, 93820915712, 93802766866, 93783898084, 93764309359,
  93744000685, 93722972058, 93701223475, 93678754934, 93655566434, 93631657977, 93607029566, 93581681204, 93555612897, 93528824652,
  93501316478, 93473088385, 93444140385, 93414472491, 93384084717, 93352977080, 93321149597, 93288602288, 93255335173, 93221348274,
  93186641614, 93151215217, 93115069110, 93078203319, 93040617873, 93002312801, 92963288134, 92923543904, 92883080143, 92841896884,
  92799994162, 92757372012, 92714030471, 92669969575, 92625189362, 92579689870, 92533471137, 92486533202, 92438876105, 92390499886,
  92341404584, 92291590239, 92241056891, 92189804580, 92137833346, 92085143228, 92031734265, 91977606495, 91922759956, 91867194685,
  91810910718, 91753908091, 91696186838, 91637746991, 91578588583, 91518711643, 91458116199, 91396802278, 91334769905, 91272019102,
  91208549889, 91144362283, 91079456300, 91013831952, 90947489248, 90880428195, 90812648794, 90744151045, 90674934943, 90605000479,
  90534347639, 90462976406, 90390886757, 90318078665, 90244552096, 90170307011, 90095343366, 90019661110, 89943260184, 89866140525,
  89788302059, 89709744707, 89630468381, 89550472983, 89469758408, 89388324539, 89306171250, 89223298404, 89139705852, 89055393432,
  88970360970, 88884608277, 88798135150, 88710941367, 88623026691, 88534390901, 88445033796, 88354955190, 88264154916, 88172632821,
  88080388768, 87987422641, 87893734335, 87799323759, 87704190837, 87608335507, 87511757720, 87414457441, 87316434648, 87217689330,
  87118221490, 87018031142, 86917118310, 86815483031, 86713125351, 86610045327, 86506243026, 86401718523, 86296471903, 86190503260,
  86083812696, 85976400321, 85868266253, 85759410616, 85649833542, 85539535169, 85428515642, 85316775112, 85204313734, 85091131669,
  84977229083, 84862606146, 84747263032, 84631199920, 84514416991, 84396914434, 84278692451, 84159751246, 84040091024, 83919711990,
  83798614350, 83676798310, 83554264076, 83431011854, 83307041853, 83182354281, 83056949343, 82930827244, 82803988184, 82676432361,
  82548159969, 82419171200, 82289466242, 82159045277, 82027908483, 81896056034, 81763488098, 81630204837, 81496206407, 81361492958,
  81226064636, 81089921580, 80953063922, 80815491783, 80677205278, 80538204510, 80398489575, 80258060557, 80116917531, 79975060560,
  79832489695, 79689204976, 79545206431, 79400494074, 79255067906, 79108927915, 78962074075, 78814506344, 78666224664, 78517228960,
  78367519141, 78217095098, 78065956704, 77914103813, 77761536260, 77608253858, 77454256400, 77299543657, 77144115377, 76987971286,
  76831111082, 76673534441, 76515241010, 76356230409, 76196502231, 76036056037, 75874891360, 75713007699, 75550404520, 75387081254,
  75223037295, 75058271998, 74892784679, 74726574611, 74559641022, 74391983096, 74223599967, 74054490718, 73884654378, 73714089919,
  73542796251, 73370772221, 73198016606, 73024528111, 72850305361, 72675346896, 72499651166, 72323216519, 72146041194, 71968123310,
  71789460850, 71610051644, 71429893348, 71248983407, 71067323945, 70884917129, 70701765007, 70517869465, 70333232437, 70147855818,
  69961742187, 69774892762, 69587309370, 69398993800, 69209947804, 69020173097, 68829671356, 68638444222, 68446493297, 68253820100,
  68060426160, 67866312967, 67671481973, 67475934593, 67279672204, 67082696097, 66885007573, 66686607894, 66487498284, 66287679929,
  66087153926, 65885921383, 65683983369, 65481340914, 65277995009, 65073946604, 64869196609, 64663745895, 64457595238, 64250745428,
  64043197214, 63834951303, 63626008361, 63416369012, 63206034512, 62995006635, 62783285746, 62570872280, 62357766513, 62143968678,
  61929479080, 61714297860, 61498425113, 61281861620, 61064607375, 60846662328, 60628026378, 60408699377, 60188681126, 59967971379,
  59746569969, 59524476544, 59301690702, 59078211986, 58854040025, 58629174252, 58403614045, 58177358870, 57950407988, 57722761046,
  57494417333, 57265375925, 57035635836, 56805196017, 56574055354, 56342212827, 56109667185, 55876417109, 55642461208, 55407798018,
  55172426174, 54936344060, 54699549980, 54462042159, 54223819001, 53984878700, 53745218959, 53504837812, 53263733103, 53021902409,
  52779343524, 52536053795, 52292030863, 52047271815, 51801773923, 51555534258, 51308549755, 51060817248, 50812333411, 50563094745,
  50313097635, 50062338311, 49810812843, 49558517150, 49305446932, 49051597893, 48796965343, 48541544384, 48285329897, 48028316528,
  47770498670, 47511870454, 47252425720, 46992158007, 46731060523, 46469126210, 46206347511, 45942716453, 45678224607, 45412863045,
  45146622287, 44879492244, 44611462147, 44342520499, 44072654882, 43801851890, 43530096972, 43257374231, 42983666181, 42708953381,
  42433213987, 42156423088, 41878550988, 41600203239, 41321387765, 41042091185, 40762294516, 40482005699, 40201221854, 39920033675,
  39638266863, 39356001703, 39073235184, 38789964252, 38506185813, 38221896728, 37937093816, 37651773850, 37365927656, 37079557820,
  36792660975, 36505233703, 36217272538, 35928773959, 35639728205, 35350137847, 35059999205, 34769308553, 34478062083, 34186249473,
  33893873282, 33600929546, 33307414209, 33013323163, 32718652233, 32423397175, 32127553674, 31831110415, 31534069871, 31236427504,
  30938178696, 30639318746, 30339842873, 30039833983, 29739360454, 29438240947, 29136485075, 28834072559, 28530997899, 28227270882,
  27922870420, 27617790719, 27312120896, 27005759759, 26698701127, 26390938724, 26082466113, 25773276738, 25463363921, 25152737960,
  24841374693, 24529266998, 24216407559, 23902806930, 23588439432, 23273297274, 22957391165, 22640694167, 22323255473, 22005028224,
  21685984164, 21366114288, 21045409319, 20723859760, 20401476721, 20078229290, 19754107187, 19429099870, 19103196460, 18776408267,
  18448701278, 18120063637, 17790483155, 17459981574, 17128529743, 16796062280, 16462619734, 16128175631, 15792692857, 15456197272,
  15118628715, 14780022610, 14440304561, 14099495770, 13757567445, 13414498763, 13070273815, 12724868327, 12378256821, 12030420401,
  11681335432, 11330977414, 10979322623, 10626338749, 10272021754, 9916316308, 9559190582, 9200611018, 8840541882, 8478944979,
  8115780529, 7751004978, 7384572900, 7016434956, 6646549699, 6274845267, 5901259860, 5525726450, 5148171516, 4768514368,
  4386666580, 4002529591, 3615997841, 3226940235, 2835215809, 2440662459, 2043090601, 1642277713, 1237952135, 829782088,
  417347107, 0]

private def eVec130 : List Nat :=
[0, 3761098, 7519058, 11273846, 15025428, 18773771, 22518842, 26260607, 29999033, 33734087,
  37465736, 41193946, 44918684, 48639918, 52357614, 56071741, 59782264, 63489151, 67192370, 70891888,
  74587672, 78279690, 81967909, 85652298, 89332823, 93009453, 96682156, 100350899, 104015650, 107676377,
  111333048, 114985633, 118634098, 122278412, 125918543, 129554461, 133186132, 136813527, 140436613, 144055359,
  147669734, 151279707, 154885247, 158486323, 162082903, 165674956, 169262453, 172845362, 176423652, 179997294,
  183566255, 187130507, 190690017, 194244757, 197794696, 201339803, 204880049, 208415403, 211945835, 215471317,
  218991816, 222507305, 226017753, 229523130, 233023408, 236518556, 240008545, 243493346, 246972930, 250447267,
  253916328, 257380085, 260838508, 264291568, 267739237, 271181486, 274618286, 278049609, 281475426, 284895709,
  288310429, 291719558, 295123068, 298520931, 301913119, 305299603, 308680357, 312055352, 315424560, 318787953,
  322145505, 325497188, 328842974, 332182836, 335516747, 338844679, 342166605, 345482499, 348792334, 352096082,
  355393717, 358685212, 361970541, 365249677, 368522593, 371789264, 375049662, 378303763, 381551539, 384792964,
  388028013, 391256660, 394478879, 397694645, 400903931, 404106712, 407302962, 410492657, 413675771, 416852279,
  420022156, 423185376, 426341915, 429491747, 432634849, 435771195, 438900761, 442023523, 445139455, 448248533,
  451350734, 454446032, 457534405, 460615828, 463690276, 466757727, 469818156, 472871540, 475917855, 478957078,
  481989185, 485014153, 488031959, 491042580, 494045992, 497042173, 500031100, 503012749, 505987099, 508954127,
  511913810, 514866126, 517811052, 520748567, 523678647, 526601272, 529516418, 532424065, 535324190, 538216772,
  541101789, 543979219, 546849041, 549711234, 552565777, 555412648, 558251826, 561083291, 563907021, 566722995,
  569531194, 572331596, 575124180, 577908927, 580685816, 583454827, 586215939, 588969133, 591714389, 594451687,
  597181006, 599902328, 602615632, 605320900, 608018111, 610707247, 613388288, 616061216, 618726010, 621382653,
  624031125, 626671408, 629303483, 631927331, 634542934, 637150274, 639749332, 642340090, 644922530, 647496634,
  650062384, 652619763, 655168752, 657709334, 660241492, 662765208, 665280465, 667787245, 670285532, 672775308,
  675256557, 677729261, 680193404, 682648969, 685095940, 687534300, 689964033, 692385123, 694797553, 697201307,
  699596370, 701982725, 704360357, 706729250, 709089389, 711440757, 713783340, 716117122, 718442088, 720758223,
  723065512, 725363941, 727653493, 729934155, 732205912, 734468749, 736722653, 738967608, 741203600, 743430616,
  745648641, 747857662, 750057664, 752248634, 754430558, 756603422, 758767214, 760921920, 763067527, 765204021,
  767331389, 769449619, 771558698, 773658613, 775749351, 777830899, 779903246, 781966379, 784020286, 786064954,
  788100372, 790126527, 792143408, 794151002, 796149299, 798138287, 800117954, 802088289, 804049280, 806000917,
  807943188, 809876083, 811799590, 813713699, 815618399, 817513679, 819399530, 821275940, 823142900, 825000399,
  826848427, 828686975, 830516032, 832335588, 834145634, 835946161, 837737159, 839518618, 841290529, 843052883,
  844805671, 846548884, 848282513, 850006549, 851720984, 853425810, 855121016, 856806596, 858482541, 860148842,
  861805492, 863452483, 865089807, 866717455, 868335421, 869943696, 871542274, 873131146, 874710307, 876279747,
  877839461, 879389441, 880929680, 882460172, 883980911, 885491888, 886993098, 888484535, 889966192, 891438062,
  892900141, 894352422, 895794898, 897227565, 898650417, 900063447, 901466651, 902860022, 904243557, 905617249,
  906981093, 908335085, 909679219, 911013492, 912337897, 913652430, 914957088, 916251865, 917536757, 918811760,
  920076871, 921332084, 922577396, 923812803, 925038302, 926253888, 927459559, 928655311, 929841140, 931017044,
  932183019, 933339062, 934485170, 935621341, 936747572, 937863859, 938970202, 940066596, 941153040, 942229532,
  943296069, 944352650, 945399272, 946435933, 947462632, 948479368, 949486138, 950482941, 951469776, 952446641,
  953413536, 954370458, 955317409, 956254385, 957181387, 958098414, 959005465, 959902540, 960789639, 961666760,
  962533905, 963391072, 964238262, 965075474, 965902710, 966719969, 967527251, 968324557, 969111889, 969889245,
  970656627, 971414036, 972161473, 972898938, 973626434, 974343960, 975051519, 975749112, 976436740, 977114405,
  977782108, 978439852, 979087638, 979725468, 980353344, 980971269, 981579245, 982177273, 982765357, 983343499,
  983911701, 984469967, 985018298, 985556699, 986085172, 986603720, 987112346, 987611054, 988099846, 988578727,
  989047701, 989506769, 989955937, 990395209, 990824587, 991244077, 991653681, 992053406, 992443254, 992823230,
  993193339, 993553585, 993903974, 994244508, 994575195, 994896038, 995207042, 995508213, 995799556, 996081076,
  996352779, 996614670, 996866754, 997109038, 997341527, 997564227, 997777144, 997980284, 998173653, 998357258,
  998531104, 998695198, 998849546, 998994156, 999129033, 999254185, 999369619, 999475340, 999571357, 999657677,
  999734305, 999801251, 999858521, 999906123, 999944064, 999972352, 999990995, 1000000000, 999999375, 999989129,
  999969269, 999939804, 999900741, 999852089, 999793857, 999726053, 999648685, 999561762, 999465293, 999359287,
  999243753, 999118699, 998984135, 998840070, 998686513, 998523473, 998350960, 998168983, 997977552, 997776677,
  997566366, 997346631, 997117480, 996878925, 996630974, 996373638, 996106927, 995830851, 995545422, 995250648,
  994946541, 994633111, 994310370, 993978326, 993636993, 993286379, 992926497, 992557357, 992178971, 991791349,
  991394503, 990988444, 990573184, 990148733, 989715105, 989272310, 988820359, 988359266, 987889042, 987409698,
  986921247, 986423701, 985917072, 985401373, 984876615, 984342812, 983799975, 983248118, 982687253, 982117393,
  981538551, 980950740, 980353973, 979748262, 979133622, 978510065, 977877604, 977236254, 976586028, 975926939,
  975259000, 974582227, 973896632, 973202230, 972499034, 971787058, 971066317, 970336826, 969598597, 968851646,
  968095987, 967331635, 966558604, 965776909, 964986565, 964187586, 963379988, 962563785, 961738992, 960905626,
  960063700, 959213230, 958354232, 957486721, 956610712, 955726221, 954833264, 953931857, 953022014, 952103753,
  951177088, 950242036, 949298614, 948346836, 947386719, 946418281, 945441536, 944456501, 943463193, 942461628,
  941451822, 940433793, 939407557, 938373131, 937330532, 936279776, 935220880, 934153862, 933078738, 931995526,
  930904242, 929804904, 928697530, 927582136, 926458740, 925327359, 924188011, 923040713, 921885483, 920722339,
  919551298, 918372377, 917185596, 915990971, 914788521, 913578262, 912360215, 911134395, 909900822, 908659513,
  907410487, 906153762, 904889356, 903617287, 902337573, 901050234, 899755287, 898452751, 897142644, 895824984,
  894499791, 893167083, 891826878, 890479195, 889124053, 887761470, 886391466, 885014059, 883629267, 882237110,
  880837606, 879430774, 878016634, 876595204, 875166503, 873730551, 872287366, 870836968, 869379376, 867914610,
  866442690, 864963636, 863477467, 861984204, 860483867, 858976477, 857462053, 855940617, 854412188, 852876788,
  851334438, 849785158, 848228970, 846665894, 845095952, 843519165, 841935554, 840345141, 838747947, 837143995,
  835533304, 833915898, 832291798, 830661026, 829023603, 827379552, 825728895, 824071653, 822407849, 820737505,
  819060643, 817377286, 815687455, 813991174, 812288464, 810579348, 808863848, 807141987, 805413787, 803679271,
  801938461, 800191381, 798438052, 796678497, 794912740, 793140802, 791362706, 789578476, 787788133, 785991701,
  784189203, 782380660, 780566097, 778745535, 776918997, 775086507, 773248087, 771403760, 769553548, 767697475,
  765835563, 763967836, 762094315, 760215024, 758329985, 756439222, 754542756, 752640611, 750732810, 748819375,
  746900328, 744975694, 743045493, 741109749, 739168485, 737221723, 735269486, 733311796, 731348676, 729380148,
  727406235, 725426959, 723442343, 721452409, 719457180, 717456678, 715450925, 713439944, 711423756, 709402385,
  707375851, 705344179, 703307388, 701265503, 699218544, 697166533, 695109494, 693047447, 690980414, 688908418,
  686831480, 684749622, 682662865, 680571232, 678474744, 676373423, 674267290, 672156366, 670040674, 667920234,
  665795068, 663665197, 661530643, 659391427, 657247569, 655099092, 652946016, 650788361, 648626150, 646459403,
  644288141, 642112385, 639932155, 637747472, 635558371, 633364885, 631167048, 628964894, 626758455, 624547766,
  622332858, 620113764, 617890516, 615663146, 613431686, 611196167, 608956621, 606713078, 604465569, 602214125,
  599958776, 597699552, 595436483, 593169598, 590898927, 588624499, 586346343, 584064487, 581778960, 579489791,
  577197006, 574900634, 572600703, 570297240, 567990273, 565679827, 563365930, 561048608, 558727888, 556403796,
  554076358, 551745600, 549411546, 547074223, 544733656, 542389869, 540042887, 537692735, 535339438, 532983019,
  530623503, 528260912, 525895272, 523526605, 521154935, 518780285, 516402677, 514022135, 511638681, 509252338,
  506863127, 504471071, 502076191, 499678510, 497278048, 494874828, 492468871, 490060197, 487648827, 485234783,
  482818084, 480398751, 477976805, 475552266, 473125153, 470695486, 468263285, 465828570, 463391359, 460951672,
  458509529, 456064947, 453617946, 451168544, 448716760, 446262612, 443806118, 441347297, 438886165, 436422742,
  433957044, 431489090, 429018895, 426546479, 424071857, 421595047, 419116066, 416634929, 414151655, 411666259,
  409178758, 406689167, 404197503, 401703782, 399208020, 396710232, 394210434, 391708642, 389204870, 386699134,
  384191449, 381681831, 379170293, 376656851, 374141519, 371624312, 369105245, 366584331, 364061585, 361537021,
  359010652, 356482494, 353952559, 351420862, 348887415, 346352232, 343815327, 341276713, 338736403, 336194409,
  333650746, 331105426, 328558462, 326011498, 323464534, 320917570, 318370606, 315823642, 313276678, 310729714,
  308182750, 305635786, 303088822, 300541858, 297994894, 295447930, 292900966, 290354002, 287807038, 285260074,
  282713110, 280166146, 277619182, 275072218, 272525254, 269978290, 267431325, 264884360, 262337395, 259790430,
  257243465, 254696500, 252149535, 249602570, 247055605, 244508640, 241961675, 239414710, 236867745, 234320780,
  231773815, 229226850, 226679885, 224132920, 221585955, 219038990, 216492025, 213945060, 211398095, 208851130,
  206304165, 203757200, 201210235, 198663270, 196116305, 193569340, 191022375, 188475410, 185928445, 183381480,
  180834515, 178287550, 175740585, 173193620, 170646655, 168099690, 165552725, 163005760, 160458795, 157911830,
  155364865, 152817900, 150270935, 147723970, 145177005, 142630040, 140083075, 137536110, 134989145, 132442180,
  129895215, 127348250, 124801285, 122254320, 119707355, 117160390, 114613425, 112066460, 109519495, 106972530,
  104425565, 101878600, 99331635, 96784670, 94237705, 91690740, 89143775, 86596810, 84049845, 81502880,
  78955915, 76408950, 73861985, 71315020, 68768055, 66221090, 63674125, 61127160, 58580195, 56033230,
  53486265, 50939300, 48392335, 45845370, 43298405, 40751440, 38204475, 35657510, 33110545, 30563580,
  28016615, 25469650, 22922685, 20375720, 17828755, 15281790, 12734825, 10187860, 7640895, 5093930,
  2546965, 0]

private def u130 : List Nat :=
[0, 367506415, 734293324, 1100360728, 1465708626, 1830337019, 2194245907, 2557435290, 2919905168, 3281655542,
  3642686410, 4002997772, 4362589629, 4721461981, 5079614828, 5437048170, 5793762007, 6149756340, 6505031167, 6859586488,
  7213422304, 7566538615, 7918935421, 8270612722, 8621570518, 8971808810, 9321327596, 9670126877, 10018206653, 10365566924,
  10712207690, 11058128951, 11403330707, 11747812959, 12091575705, 12434618946, 12776942682, 13118546913, 13459431639, 13799596860,
  14139042576, 14477768787, 14815775494, 15153062695, 15489630391, 15825478582, 16160607268, 16495016449, 16828706125, 17161676296,
  17493926963, 17825458124, 18156269781, 18486361933, 18815734580, 19144387722, 19472321359, 19799535491, 20126030118, 20451805241,
  20776860858, 21101196970, 21424813577, 21747710680, 22069888278, 22391346371, 22712084959, 23032104043, 23351403621, 23669983694,
  23987844262, 24304985325, 24621406883, 24937108936, 25252091484, 25566354527, 25879898066, 26192722099, 26504826627, 26816211650,
  27126877168, 27436823180, 27746049687, 28054556689, 28362344186, 28669412179, 28975760666, 29281389647, 29586299123, 29890489094,
  30193959560, 30496710520, 30798741975, 31100053925, 31400646371, 31700519310, 31999672744, 32298106672, 32595821095, 32892816013,
  33189091425, 33484647332, 33779483733, 34073600630, 34366998020, 34659675905, 34951634284, 35242873158, 35533392526, 35823192389,
  36112272746, 36400633598, 36688274945, 36975196786, 37261399121, 37546881951, 37831645275, 38115689094, 38399013407, 38681618215,
  38963503518, 39244669315, 39525115608, 39804842394, 40083849675, 40362137451, 40639705721, 40916554486, 41192683746, 41468093501,
  41742783750, 42016754494, 42290005734, 42562537468, 42834349697, 43105442421, 43375815640, 43645469354, 43914403563, 44182618267,
  44450113467, 44716889163, 44982945353, 45248282039, 45512899220, 45776796896, 46039975068, 46302433735, 46564172898, 46825192556,
  47085492710, 47345073360, 47603934506, 47862076147, 48119498284, 48376200917, 48632184046, 48887447670, 49141991790, 49395816406,
  49648921518, 49901307126, 50152973231, 50403919831, 50654146927, 50903654519, 51152442607, 51400511191, 51647860270, 51894489845,
  52140399916, 52385590483, 52630061546, 52873813106, 53116845160, 53359157710, 53600750756, 53841624297, 54081778334, 54321212867,
  54559927895, 54797923418, 55035199437, 55271755951, 55507592961, 55742710465, 55977108464, 56210786958, 56443745947, 56675985431,
  56907505410, 57138305883, 57368386851, 57597748313, 57826390270, 58054312722, 58281515667, 58507999106, 58733763039, 58958807466,
  59183132387, 59406737801, 59629623709, 59851790110, 60073237005, 60293964393, 60513972274, 60733260649, 60951829516, 61169678876,
  61386808729, 61603219075, 61818909914, 62033881245, 62248133069, 62461665386, 62674478195, 62886571497, 63097945291, 63308599579,
  63518534358, 63727749630, 63936245394, 64144021651, 64351078400, 64557415642, 64763033376, 64967931603, 65172110323, 65375569535,
  65578309240, 65780329438, 65981630130, 66182211315, 66382072993, 66581215165, 66779637830, 66977340989, 67174324642, 67370588789,
  67566133431, 67760958567, 67955064198, 68148450324, 68341116945, 68533064062, 68724291675, 68914799783, 69104588388, 69293657489,
  69482007087, 69669637182, 69856547774, 70042738864, 70228210452, 70412962538, 70596995122, 70780308205, 70962901786, 71144775866,
  71325930447, 71506365526, 71686081105, 71865077184, 72043353763, 72220910842, 72397748422, 72573866502, 72749265083, 72923944165,
  73097903747, 73271143830, 73443664414, 73615465499, 73786547085, 73956909172, 74126551761, 74295474850, 74463678439, 74631162529,
  74797927119, 74963972209, 75129297799, 75293903889, 75457790479, 75620957568, 75783405156, 75945133243, 76106141828, 76266430911,
  76426000492, 76584850570, 76742981145, 76900392217, 77057083784, 77213055846, 77368308403, 77522841455, 77676655001, 77829749040,
  77982123572, 78133778596, 78284714112, 78434930120, 78584426618, 78733203606, 78881261084, 79028599051, 79175217507, 79321116451,
  79466295882, 79610755801, 79754496205, 79897517095, 80039818471, 80181400331, 80322262676, 80462405505, 80601828818, 80740532614,
  80878516893, 81015781654, 81152326897, 81288152622, 81423258829, 81557645518, 81691312688, 81824260339, 81956488472, 82087997086,
  82218786181, 82348855757, 82478205816, 82606836355, 82734747376, 82861938879, 82988410864, 83114163332, 83239196283, 83363509717,
  83487103635, 83609978038, 83732132926, 83853568300, 83974284161, 84094280510, 84213557347, 84332114674, 84449952491, 84567070799,
  84683469600, 84799148894, 84914108683, 85028348968, 85141869750, 85254671031, 85366752812, 85478115095, 85588757880, 85698681169,
  85807884964, 85916369266, 86024134077, 86131179399, 86237505232, 86343111579, 86447998441, 86552165819, 86655613715, 86758342131,
  86860351068, 86961640527, 87062210510, 87162061018, 87261192052, 87359603613, 87457295703, 87554268322, 87650521471, 87746055151,
  87840869362, 87934964104, 88028339378, 88120995184, 88212931522, 88304148391, 88394645791, 88484423721, 88573482181, 88661821171,
  88749440687, 88836340729, 88922521296, 89007982387, 89092723999, 89176746131, 89260048780, 89342631945, 89424495623, 89505639812,
  89586064509, 89665769711, 89744755416, 89823021621, 89900568323, 89977395518, 90053503204, 90128891378, 90203560036, 90277509176,
  90350738794, 90423248886, 90495039450, 90566110482, 90636461979, 90706093937, 90775006354, 90843199226, 90910672550, 90977426323,
  91043460542, 91108775204, 91173370306, 91237245846, 91300401821, 91362838229, 91424555067, 91485552333, 91545830026, 91605388143,
  91664226683, 91722345645, 91779745027, 91836424828, 91892385048, 91947625686, 92002146742, 92055948215, 92109030106, 92161392415,
  92213035143, 92263958290, 92314161858, 92363645848, 92412410262, 92460455102, 92507780370, 92554386069, 92600272202, 92645438771,
  92689885780, 92733613233, 92776621134, 92818909487, 92860478296, 92901327566, 92941457303, 92980867511, 93019558196, 93057529364,
  93094781021, 93131313173, 93167125827, 93202218989, 93236592667, 93270246867, 93303181597, 93335396864, 93366892676, 93397669040,
  93427725964, 93457063457, 93485681526, 93513580179, 93540759424, 93567219270, 93592959724, 93617980795, 93642282490, 93665864817,
  93688727784, 93710871399, 93732295669, 93753000601, 93772986202, 93792252479, 93810799438, 93828627084, 93845735423, 93862124460,
  93877794200, 93892744646, 93906975801, 93920487668, 93933280248, 93945353542, 93956707550, 93967342272, 93977257705, 93986453845,
  93994930689, 94002688230, 94009726462, 94016045376, 94021644961, 94026525206, 94030686097, 94034127619, 94036849755, 94038852488,
  94040135799, 94040699669, 94040544077, 94039669003, 94038074425, 94035760321, 94032726669, 94028973447, 94024500632, 94019308202,
  94013396135, 94006764408, 93999412999, 93991341887, 93982551050, 93973040469, 93962810123, 93951859992, 93940190058, 93927800304,
  93914690712, 93900861267, 93886311953, 93871042756, 93855053663, 93838344663, 93820915745, 93802766899, 93783898117, 93764309392,
  93744000718, 93722972091, 93701223508, 93678754967, 93655566467, 93631658010, 93607029599, 93581681237, 93555612929, 93528824684,
  93501316510, 93473088417, 93444140417, 93414472523, 93384084749, 93352977112, 93321149629, 93288602320, 93255335205, 93221348306,
  93186641646, 93151215249, 93115069142, 93078203351, 93040617905, 93002312833, 92963288166, 92923543936, 92883080175, 92841896916,
  92799994194, 92757372044, 92714030503, 92669969607, 92625189394, 92579689902, 92533471169, 92486533234, 92438876137, 92390499918,
  92341404616, 92291590271, 92241056923, 92189804611, 92137833377, 92085143259, 92031734296, 91977606526, 91922759987, 91867194716,
  91810910749, 91753908122, 91696186869, 91637747022, 91578588614, 91518711674, 91458116230, 91396802309, 91334769936, 91272019133,
  91208549920, 91144362314, 91079456331, 91013831983, 90947489279, 90880428226, 90812648825, 90744151076, 90674934974, 90605000509,
  90534347669, 90462976436, 90390886787, 90318078695, 90244552126, 90170307041, 90095343396, 90019661140, 89943260214, 89866140555,
  89788302089, 89709744737, 89630468411, 89550473013, 89469758438, 89388324569, 89306171280, 89223298434, 89139705882, 89055393462,
  88970361000, 88884608307, 88798135179, 88710941396, 88623026720, 88534390930, 88445033825, 88354955219, 88264154945, 88172632850,
  88080388797, 87987422670, 87893734364, 87799323788, 87704190866, 87608335536, 87511757749, 87414457470, 87316434677, 87217689359,
  87118221519, 87018031171, 86917118338, 86815483059, 86713125379, 86610045355, 86506243054, 86401718551, 86296471931, 86190503288,
  86083812724, 85976400349, 85868266281, 85759410644, 85649833570, 85539535197, 85428515670, 85316775140, 85204313762, 85091131697,
  84977229111, 84862606173, 84747263059, 84631199947, 84514417018, 84396914461, 84278692478, 84159751273, 84040091051, 83919712017,
  83798614377, 83676798337, 83554264103, 83431011881, 83307041880, 83182354308, 83056949370, 82930827271, 82803988210, 82676432387,
  82548159995, 82419171226, 82289466268, 82159045303, 82027908509, 81896056060, 81763488124, 81630204863, 81496206433, 81361492984,
  81226064662, 81089921606, 80953063948, 80815491809, 80677205304, 80538204535, 80398489600, 80258060582, 80116917556, 79975060585,
  79832489720, 79689205001, 79545206456, 79400494099, 79255067931, 79108927940, 78962074100, 78814506369, 78666224689, 78517228985,
  78367519166, 78217095122, 78065956728, 77914103837, 77761536284, 77608253882, 77454256424, 77299543681, 77144115401, 76987971310,
  76831111106, 76673534465, 76515241034, 76356230433, 76196502255, 76036056061, 75874891383, 75713007722, 75550404543, 75387081277,
  75223037318, 75058272021, 74892784702, 74726574634, 74559641045, 74391983119, 74223599990, 74054490741, 73884654401, 73714089942,
  73542796273, 73370772243, 73198016628, 73024528133, 72850305383, 72675346918, 72499651188, 72323216541, 72146041216, 71968123332,
  71789460872, 71610051666, 71429893370, 71248983429, 71067323966, 70884917150, 70701765028, 70517869486, 70333232458, 70147855839,
  69961742208, 69774892783, 69587309391, 69398993821, 69209947825, 69020173118, 68829671377, 68638444243, 68446493317, 68253820120,
  68060426180, 67866312987, 67671481993, 67475934613, 67279672224, 67082696117, 66885007593, 66686607914, 66487498304, 66287679949,
  66087153946, 65885921402, 65683983388, 65481340933, 65277995028, 65073946623, 64869196628, 64663745914, 64457595257, 64250745447,
  64043197233, 63834951322, 63626008380, 63416369031, 63206034530, 62995006653, 62783285764, 62570872298, 62357766531, 62143968696,
  61929479098, 61714297878, 61498425131, 61281861638, 61064607393, 60846662346, 60628026396, 60408699394, 60188681143, 59967971396,
  59746569986, 59524476561, 59301690719, 59078212003, 58854040042, 58629174269, 58403614062, 58177358887, 57950408005, 57722761063,
  57494417349, 57265375941, 57035635852, 56805196033, 56574055370, 56342212843, 56109667201, 55876417125, 55642461224, 55407798034,
  55172426190, 54936344076, 54699549995, 54462042174, 54223819016, 53984878715, 53745218974, 53504837827, 53263733118, 53021902424,
  52779343539, 52536053810, 52292030878, 52047271830, 51801773937, 51555534272, 51308549769, 51060817262, 50812333425, 50563094759,
  50313097649, 50062338325, 49810812857, 49558517164, 49305446946, 49051597907, 48796965357, 48541544397, 48285329910, 48028316541,
  47770498683, 47511870467, 47252425733, 46992158020, 46731060536, 46469126223, 46206347524, 45942716466, 45678224620, 45412863057,
  45146622299, 44879492256, 44611462159, 44342520511, 44072654894, 43801851902, 43530096984, 43257374243, 42983666193, 42708953393,
  42433213999, 42156423099, 41878550999, 41600203250, 41321387776, 41042091196, 40762294527, 40482005710, 40201221865, 39920033686,
  39638266874, 39356001714, 39073235195, 38789964262, 38506185823, 38221896738, 37937093826, 37651773860, 37365927666, 37079557830,
  36792660985, 36505233713, 36217272548, 35928773969, 35639728214, 35350137856, 35059999214, 34769308562, 34478062092, 34186249482,
  33893873291, 33600929555, 33307414218, 33013323172, 32718652242, 32423397184, 32127553682, 31831110423, 31534069879, 31236427512,
  30938178704, 30639318754, 30339842881, 30039833991, 29739360462, 29438240955, 29136485083, 28834072567, 28530997906, 28227270889,
  27922870427, 27617790726, 27312120903, 27005759766, 26698701134, 26390938731, 26082466120, 25773276745, 25463363928, 25152737967,
  24841374699, 24529267004, 24216407565, 23902806936, 23588439438, 23273297280, 22957391171, 22640694173, 22323255479, 22005028230,
  21685984170, 21366114294, 21045409324, 20723859765, 20401476726, 20078229295, 19754107192, 19429099875, 19103196465, 18776408272,
  18448701283, 18120063642, 17790483160, 17459981579, 17128529747, 16796062284, 16462619738, 16128175635, 15792692861, 15456197276,
  15118628719, 14780022614, 14440304565, 14099495774, 13757567449, 13414498767, 13070273818, 12724868330, 12378256824, 12030420404,
  11681335435, 11330977417, 10979322626, 10626338752, 10272021757, 9916316311, 9559190585, 9200611021, 8840541884, 8478944981,
  8115780531, 7751004980, 7384572902, 7016434958, 6646549701, 6274845269, 5901259862, 5525726452, 5148171518, 4768514370,
  4386666581, 4002529592, 3615997842, 3226940236, 2835215810, 2440662460, 2043090602, 1642277714, 1237952136, 829782089,
  417347108, 0]

private def c169_out : List Nat :=
[0, 345957187, 691278438, 1035963472, 1380012007, 1723423763, 2066198459, 2408335816, 2749835555, 3090697399,
  3430921070, 3770506291, 4109452787, 4447760283, 4785428504, 5122457176, 5458846027, 5794594783, 6129703174, 6464170928,
  6797997775, 7131183445, 7463727669, 7795630179, 8126890708, 8457508989, 8787484755, 9116817741, 9445507682, 9773554315,
  10100957376, 10427716602, 10753831731, 11079302502, 11404128654, 11728309927, 12051846062, 12374736800, 12696981884, 13018581056,
  13339534059, 13659840638, 13979500538, 14298513504, 14616879283, 14934597621, 15251668266, 15568090966, 15883865470, 16198991528,
  16513468890, 16827297307, 17140476531, 17453006314, 17764886409, 18076116569, 18386696549, 18696626104, 19005904990, 19314532963,
  19622509781, 19929835200, 20236508980, 20542530879, 20847900657, 21152618075, 21456682893, 21760094874, 22062853780, 22364959373,
  22666411418, 22967209679, 23267353921, 23566843910, 23865679412, 24163860195, 24461386026, 24758256673, 25054471906, 25350031494,
  25644935207, 25939182817, 26232774095, 26525708814, 26817986747, 27109607667, 27400571349, 27690877567, 27980526097, 28269516716,
  28557849201, 28845523329, 29132538878, 29418895627, 29704593356, 29989631845, 30274010875, 30557730227, 30840789683, 31123189026,
  31404928040, 31686006509, 31966424217, 32246180950, 32525276494, 32803710635, 33081483161, 33358593859, 33635042518, 33910828928,
  34185952878, 34460414159, 34734212561, 35007347877, 35279819899, 35551628420, 35822773234, 36093254134, 36363070916, 36632223376,
  36900711309, 37168534512, 37435692783, 37702185920, 37968013721, 38233175986, 38497672515, 38761503108, 39024667566, 39287165691,
  39548997285, 39810162152, 40070660095, 40330490918, 40589654426, 40848150425, 41105978720, 41363139119, 41619631428, 41875455455,
  42130611009, 42385097899, 42638915934, 42892064925, 43144544683, 43396355018, 43647495743, 43897966671, 44147767615, 44396898388,
  44645358805, 44893148681, 45140267831, 45386716071, 45632493218, 45877599089, 46122033502, 46365796276, 46608887229, 46851306181,
  47093052952, 47334127363, 47574529234, 47814258388, 48053314647, 48291697834, 48529407772, 48766444285, 49002807198, 49238496336,
  49473511525, 49707852591, 49941519361, 50174511662, 50406829322, 50638472169, 50869440032, 51099732741, 51329350126, 51558292018,
  51786558248, 52014148648, 52241063050, 52467301286, 52692863190, 52917748596, 53141957339, 53365489253, 53588344174, 53810521938,
  54032022382, 54252845343, 54472990658, 54692458166, 54911247705, 55129359115, 55346792236, 55563546908, 55779622972, 55995020270,
  56209738643, 56423777934, 56637137987, 56849818644, 57061819750, 57273141150, 57483782689, 57693744213, 57903025568, 58111626600,
  58319547158, 58526787089, 58733346241, 58939224464, 59144421607, 59348937520, 59552772053, 59755925058, 59958396386, 60160185890,
  60361293422, 60561718836, 60761461985, 60960522723, 61158900906, 61356596388, 61553609026, 61749938676, 61945585194, 62140548439,
  62334828268, 62528424539, 62721337112, 62913565846, 63105110601, 63295971238, 63486147617, 63675639600, 63864447050, 64052569828,
  64240007798, 64426760823, 64612828767, 64798211495, 64982908872, 65166920763, 65350247035, 65532887553, 65714842185, 65896110798,
  66076693260, 66256589439, 66435799204, 66614322424, 66792158969, 66969308709, 67145771515, 67321547257, 67496635807, 67671037037,
  67844750818, 68017777024, 68190115527, 68361766201, 68532728920, 68703003557, 68872589988, 69041488087, 69209697729, 69377218790,
  69544051146, 69710194673, 69875649249, 70040414750, 70204491053, 70367878037, 70530575579, 70692583558, 70853901853, 71014530343,
  71174468908, 71333717428, 71492275783, 71650143854, 71807321521, 71963808667, 72119605173, 72274710921, 72429125794, 72582849674,
  72735882446, 72888223992, 73039874197, 73190832945, 73341100122, 73490675612, 73639559301, 73787751076, 73935250822, 74082058427,
  74228173778, 74373596763, 74518327270, 74662365188, 74805710406, 74948362813, 75090322299, 75231588755, 75372162071, 75512042139,
  75651228850, 75789722097, 75927521772, 76064627769, 76201039981, 76336758302, 76471782627, 76606112851, 76739748869, 76872690578,
  77004937874, 77136490654, 77267348815, 77397512256, 77526980875, 77655754571, 77783833244, 77911216793, 78037905119, 78163898123,
  78289195707, 78413797773, 78537704223, 78660914960, 78783429888, 78905248911, 79026371934, 79146798861, 79266529598, 79385564051,
  79503902127, 79621543732, 79738488775, 79854737163, 79970288804, 80085143608, 80199301483, 80312762340, 80425526089, 80537592641,
  80648961907, 80759633798, 80869608227, 80978885106, 81087464348, 81195345866, 81302529574, 81409015386, 81514803216, 81619892979,
  81724284590, 81827977964, 81930973017, 82033269666, 82134867826, 82235767414, 82335968347, 82435470541, 82534273914, 82632378383,
  82729783866, 82826490281, 82922497545, 83017805576, 83112414293, 83206323613, 83299533454, 83392043734, 83483854371, 83574965283,
  83665376388, 83755087603, 83844098845, 83932410032, 84020021080, 84106931906, 84193142426, 84278652555, 84363462208, 84447571300,
  84530979746, 84613687459, 84695694353, 84777000341, 84857605336, 84937509252, 85016712002, 85095213499, 85173013656, 85250112386,
  85326509603, 85402205220, 85477199152, 85551491312, 85625081615, 85697969976, 85770156310, 85841640533, 85912422561, 85982502311,
  86051879700, 86120554646, 86188527067, 86255796882, 86322364011, 86388228374, 86453389893, 86517848489, 86581604085, 86644656604,
  86707005970, 86768652109, 86829594946, 86889834408, 86949370422, 87008202917, 87066331822, 87123757068, 87180478585, 87236496306,
  87291810163, 87346420091, 87400326025, 87453527900, 87506025654, 87557819224, 87608908550, 87659293571, 87708974228, 87757950463,
  87806222219, 87853789439, 87900652068, 87946810052, 87992263338, 88037011872, 88081055603, 88124394481, 88167028455, 88208957476,
  88250181496, 88290700467, 88330514343, 88369623077, 88408026624, 88445724939, 88482717979, 88519005700, 88554588059, 88589465014,
  88623636524, 88657102547, 88689863043, 88721917971, 88753267291, 88783910964, 88813848951, 88843081212, 88871607708, 88899428401,
  88926543252, 88952952223, 88978655274, 89003652368, 89027943465, 89051528526, 89074407512, 89096580383, 89118047099, 89138807620,
  89158861905, 89178209912, 89196851598, 89214786921, 89232015836, 89248538299, 89264354263, 89279463682, 89293866507, 89307562688,
  89320552175, 89332834914, 89344410852, 89355279932, 89365442096, 89374897284, 89383645434, 89391686481, 89399020359, 89405646998,
  89411566325, 89416778265, 89421282739, 89425079666, 89428168960, 89430550533, 89432224291, 89433190137, 89433447969, 89432997680,
  89431839158, 89429972287, 89427396943, 89424112998, 89420120315, 89415418752, 89410008158, 89403888373, 89397059251, 89389520661,
  89381272488, 89372314628, 89362646991, 89352269497, 89341182079, 89329384680, 89316877256, 89303659773, 89289732209, 89275094551,
  89259746797, 89243688957, 89226921049, 89209443101, 89191255152, 89172357249, 89152749450, 89132431820, 89111404434, 89089667376,
  89067220739, 89044064623, 89020199138, 88995624403, 88970340543, 88944347692, 88917645990, 88890235586, 88862116635, 88833289299,
  88803753747, 88773510154, 88742558702, 88710899579, 88678532979, 88645459102, 88611678154, 88577190346, 88541995895, 88506095024,
  88469487961, 88432174937, 88394156189, 88355431961, 88316002499, 88275868054, 88235028880, 88193485235, 88151237382, 88108285586,
  88064630117, 88020271248, 87975209254, 87929444415, 87882977012, 87835807329, 87787935653, 87739362273, 87690087480, 87640111568,
  87589434832, 87538057568, 87485980075, 87433202652, 87379725601, 87325549223, 87270673820, 87215099696, 87158827155, 87101856502,
  87044188041, 86985822077, 86926758914, 86866998856, 86806542206, 86745389268, 86683540344, 86620995739, 86557755761, 86493820717,
  86429190913, 86363866651, 86297848232, 86231135955, 86163730116, 86095631007, 86026838921, 85957354147, 85887176971, 85816307675,
  85744746537, 85672493831, 85599549826, 85525914788, 85451588978, 85376572651, 85300866059, 85224469446, 85147383053, 85069607115,
  84991141860, 84911987511, 84832144287, 84751612399, 84670392053, 84588483446, 84505886769, 84422602204, 84338629927, 84253970105,
  84168622896, 84082588450, 83995866907, 83908458400, 83820363051, 83731580971, 83642112263, 83551957020, 83461115323, 83369587242,
  83277372836, 83184472151, 83090885222, 82996612070, 82901652704, 82806007120, 82709675298, 82612657206, 82514952795, 82416562003,
  82317484750, 82217720941, 82117270463, 82016133186, 81914308963, 81811797625, 81708598987, 81604712841, 81500138961, 81394877098,
  81288926979, 81182288310, 81074960770, 80966944014, 80858237670, 80748841337, 80638754585, 80527976955, 80416507954, 80304347057,
  80191493703, 80077947294, 79963707192, 79848772716, 79733143142, 79616817699, 79499795563, 79382075859, 79263657650, 79144539937,
  79024721651, 78904201646, 78782978691, 78661051459, 78538418513, 78415078284, 78291032651, 78166283838, 78040834215, 77914685582,
  77787839715, 77660298345, 77532063206, 77403136012, 77273518455, 77143212206, 77012218888, 76880540130, 76748177540, 76615132703,
  76481407185, 76347002502, 76211920123, 76076161550, 75939728317, 75802621829, 75664843440, 75526394596, 75387276691, 75247491129,
  75107039431, 74965922900, 74824142787, 74681700351, 74538596887, 74394833612, 74250411719, 74105332381, 73959596748, 73813205950,
  73666161124, 73518463386, 73370113800, 73221113406, 73071463255, 72921164375, 72770217835, 72618624619, 72466385592, 72313501661,
  72159973711, 72005803158, 71850990378, 71695536221, 71539441514, 71382707059, 71225333637, 71067322005, 70908672897, 70749387024,
  70589465037, 70428907599, 70267715350, 70105888905, 69943428855, 69780335767, 69616610147, 69452252513, 69287263358, 69121643150,
  68955392331, 68788511281, 68621000392, 68452860029, 68284090533, 68114692217, 67944665368, 67774010246, 67602727084, 67430816047,
  67258277313, 67085111033, 66911317328, 66736896293, 66561847991, 66386172978, 66209872210, 66032945564, 65855392975, 65677214259,
  65498409199, 65318977639, 65138919297, 64958233860, 64776921544, 64594981964, 64412414701, 64229219302, 64045395278, 63860942104,
  63675859218, 63490146124, 63303802184, 63116826722, 62929219024, 62740978441, 62552104176, 62362595392, 62172451318, 61981671031,
  61790253902, 61598199029, 61405505349, 61212171750, 61018197074, 60823580112, 60628319729, 60432414612, 60235863397, 60038664664,
  59840816937, 59642318817, 59443168710, 59243364962, 59042905857, 58841789818, 58640015103, 58437579595, 58234481429, 58030718594,
  57826288871, 57621190207, 57415420205, 57208976692, 57001857068, 56794058873, 56585579490, 56376416196, 56166566189, 55956026540,
  55744794185, 55532865968, 55320238610, 55106908707, 54892872735, 54678126998, 54462667799, 54246491135, 54029592837, 53811968562,
  53593613781, 53374523766, 53154693580, 52934118058, 52712791795, 52490709126, 52267864174, 52044250670, 51819862016, 51594691255,
  51368731035, 51141973568, 50914410589, 50686033295, 50456832309, 50226797530, 49995918081, 49764182184, 49531577004, 49298088455,
  49063700916, 48828396873, 48592156386, 48354955422, 48117364917, 47879444710, 47641222047, 47402602506, 47163584285, 46924161296,
  46684335963, 46444106427, 46203470807, 45962427204, 45720969309, 45479099574, 45236816039, 44994116721, 44750999619, 44507458188,
  44263485798, 44019089491, 43774276394, 43529025896, 43283331138, 43037208667, 42790651592, 42543662451, 42296262935, 42048417268,
  41800118306, 41551368541, 41302175400, 41052526678, 40802419945, 40551852733, 40300822564, 40049326918, 39797368349, 39544944309,
  39292047044, 39038673898, 38784827459, 38530505038, 38275714556, 38020442630, 37764670274, 37508405426, 37251645203, 36994480297,
  36736736405, 36478493811, 36219749499, 35960500414, 35700743457, 35440475487, 35179693319, 34918393724, 34656567523, 34394217301,
  34131339686, 33867931257, 33603988543, 33339508022, 33074479927, 32808906827, 32542785038, 32276110829, 32008880389, 31741083391,
  31472722391, 31203793421, 30934292420, 30664215276, 30393557810, 30122315773, 29850484845, 29578053707, 29305024827, 29031393662,
  28757155588, 28482305900, 28206839811, 27930840222, 27654375506, 27377264318, 27099516266, 26821111064, 26542043206, 26262322473,
  25981927771, 25700853300, 25419188170, 25136831182, 24853776148, 24570016785, 24285546648, 24000359174, 23714447677, 23427822448,
  23140459316, 22852351150, 22563490626, 22273888290, 21983518453, 21692373315, 21400463575, 21107762284, 20814318626, 20520085731,
  20225035332, 19929158412, 19632445682, 19334887634, 19036495365, 18737237951, 18437105097, 18136086248, 17834170509, 17531369177,
  17227648223, 16922995774, 16617399624, 16310881498, 16003412227, 15694926410, 15385464575, 15075000229, 14763496235, 14450978430,
  14137386629, 13822756232, 13507012818, 13190177559, 12872221636, 12553124194, 12232869292, 11911432622, 11588788671, 11264918503,
  10939798443, 10613403949, 10285711249, 9956687983, 9626330062, 9294582098, 8961412202, 8626786748, 8290669932, 7953023480,
  7613807528, 7272978428, 6930490652, 6586294749, 6240349146, 5892581839, 5542930872, 5191329037, 4837702608, 4481970659,
  4124044489, 3763825211, 3401206874, 3036057907, 2668236747, 2297580524, 1923898630, 1546967111, 1166512159, 782198413,
  393598245, 0]

private def c170_m0 : List Nat :=
[0, 311805144, 623006332, 933603508, 1243596615, 1552985596, 1861770395, 2169950956, 2477527222, 2784499138,
  3090866647, 3396629694, 3701788223, 4006342179, 4310291507, 4613636151, 4916376056, 5218511167, 5520041430, 5820966789,
  6121287191, 6421002580, 6720112903, 7018618106, 7316518134, 7613812934, 7910502452, 8206586634, 8502065427, 8796938778,
  9091206634, 9384868941, 9677925647, 9970376699, 10262222044, 10553461630, 10844095405, 11134123316, 11423545311, 11712361339,
  12000571347, 12288175284, 12575173098, 12861564738, 13147350153, 13432529291, 13717102102, 14001068535, 14284428539, 14567182063,
  14849329058, 15130869472, 15411803256, 15692130360, 15971850733, 16250964326, 16529471090, 16807370975, 17084663932, 17361349911,
  17637428864, 17912900741, 18187765494, 18462023074, 18735673433, 19008716523, 19281152295, 19552980701, 19824201694, 20094815226,
  20364821249, 20634219716, 20903010579, 21171193792, 21438769307, 21705737078, 21972097057, 22237849199, 22502993457, 22767529785,
  23031458137, 23294778466, 23557490728, 23819594876, 24081090865, 24341978650, 24602258186, 24861929428, 25120992331, 25379446851,
  25637292943, 25894530563, 26151159666, 26407180209, 26662592148, 26917395440, 27171590041, 27425175907, 27678152996, 27930521265,
  28182280671, 28433431171, 28683972723, 28933905285, 29183228815, 29431943271, 29680048612, 29927544795, 30174431780, 30420709526,
  30666377991, 30911437135, 31155886917, 31399727297, 31642958235, 31885579691, 32127591625, 32368993997, 32609786768, 32849969899,
  33089543350, 33328507083, 33566861060, 33804605241, 34041739589, 34278264065, 34514178632, 34749483252, 34984177888, 35218262502,
  35451737057, 35684601516, 35916855843, 36148500001, 36379533954, 36609957666, 36839771101, 37068974223, 37297566997, 37525549388,
  37752921360, 37979682879, 38205833910, 38431374418, 38656304370, 38880623731, 39104332467, 39327430545, 39549917931, 39771794592,
  39993060495, 40213715606, 40433759894, 40653193325, 40872015868, 41090227490, 41307828159, 41524817843, 41741196511, 41956964132,
  42172120674, 42386666106, 42600600398, 42813923518, 43026635437, 43238736123, 43450225547, 43661103679, 43871370488, 44081025945,
  44290070021, 44498502686, 44706323911, 44913533666, 45120131923, 45326118653, 45531493827, 45736257416, 45940409392, 46143949727,
  46346878392, 46549195360, 46750900602, 46951994090, 47152475796, 47352345693, 47551603753, 47750249948, 47948284251, 48145706635,
  48342517072, 48538715535, 48734301997, 48929276431, 49123638810, 49317389107, 49510527296, 49703053350, 49894967242, 50086268947,
  50276958437, 50467035687, 50656500670, 50845353361, 51033593734, 51221221763, 51408237422, 51594640686, 51780431529, 51965609926,
  52150175852, 52334129282, 52517470191, 52700198554, 52882314347, 53063817545, 53244708124, 53424986060, 53604651329, 53783703907,
  53962143770, 54139970895, 54317185258, 54493786837, 54669775608, 54845151548, 55019914635, 55194064847, 55367602161, 55540526555,
  55712838008, 55884536498, 56055622003, 56226094502, 56395953975, 56565200400, 56733833757, 56901854026, 57069261187, 57236055220,
  57402236105, 57567803823, 57732758355, 57897099682, 58060827786, 58223942648, 58386444250, 58548332575, 58709607605, 58870269323,
  59030317712, 59189752755, 59348574436, 59506782739, 59664377648, 59821359147, 59977727222, 60133481857, 60288623038, 60443150751,
  60597064981, 60750365715, 60903052939, 61055126641, 61206586807, 61357433425, 61507666483, 61657285970, 61806291873, 61954684182,
  62102462885, 62249627972, 62396179433, 62542117258, 62687441437, 62832151961, 62976248821, 63119732009, 63262601516, 63404857334,
  63546499455, 63687527872, 63827942578, 63967743566, 64106930830, 64245504363, 64383464160, 64520810215, 64657542523, 64793661079,
  64929165878, 65064056915, 65198334187, 65331997690, 65465047420, 65597483373, 65729305547, 65860513939, 65991108546, 66121089366,
  66250456397, 66379209637, 66507349084, 66634874736, 66761786593, 66888084653, 67013768916, 67138839380, 67263296046, 67387138912,
  67510367979, 67632983246, 67754984713, 67876372380, 67997146248, 68117306317, 68236852586, 68355785057, 68474103729, 68591808604,
  68708899681, 68825376961, 68941240444, 69056490131, 69171126021, 69285148115, 69398556413, 69511350915, 69623531620, 69735098528,
  69846051639, 69956390952, 70066116465, 70175228177, 70283726087, 70391610192, 70498880491, 70605536980, 70711579656, 70817008515,
  70921823554, 71026024767, 71129612149, 71232585695, 71334945397, 71436691249, 71537823242, 71638341367, 71738245616, 71837535979,
  71936212445, 72034275004, 72131723646, 72228558359, 72324779132, 72420385954, 72515378813, 72609757697, 72703522595, 72796673495,
  72889210386, 72981133256, 73072442093, 73163136886, 73253217625, 73342684298, 73431536895, 73519775406, 73607399820, 73694410128,
  73780806321, 73866588391, 73951756329, 74036310127, 74120249778, 74203575275, 74286286613, 74368383785, 74449866787, 74530735614,
  74610990263, 74690630730, 74769657013, 74848069111, 74925867023, 75003050748, 75079620287, 75155575641, 75230916813, 75305643805,
  75379756621, 75453255266, 75526139744, 75598410062, 75670066227, 75741108247, 75811536131, 75881349888, 75950549528, 76019135063,
  76087106505, 76154463867, 76221207163, 76287336408, 76352851617, 76417752807, 76482039995, 76545713199, 76608772439, 76671217735,
  76733049107, 76794266577, 76854870168, 76914859902, 76974235805, 77032997901, 77091146216, 77148680776, 77205601609, 77261908744,
  77317602209, 77372682034, 77427148249, 77481000885, 77534239975, 77586865551, 77638877646, 77690276294, 77741061530, 77791233389,
  77840791907, 77889737120, 77938069066, 77985787783, 78032893308, 78079385681, 78125264941, 78170531127, 78215184280, 78259224440,
  78302651648, 78345465946, 78387667375, 78429255977, 78470231795, 78510594870, 78550345245, 78589482963, 78628008066, 78665920597,
  78703220599, 78739908115, 78775983188, 78811445860, 78846296173, 78880534170, 78914159892, 78947173382, 78979574681, 79011363829,
  79042540868, 79073105837, 79103058775, 79132399722, 79161128716, 79189245794, 79216750993, 79243644348, 79269925895, 79295595668,
  79320653699, 79345100020, 79368934662, 79392157654, 79414769024, 79436768799, 79458157004, 79478933663, 79499098797, 79518652427,
  79537594571, 79555925245, 79573644464, 79590752240, 79607248584, 79623133504, 79638407004, 79653069088, 79667119757, 79680559007,
  79693386834, 79705603229, 79717208181, 79728201675, 79738583694, 79748354215, 79757513213, 79766060659, 79773996520, 79781320758,
  79788033331, 79794134192, 79799623290, 79804500568, 79808765964, 79812419411, 79815460835, 79817890156, 79819707289, 79820912140,
  79821504609, 79821484588, 79820851960, 79819606600, 79817748373, 79815277153, 79812192824, 79808495281, 79804184431, 79799260189,
  79793722479, 79787571233, 79780806392, 79773427903, 79765435721, 79756829811, 79747610143, 79737776695, 79727329452, 79716268407,
  79704593559, 79692304914, 79679402483, 79665886285, 79651756345, 79637012694, 79621655368, 79605684410, 79589099867, 79571901794,
  79554090250, 79535665301, 79516627016, 79496975471, 79476710745, 79455832923, 79434342093, 79412238349, 79389521787, 79366192508,
  79342250618, 79317696225, 79292529442, 79266750384, 79240359171, 79213355925, 79185740773, 79157513843, 79128675267, 79099225179,
  79069163716, 79038491020, 79007207232, 78975312496, 78942806958, 78909690765, 78875964067, 78841627016, 78806679764, 78771122466,
  78734955277, 78698178354, 78660791854, 78622795935, 78584190757, 78544976479, 78505153261, 78464721264, 78423680648, 78382031574,
  78339774202, 78296908692, 78253435205, 78209353899, 78164664933, 78119368465, 78073464651, 78026953648, 77979835610, 77932110690,
  77883779040, 77834840810, 77785296149, 77735145202, 77684388114, 77633025030, 77581056098, 77528481463, 77475301267, 77421515650,
  77367124746, 77312128688, 77256527603, 77200321616, 77143510850, 77086095423, 77028075449, 76969451038, 76910222293, 76850389314,
  76789952194, 76728911022, 76667265882, 76605016851, 76542164000, 76478707395, 76414647095, 76349983153, 76284715615, 76218844520,
  76152369903, 76085291791, 76017610203, 75949325151, 75880436639, 75810944662, 75740849206, 75670150250, 75598847763, 75526941705,
  75454432025, 75381318665, 75307601555, 75233280615, 75158355754, 75082826871, 75006693855, 74929956581, 74852614914, 74774668705,
  74696117793, 74616962004, 74537201150, 74456835031, 74375863431, 74294286119, 74212102850, 74129313364, 74045917383, 73961914614,
  73877304745, 73792087448, 73706262376, 73619829163, 73532787423, 73445136750, 73356876717, 73268006876, 73178526755, 73088435860,
  72997733670, 72906419641, 72814493200, 72721953747, 72628800652, 72535033257, 72440650869, 72345652764, 72250038182, 72153806325,
  72056956356, 71959487397, 71861398525, 71762688771, 71663357114, 71563402480, 71462823737, 71361619689, 71259789072, 71157330545,
  71054242684, 70950523968, 70846172769, 70741187326, 70635569088, 70529319487, 70422440297, 70314933442, 70206800280, 70098042150,
  69988660347, 69878656173, 69768030912, 69656785828, 69544922167, 69432441131, 69319343929, 69205631751, 69091305770, 68976367138,
  68860816963, 68744656307, 68627886267, 68510507977, 68392522442, 68273930620, 68154733561, 68034932270, 67914527759, 67793521163,
  67671913398, 67549705335, 67426897853, 67303491870, 67179488227, 67054887745, 66929691226, 66803899453, 66677513190, 66550533210,
  66422960268, 66294795068, 66166038294, 66036690643, 65906752790, 65776225454, 65645109270, 65513404759, 65381112484, 65248232988,
  65114767346, 64980715599, 64846078262, 64710855828, 64575048769, 64438657537, 64301682562, 64164124254, 64025983000, 63887259131,
  63747952992, 63608064906, 63467595174, 63326544074, 63184911863, 63042698738, 62899904910, 62756530567, 62612575875, 62468040975,
  62322925948, 62177230889, 62030955869, 61884100934, 61736666106, 61588651383, 61440056738, 61290882117, 61141127402, 60990792489,
  60839877248, 60688381522, 60536305129, 60383647858, 60230409988, 60076592198, 59922194097, 59767215352, 59611655513, 59455514100,
  59298790694, 59141484754, 58983595708, 58825123511, 58666067524, 58506427075, 58346201458, 58185389935, 58023991733, 57862006044,
  57699432125, 57536269096, 57372516040, 57208172001, 57043236093, 56877707282, 56711584495, 56544866729, 56377552828, 56209641931,
  56041132907, 55872024466, 55702315272, 55532003943, 55361089048, 55189569230, 55017442958, 54844708650, 54671364671, 54497409332,
  54322841019, 54147657929, 53971858198, 53795439903, 53618401259, 53440740320, 53262454767, 53083542532, 52904001405, 52723828970,
  52543022977, 52361580835, 52179500177, 51996778211, 51813412287, 51629399602, 51444737244, 51259422227, 51073451438, 50886821634,
  50699529477, 50511571512, 50322944159, 50133643718, 49943666322, 49753008102, 49561664887, 49369632341, 49176905957, 48983481044,
  48789352713, 48594515869, 48398965191, 48202695122, 48005699845, 47807973333, 47609509172, 47410300621, 47210340583, 47009621569,
  46808135658, 46605874454, 46402829029, 46198989884, 45994346802, 45788888793, 45582603973, 45375479409, 45167500924, 44958652816,
  44748917501, 44538274984, 44326701201, 44114739617, 43902388492, 43689707665, 43476724381, 43263344220, 43049565379, 42835381769,
  42620795816, 42405805660, 42190409420, 41974605197, 41758386682, 41541756327, 41324712172, 41107252234, 40889374512, 40671072461,
  40452339450, 40233182523, 40013608806, 39793597687, 39573142308, 39352259217, 39130941521, 38909191760, 38687031624, 38464425337,
  38241365755, 38017855370, 37793901609, 37569492267, 37344624914, 37119297081, 36893506292, 36667250026, 36440530837, 36213346177,
  35985688292, 35757554526, 35528947467, 35299864426, 35070313324, 34840280778, 34609747802, 34378722334, 34147201491, 33915275965,
  33682771453, 33449768238, 33216263306, 32982253600, 32747736023, 32512707433, 32277164645, 32041104430, 31804517609, 31567406766,
  31329768530, 31091599481, 30852896147, 30613655005, 30373866290, 30133532570, 29892650160, 29651215331, 29409224271, 29166666653,
  28923545033, 28679855442, 28435593821, 28190756057, 27945337970, 27699335313, 27452743765, 27205552006, 26957762505, 26709370719,
  26460372025, 26210761717, 25960535008, 25709774799, 25458549463, 25206677655, 24954168983, 24701003161, 24447174683, 24192693330,
  23937538008, 23681702917, 23425277167, 23168159559, 22910343905, 22651823922, 22392593165, 22132645071, 21871972954, 21610587105,
  21348463352, 21085594566, 20821973422, 20557610466, 20292480009, 20026574251, 19759903890, 19492441979, 19224237701, 18955244185,
  18685433166, 18414795626, 18143322276, 17871003608, 17597850719, 17323832684, 17048939209, 16773159740, 16496483381, 16218921429,
  15940439854, 15661026784, 15380670014, 15099391268, 14817161377, 14533914940, 14249692485, 13964467518, 13678202904, 13390924479,
  13102572058, 12813181041, 12522677006, 12231081127, 11938364584, 11644506522, 11349491000, 11053293710, 10755889139, 10457258351,
  10157377671, 9856222556, 9553769236, 9249985350, 8944866809, 8638358225, 8330427708, 8021041634, 7710164197, 7397757125,
  7083780553, 6768190833, 6450942437, 6131985913, 5811279689, 5488751762, 5164340174, 4837977719, 4509590669, 4179098100,
  3846411309, 3511431411, 3174052454, 2834142867, 2491561087, 2146144244, 1797701730, 1446009591, 1090794019, 731719653,
  368358865, 0]

private def c170_out : List Nat :=
[0, 307669765, 614740095, 921210969, 1227082364, 1532354260, 1837026634, 2141099466, 2444572734, 2747446416,
  3049720492, 3351394940, 3652469740, 3952944870, 4252820309, 4552096036, 4850772030, 5148848271, 5446324737, 5743201408,
  6039478263, 6335155282, 6630232444, 6924709728, 7218587114, 7511864581, 7804542109, 8096619678, 8388097267, 8678974856,
  8969252425, 9258929953, 9548007421, 9836484808, 10124362095, 10411639261, 10698316287, 10984393152, 11269869837, 11554746322,
  11839022587, 12122698613, 12405774380, 12688249868, 12970125058, 13251399930, 13532074465, 13812148643, 14091622445, 14370495851,
  14648768843, 14926441401, 15203513506, 15479985138, 15755856279, 16031126909, 16305797010, 16579866562, 16853335547, 17126203946,
  17398471740, 17670138910, 17941205437, 18211671303, 18481536489, 18750800976, 19019464746, 19287527781, 19554990062, 19821851571,
  20088112289, 20353772198, 20618831280, 20883289517, 21147146890, 21410403382, 21673058974, 21935113649, 22196567388, 22457420174,
  22717671989, 22977322816, 23236372636, 23494821432, 23752669187, 24009915883, 24266561503, 24522606029, 24778049444, 25032891731,
  25287132872, 25540772851, 25793811650, 26046249253, 26298085643, 26549320802, 26799954715, 27049987364, 27299418733, 27548248805,
  27796477564, 28044104993, 28291131077, 28537555799, 28783379142, 29028601091, 29273221630, 29517240742, 29760658412, 30003474625,
  30245689364, 30487302614, 30728314359, 30968724584, 31208533274, 31447740413, 31686345987, 31924349980, 32161752377, 32398553163,
  32634752324, 32870349844, 33105345709, 33339739905, 33573532417, 33806723231, 34039312332, 34271299706, 34502685340, 34733469219,
  34963651329, 35193231656, 35422210187, 35650586908, 35878361806, 36105534867, 36332106078, 36558075426, 36783442897, 37008208478,
  37232372157, 37455933920, 37678893755, 37901251649, 38123007590, 38344161565, 38564713561, 38784663566, 39004011568, 39222757555,
  39440901515, 39658443436, 39875383306, 40091721113, 40307456845, 40522590491, 40737122039, 40951051478, 41164378797, 41377103984,
  41589227027, 41800747916, 42011666639, 42221983186, 42431697545, 42640809705, 42849319656, 43057227386, 43264532885, 43471236143,
  43677337148, 43882835890, 44087732358, 44292026542, 44495718431, 44698808014, 44901295282, 45103180223, 45304462827, 45505143084,
  45705220983, 45904696514, 46103569666, 46301840428, 46499508791, 46696574743, 46893038274, 47088899374, 47284158032, 47478814237,
  47672867979, 47866319247, 48059168031, 48251414320, 48443058104, 48634099371, 48824538111, 49014374314, 49203607969, 49392239065,
  49580267591, 49767693536, 49954516890, 50140737643, 50326355783, 50511371300, 50695784183, 50879594421, 51062802004, 51245406921,
  51427409161, 51608808714, 51789605569, 51969799715, 52149391142, 52328379840, 52506765798, 52684549005, 52861729451, 53038307126,
  53214282019, 53389654121, 53564423421, 53738589909, 53912153575, 54085114408, 54257472399, 54429227539, 54600379817, 54770929224,
  54940875750, 55110219386, 55278960123, 55447097951, 55614632861, 55781564844, 55947893891, 56113619994, 56278743143, 56443263330,
  56607180547, 56770494785, 56933206037, 57095314294, 57256819549, 57417721793, 57578021020, 57737717221, 57896810390, 58055300520,
  58213187603, 58370471633, 58527152603, 58683230507, 58838705339, 58993577093, 59147845763, 59301511343, 59454573828, 59607033212,
  59758889491, 59910142659, 60060792712, 60210839645, 60360283454, 60509124135, 60657361684, 60804996097, 60952027371, 61098455502,
  61244280488, 61389502325, 61534121011, 61678136544, 61821548921, 61964358140, 62106564199, 62248167097, 62389166832, 62529563403,
  62669356809, 62808547050, 62947134124, 63085118031, 63222498771, 63359276344, 63495450751, 63631021991, 63765990065, 63900354974,
  64034116718, 64167275299, 64299830718, 64431782976, 64563132075, 64693878017, 64824020803, 64953560436, 65082496917, 65210830249,
  65338560434, 65465687475, 65592211374, 65718132134, 65843449758, 65968164248, 66092275608, 66215783841, 66338688949, 66460990936,
  66582689805, 66703785559, 66824278202, 66944167736, 67063454165, 67182137491, 67300217718, 67417694849, 67534568887, 67650839835,
  67766507695, 67881572470, 67996034163, 68109892776, 68223148311, 68335800770, 68447850155, 68559296467, 68670139708, 68780379879,
  68890016980, 68999051012, 69107481975, 69215309869, 69322534693, 69429156445, 69535175124, 69640590728, 69745403254, 69849612699,
  69953219059, 70056222329, 70158622505, 70260419580, 70361613548, 70462204401, 70562192130, 70661576727, 70760358182, 70858536485,
  70956111625, 71053083591, 71149452371, 71245217953, 71340380325, 71434939474, 71528895387, 71622248052, 71714997455, 71807143582,
  71898686421, 71989625958, 72079962180, 72169695073, 72258824624, 72347350821, 72435273650, 72522593099, 72609309155, 72695421806,
  72780931040, 72865836846, 72950139212, 73033838127, 73116933581, 73199425565, 73281314068, 73362599081, 73443280596, 73523358605,
  73602833100, 73681704075, 73759971523, 73837635438, 73914695815, 73991152650, 74067005938, 74142255677, 74216901864, 74290944497,
  74364383575, 74437219097, 74509451064, 74581079476, 74652104336, 74722525646, 74792343409, 74861557629, 74930168311, 74998175460,
  75065579083, 75132379186, 75198575778, 75264168867, 75329158462, 75393544574, 75457327213, 75520506391, 75583082121, 75645054415,
  75706423288, 75767188754, 75827350829, 75886909529, 75945864871, 76004216872, 76061965551, 76119110927, 76175653020, 76231591850,
  76286927438, 76341659806, 76395788976, 76449314971, 76502237815, 76554557533, 76606274149, 76657387688, 76707898176, 76757805640,
  76807110108, 76855811607, 76903910165, 76951405810, 76998298572, 77044588480, 77090275565, 77135359856, 77179841384, 77223720181,
  77266996277, 77309669704, 77351740494, 77393208679, 77434074291, 77474337362, 77513997924, 77553056010, 77591511652, 77629364882,
  77666615732, 77703264235, 77739310423, 77774754327, 77809595979, 77843835411, 77877472653, 77910507736, 77942940690, 77974771545,
  78006000330, 78036627073, 78066651803, 78096074546, 78124895330, 78153114180, 78180731121, 78207746176, 78234159369, 78259970722,
  78285180255, 78309787988, 78333793940, 78357198127, 78380000565, 78402201269, 78423800251, 78444797522, 78465193091, 78484986965,
  78504179151, 78522769651, 78540758468, 78558145600, 78574931045, 78591114798, 78606696851, 78621677194, 78636055813, 78649832693,
  78663007815, 78675581158, 78687552696, 78698922401, 78709690241, 78719856181, 78729420182, 78738382201, 78746742190, 78754500098,
  78761655869, 78768209442, 78774160751, 78779509725, 78784256289, 78788400360, 78791941850, 78794880666, 78797216707, 78798949865,
  78800080025, 78800607064, 78800530851, 78799851246, 78798568100, 78796681272, 78794190630, 78791096054, 78787397436, 78783094675,
  78778187680, 78772676367, 78766560660, 78759840490, 78752515798, 78744586530, 78736052641, 78726914093, 78717170854, 78706822899,
  78695870211, 78684312778, 78672150596, 78659383665, 78646011993, 78632035594, 78617454486, 78602268694, 78586478248, 78570083184,
  78553083544, 78535479375, 78517270729, 78498457663, 78479040238, 78459018520, 78438392579, 78417162489, 78395328329, 78372890181,
  78349848131, 78326202269, 78301952688, 78277099485, 78251642761, 78225582618, 78198919163, 78171652506, 78143782759, 78115310037,
  78086234456, 78056556139, 78026275207, 77995391785, 77963905998, 77931817975, 77899127845, 77865835739, 77831941790, 77797446133,
  77762348902, 77726650234, 77690350265, 77653449134, 77615946980, 77577843942, 77539140159, 77499835772, 77459930920, 77419425743,
  77378320381, 77336614974, 77294309660, 77251404578, 77207899866, 77163795661, 77119092099, 77073789315, 77027887442, 76981386613,
  76934286959, 76886588608, 76838291688, 76789396324, 76739902639, 76689810757, 76639120805, 76587832907, 76535947184, 76483463754,
  76430382731, 76376704225, 76322428344, 76267555190, 76212084865, 76156017466, 76099353086, 76042091813, 75984233730, 75925778914,
  75866727438, 75807079369, 75746834770, 75685993696, 75624556197, 75562522317, 75499892095, 75436665561, 75372842741, 75308423652,
  75243408308, 75177796714, 75111588868, 75044784761, 74977384375, 74909387683, 74840794651, 74771605236, 74701819386, 74631437038,
  74560458122, 74488882557, 74416710252, 74343941106, 74270575006, 74196611831, 74122051448, 74046893711, 73971138462, 73894785532,
  73817834739, 73740285888, 73662138769, 73583393161, 73504048826, 73424105513, 73343562956, 73262420873, 73180678965, 73098336918,
  73015394399, 72931851059, 72847706529, 72762960423, 72677612333, 72591661832, 72505108473, 72417951787, 72330191281, 72241826439,
  72152856720, 72063281559, 71973100362, 71882312508, 71790917347, 71698914199, 71606302351, 71513081058, 71419249539, 71324806976,
  71229752512, 71134085247, 71037804238, 70940908494, 70843396975, 70745268587, 70646522176, 70547156527, 70447170354, 70346562297,
  70245330910, 70143474653, 70040991877, 69937880801, 69834142840, 69729779390, 69624792191, 69519183133, 69412953539, 69306104714,
  69198637920, 69090554425, 68981855480, 68872542315, 68762616144, 68652078136, 68540929467, 68429171296, 68316804761, 68203830984,
  68090251041, 67976065963, 67861276815, 67745884699, 67629890589, 67513295413, 67396100191, 67278305895, 67159913508, 67040924135,
  66921338663, 66801157931, 66680382790, 66559014127, 66437052755, 66314499465, 66191355031, 66067620207, 65943295727, 65818382338,
  65692880765, 65566791684, 65440115752, 65312853637, 65185005988, 65056573495, 64927556766, 64797956295, 64667772618, 64537006252,
  64405658244, 64273728610, 64141217837, 64008126393, 63874454724, 63740203256, 63605372393, 63469962519, 63333973996, 63197407130,
  63060262241, 62922539626, 62784239562, 62645362302, 62505908078, 62365877063, 62225269444, 62084085386, 61942325029, 61799988492,
  61657075831, 61513587117, 61369522398, 61224881697, 61079665014, 60933872323, 60787503573, 60640558689, 60493037530, 60344939969,
  60196265854, 60047015006, 59897187220, 59746782264, 59595800395, 59444242270, 59292107477, 59139395661, 58986106351, 58832239046,
  58677793306, 58522768568, 58367164240, 58210980257, 58054215959, 57896870653, 57738943614, 57580434082, 57421341265, 57261664334,
  57101402527, 56940554944, 56779120649, 56617098666, 56454488090, 56291287867, 56127496906, 55963114184, 55798138526, 55632569052,
  55466404614, 55299643902, 55132285562, 54964328192, 54795770344, 54626610643, 54456847540, 54286479435, 54115504675, 53943921553,
  53771728438, 53598923509, 53425504885, 53251470625, 53076818927, 52901547828, 52725654992, 52549138335, 52371995629, 52194224441,
  52015822505, 51836787213, 51657116182, 51476806604, 51295855812, 51114260987, 50932019202, 50749127454, 50565582614, 50381381423,
  50196520529, 50010996460, 49824805620, 49637944295, 49450408602, 49262194657, 49073298273, 48883715100, 48693440616, 48502470115,
  48310798693, 48118421241, 47925332423, 47731526666, 47536998140, 47341740804, 47145748230, 46949013662, 46751529989, 46553289708,
  46354284884, 46154507107, 45953947436, 45752596357, 45550443640, 45347478282, 45143688386, 44939061004, 44733581947, 44527235499,
  44320004063, 44111867631, 43902802126, 43693348820, 43483505973, 43273333424, 43062858419, 42851986537, 42640715975, 42429040644,
  42216962969, 42004481091, 41791593130, 41578297185, 41364586949, 41150464873, 40935928996, 40720977337, 40505607894, 40289814121,
  40073589389, 39856940740, 39639875301, 39422372461, 39204425361, 38986050548, 38767241131, 38547999649, 38328347791, 38108249782,
  37887698478, 37666696371, 37445250888, 37223349824, 37000990749, 36778171195, 36554888684, 36331140696, 36106929786, 35882253404,
  35657103797, 35431478309, 35205379528, 34978804766, 34751761942, 34524237675, 34296212977, 34067695788, 33838683223, 33609265976,
  33379269743, 33148774807, 32917778153, 32686276726, 32454267427, 32221747115, 31988712605, 31755160668, 31521082126, 31286479562,
  31051349605, 30815688834, 30579493779, 30342760916, 30105480480, 29867655039, 29629280908, 29390354358, 29150871576, 28910822237,
  28670208896, 28429027584, 28187274242, 27944944757, 27702034949, 27458540570, 27214457300, 26969773820, 26724492598, 26478609091,
  26232118675, 25985016645, 25737298214, 25489046283, 25240329225, 24990965696, 24740965302, 24490307758, 24238987559, 23987014485,
  23734367442, 23481040629, 23227123158, 22972513828, 22717206452, 22461194747, 22204472268, 21947032452, 21688868614, 21429991043,
  21170375569, 20910015062, 20648902197, 20387047519, 20124425340, 19861027860, 19596865778, 19331912146, 19066216146, 18799730909,
  18532428168, 18264298907, 17995333836, 17725523446, 17454878835, 17183369079, 16910983883, 16637712692, 16363544612, 16088490939,
  15812517643, 15535612852, 15257764360, 14978993892, 14699272280, 14418534121, 14136819945, 13854103257, 13570346921, 13285576774,
  12999732632, 12712849894, 12424854138, 12135766538, 11845558273, 11554208490, 11261701247, 10968012236, 10673115943, 10376993434,
  10079621033, 9780974197, 9481029155, 9179753548, 8877143285, 8573142980, 8267720742, 7960842947, 7652473789, 7342574996,
  7031106703, 6718025262, 6403285144, 6086836899, 5768638954, 5448619305, 5126715996, 4802861819, 4476983048, 4148998757,
  3818820245, 3486348626, 3151477948, 2814076639, 2474003138, 2131094574, 1785160338, 1435976478, 1083269184, 726703096,
  365850586, 0]

private def c171_out : List Nat :=
[0, 306353933, 612111086, 917271439, 1221834972, 1525801666, 1829171501, 2131944457, 2434120514, 2735699653,
  3036681855, 3337067100, 3636855368, 3936046641, 4234640898, 4532638121, 4830038291, 5126841388, 5423047393, 5718656287,
  6013668051, 6308082666, 6601900113, 6895120373, 7187743428, 7479769258, 7771197845, 8062029170, 8352263214, 8641899959,
  8930939386, 9219381476, 9507226211, 9794473573, 10081123543, 10367176102, 10652631233, 10937488916, 11221749134, 11505411869,
  11788477102, 12070944815, 12352814990, 12634087609, 12914762654, 13194840107, 13474319949, 13753202163, 14031486731, 14309173636,
  14586262859, 14862754383, 15138648190, 15413944262, 15688642582, 15962743132, 16236245894, 16509150851, 16781457986, 17053167281,
  17324278719, 17594792282, 17864707953, 18134025715, 18402745550, 18670867442, 18938391373, 19205317326, 19471645284, 19737375230,
  20002507147, 20267041019, 20530976828, 20794314558, 21057054192, 21319195713, 21580739104, 21841684349, 22102031431, 22361780334,
  22620931041, 22879483536, 23137437803, 23394793825, 23651551586, 23907711070, 24163272261, 24418235143, 24672599699, 24926365914,
  25179533772, 25432103257, 25684074353, 25935447044, 26186221315, 26436397150, 26685974534, 26934953451, 27183333886, 27431115824,
  27678299249, 27924884146, 28170870500, 28416258296, 28661047519, 28905238154, 29148830186, 29391823600, 29634218382, 29876014517,
  30117211991, 30357810789, 30597810896, 30837212299, 31076014983, 31314218934, 31551824137, 31788830579, 32025238246, 32261047124,
  32496257199, 32730868458, 32964880887, 33198294472, 33431109200, 33663325058, 33894942032, 34125960110, 34356379278, 34586199523,
  34815420832, 35044043192, 35272066590, 35499491014, 35726316451, 35952542889, 36178170315, 36403198717, 36627628082, 36851458398,
  37074689654, 37297321837, 37519354935, 37740788936, 37961623828, 38181859600, 38401496240, 38620533737, 38838972079, 39056811254,
  39274051251, 39490692059, 39706733667, 39922176064, 40137019238, 40351263178, 40564907874, 40777953315, 40990399489, 41202246386,
  41413493996, 41624142307, 41834191309, 42043640992, 42252491344, 42460742356, 42668394017, 42875446316, 43081899243, 43287752788,
  43493006940, 43697661689, 43901717025, 44105172938, 44308029417, 44510286451, 44711944031, 44913002146, 45113460786, 45313319940,
  45512579598, 45711239750, 45909300385, 46106761493, 46303623063, 46499885085, 46695547548, 46890610442, 47085073756, 47278937480,
  47472201603, 47664866114, 47856931003, 48048396259, 48239261871, 48429527829, 48619194121, 48808260737, 48996727667, 49184594899,
  49371862423, 49558530227, 49744598301, 49930066635, 50114935217, 50299204036, 50482873082, 50665942343, 50848411809, 51030281469,
  51211551313, 51392221329, 51572291507, 51751761836, 51930632305, 52108902904, 52286573622, 52463644448, 52640115372, 52815986383,
  52991257471, 53165928625, 53339999835, 53513471091, 53686342382, 53858613699, 54030285031, 54201356368, 54371827700, 54541699018,
  54710970312, 54879641572, 55047712788, 55215183951, 55382055052, 55548326082, 55713997031, 55879067891, 56043538652, 56207409306,
  56370679844, 56533350257, 56695420538, 56856890678, 57017760668, 57178030501, 57337700170, 57496769666, 57655238982, 57813108111,
  57970377045, 58127045777, 58283114301, 58438582610, 58593450697, 58747718556, 58901386181, 59054453566, 59206920705, 59358787592,
  59510054222, 59660720589, 59810786689, 59960252516, 60109118066, 60257383335, 60405048318, 60552113010, 60698577408, 60844441508,
  60989705307, 61134368801, 61278431987, 61421894861, 61564757421, 61707019665, 61848681590, 61989743194, 62130204474, 62270065429,
  62409326057, 62547986356, 62686046326, 62823505964, 62960365270, 63096624244, 63232282884, 63367341190, 63501799161, 63635656798,
  63768914100, 63901571067, 64033627700, 64165083999, 64295939964, 64426195596, 64555850896, 64684905865, 64813360503, 64941214812,
  65068468792, 65195122445, 65321175772, 65446628774, 65571481453, 65695733810, 65819385846, 65942437563, 66064888962, 66186740045,
  66307990813, 66428641268, 66548691411, 66668141243, 66786990766, 66905239981, 67022888888, 67139937489, 67256385784, 67372233775,
  67487481461, 67602128843, 67716175921, 67829622695, 67942469165, 68054715330, 68166361189, 68277406741, 68387851985, 68497696918,
  68606941538, 68715585843, 68823629829, 68931073493, 69037916831, 69144159838, 69249802509, 69354844838, 69459286818, 69563128442,
  69666369703, 69769010592, 69871051099, 69972491214, 70073330926, 70173570223, 70273209093, 70372247524, 70470685502, 70568523013,
  70665760044, 70762396580, 70858432606, 70953868108, 71048703070, 71142937478, 71236571316, 71329604568, 71422037219, 71513869254,
  71605100657, 71695731413, 71785761506, 71875190922, 71964019646, 72052247663, 72139874959, 72226901519, 72313327330, 72399152378,
  72484376650, 72569000133, 72653022814, 72736444682, 72819265726, 72901485934, 72983105296, 73064123802, 73144541442, 73224358207,
  73303574090, 73382189082, 73460203176, 73537616366, 73614428646, 73690640010, 73766250454, 73841259974, 73915668567, 73989476231,
  74062682963, 74135288763, 74207293629, 74278697563, 74349500565, 74419702637, 74489303782, 74558304003, 74626703303, 74694501688,
  74761699163, 74828295734, 74894291409, 74959686195, 75024480100, 75088673134, 75152265306, 75215256627, 75277647109, 75339436764,
  75400625604, 75461213643, 75521200896, 75580587377, 75639373101, 75697558086, 75755142347, 75812125903, 75868508772, 75924290972,
  75979472523, 76034053445, 76088033759, 76141413485, 76194192646, 76246371264, 76297949361, 76348926961, 76399304088, 76449080767,
  76498257022, 76546832878, 76594808362, 76642183499, 76688958316, 76735132839, 76780707096, 76825681114, 76870054920, 76913828542,
  76957002009, 76999575348, 77041548588, 77082921757, 77123694883, 77163867995, 77203441121, 77242414289, 77280787527, 77318560864,
  77355734327, 77392307943, 77428281740, 77463655745, 77498429984, 77532604483, 77566179268, 77599154364, 77631529796, 77663305587,
  77694481761, 77725058340, 77755035346, 77784412800, 77813190722, 77841369130, 77868948043, 77895927477, 77922307448, 77948087970,
  77973269057, 77997850720, 78021832969, 78045215813, 78067999260, 78090183314, 78111767979, 78132753257, 78153139148, 78172925650,
  78192112758, 78210700466, 78228688764, 78246077642, 78262867085, 78279057077, 78294647599, 78309638628, 78324030139, 78337822104,
  78351014491, 78363607266, 78375600389, 78386993818, 78397787507, 78407981405, 78417575458, 78426569607, 78434963788, 78442757933,
  78449951968, 78456545814, 78462539387, 78467932596, 78472725345, 78476917531, 78480509044, 78483499767, 78485889575, 78487678335,
  78488865906, 78489452136, 78489436883, 78488820014, 78487601405, 78485780942, 78483358523, 78480334054, 78476707449, 78472478631,
  78467647529, 78462214080, 78456178229, 78449539928, 78442299137, 78434455821, 78426009953, 78416961513, 78407310486, 78397056866,
  78386200650, 78374741843, 78362680456, 78350016505, 78336750012, 78322881004, 78308409514, 78293335579, 78277659244, 78261380559,
  78244499576, 78227016354, 78208930956, 78190243449, 78170953904, 78151062397, 78130569007, 78109473817, 78087776914, 78065478388,
  78042578333, 78019076846, 77994974027, 77970269979, 77944964809, 77919058626, 77892551542, 77865443672, 77837735131, 77809426041,
  77780516524, 77751006702, 77720896700, 77690186646, 77658876667, 77626966894, 77594457458, 77561348492, 77527640130, 77493332506,
  77458425756, 77422920016, 77386815423, 77350112115, 77312810229, 77274909903, 77236411275, 77197314483, 77157619665, 77117326957,
  77076436497, 77034948421, 76992862864, 76950179960, 76906899844, 76863022647, 76818548501, 76773477536, 76727809879, 76681545657,
  76634684995, 76587228015, 76539174837, 76490525583, 76441280377, 76391439340, 76341002590, 76289970242, 76238342407, 76186119193,
  76133300704, 76079887039, 76025878298, 75971274575, 75916075959, 75860282536, 75803894386, 75746911583, 75689334197, 75631162293,
  75572395929, 75513035159, 75453080030, 75392530584, 75331386856, 75269648874, 75207316661, 75144390232, 75080869597, 75016754760,
  74952045716, 74886742453, 74820844951, 74754353181, 74687267106, 74619586682, 74551311853, 74482442556, 74412978718, 74342920255,
  74272267076, 74201019077, 74129176144, 74056738154, 73983704972, 73910076451, 73835852433, 73761032747, 73685617209, 73609605623,
  73532997779, 73455793454, 73377992411, 73299594397, 73220599146, 73141006375, 73060815786, 72980027064, 72898639878, 72816653878,
  72734068696, 72650883945, 72567099220, 72482714094, 72397728122, 72312140835, 72225951742, 72139160330, 72051766060, 71963768367,
  71875166662, 71785960326, 71696148713, 71605731145, 71514706914, 71423075278, 71330835461, 71237986650, 71144527992, 71050458593,
  70955777516, 70860483778, 70764576344, 70668054128, 70570915985, 70473160708, 70374787022, 70275793575, 70176178934, 70075941570,
  69975079848, 69873592001, 69771479434, 69668743532, 69565385662, 69461407533, 69356811004, 69251597370, 69145767908, 69039323853,
  68932266446, 68824596910, 68716316450, 68607426253, 68497927462, 68387821227, 68277108681, 68165790938, 68053869094, 67941344201,
  67828217264, 67714489326, 67600161463, 67485234626, 67369709720, 67253587741, 67136869639, 67019556374, 66901649026, 66783148460,
  66664055495, 66544370958, 66424095717, 66303230561, 66181776262, 66059733572, 65937103225, 65813885935, 65690082428, 65565693409,
  65440719535, 65315161444, 65189019784, 65062295185, 64934988318, 64807099773, 64678630025, 64549579592, 64419948974, 64289739197,
  64158950262, 64027582639, 63895636779, 63763113111, 63630012044, 63496333967, 63362079246, 63227248228, 63091841204, 62955858478,
  62819300332, 62682167027, 62544458802, 62406175874, 62267318401, 62127886557, 61987880491, 61847300332, 61706146183, 61564418088,
  61422116105, 61279240269, 61135790591, 60991767057, 60847169629, 60701998244, 60556252816, 60409933191, 60263039232, 60115570775,
  59967527631, 59818909584, 59669716391, 59519948295, 59369605939, 59218688900, 59067196815, 58915129203, 58762485555, 58609265422,
  58455468234, 58301093390, 58146140813, 57990609837, 57834499762, 57677809855, 57520539351, 57362687450, 57204253318, 57045236186,
  56885635148, 56725449262, 56564677548, 56403319094, 56241372843, 56078837698, 55915712632, 55751996466, 55587688315, 55422787026,
  55257291286, 55091199739, 54924510981, 54757223561, 54589336101, 54420847051, 54251754810, 54082057724, 53911754085, 53740842261,
  53569320431, 53397186715, 53224439172, 53051076001, 52877095239, 52702494553, 52527271861, 52351424938, 52174951354, 51997848845,
  51820114809, 51641746865, 51462742211, 51283098185, 51102811973, 50921880655, 50740301235, 50558070592, 50375185474, 50191642537,
  50007438319, 49822569235, 49637031580, 49450821484, 49263935074, 49076368175, 48888116452, 48699175398, 48509540323, 48319206340,
  48128168357, 47936421058, 47743958892, 47550776049, 47356866512, 47162223878, 46966841418, 46770712050, 46573828302, 46376182272,
  46177765587, 45978569344, 45778584071, 45577799584, 45376204930, 45173788267, 44970536709, 44766436134, 44561470902, 44355623504,
  44148874032, 43941198533, 43733136964, 43524687594, 43315848683, 43106680070, 42897209001, 42687341055, 42477074429, 42266403034,
  42055329295, 41843851353, 41631967328, 41419675319, 41206969019, 40993850879, 40780318938, 40566371215, 40352005708, 40137215871,
  39921995075, 39706350362, 39490288859, 39273789955, 39056846791, 38839475914, 38621670433, 38403432887, 38184784965, 37965690892,
  37746143524, 37526145353, 37305703806, 37084806678, 36863451539, 36641635921, 36419357346, 36196613294, 35973406320, 35749733874,
  35525588203, 35300966651, 35075871806, 34850300980, 34624262092, 34397741761, 34170720999, 33943207746, 33715199117, 33486785806,
  33257793509, 33028302509, 32798309791, 32567812300, 32336806937, 32105290561, 31873259987, 31640711986, 31407637379, 31174038751,
  30939912730, 30705255895, 30470064776, 30234335849, 29998059348, 29761237843, 29523867648, 29285945034, 29047466188, 28808420785,
  28568811380, 28328634004, 28087884597, 27846559047, 27604653175, 27362162732, 27119083398, 26875403854, 26631126568, 26386246997,
  26140760517, 25894662423, 25647947928, 25400699933, 25152986811, 24904627218, 24655630760, 24405977152, 24155660888, 23904691750,
  23653048642, 23400725765, 23147812229, 22894206835, 22639903395, 22384895626, 22129177083, 21872741203, 21615581301, 21357707666,
  21099096128, 20839739556, 20579630626, 20318779884, 20057161641, 19794768097, 19531609951, 19267660255, 19002968191, 18737486890,
  18471188085, 18204062759, 17936101624, 17667295170, 17397654495, 17127148675, 16855767415, 16583500160, 16310336016, 16036286279,
  15761316919, 15485416064, 15208571508, 14930804976, 14652087299, 14372353076, 14091642835, 13809930083, 13527177683, 13243411472,
  12958571266, 12672692464, 12385700644, 12097616980, 11808412651, 11518066804, 11226563496, 10933878420, 10639986063, 10344867489,
  10048499023, 9750856123, 9451915017, 9151643345, 8850037018, 8547040649, 8242622347, 7936748488, 7629383266, 7320488409,
  7010024051, 6697946545, 6384210363, 6068766054, 5751572045, 5432556332, 5111656959, 4788806718, 4463931883, 4136951528,
  3807776952, 3476309268, 3142442526, 2806045153, 2466975587, 2125070959, 1780140659, 1431960735, 1080257377, 724695225,
  364846651, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 1021 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 891 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 119085189 120008330 1000000 tailC_130_1024 891 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 847698595388 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    847698595388 * 923141 ^ 300 ≤ 33 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 33 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 1021, (runPrimalTours 1021 130 1024 300 (gsInitList180 1021)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 1021) (b := 130) (epsP := 1024) (s_sub_b := 891) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 119085189) (bp := 120008330) (p := 923141) (q := 1000000)
    (D := 1000000000) (A := 847698595388) (B := 33) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 1021 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 852) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 1021 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 851) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 1021 170 44000 7 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 851) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 1021 170 44000 21 c169_out = c170_out := by
  have ha0 : runPrimalTours 1021 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 1021 170 44000 21 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 1021 170 44000 t c169_out) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 1021 170 44000 14 7 c169_out).trans
        ((congrArg (runPrimalTours 1021 170 44000 7) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 1021 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 850) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 1021 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 1021 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 304528372 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 1021 W14_D_FIN W14_EPS_172 (runCone 1021 w14OuterCone c171_out) = 304528372 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 304528372 D24 (87398886 * 87398886) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 1021 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 1021 1021 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 1021 1021 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 1021, (gsSchedUQ24_180 1021 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 1021 w14OuterStages = (runPrimalTours 1021 171 W14_EPS_172 3 (runPrimalTours 1021 170 W14_EPS_172 21 (runPrimalTours 1021 169 W14_EPS_172 3 (runPrimalTours 1021 130 W14_EPS_PRE 300 (gsInitList180 1021))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 1021 w14OuterStages = (runPrimalTours 1021 171 44000 3 (runPrimalTours 1021 170 44000 21 (runPrimalTours 1021 169 44000 3 (runPrimalTours 1021 130 1024 300 (gsInitList180 1021))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 1021, (runPrimalTours 1021 169 44000 3 (runPrimalTours 1021 130 1024 300 (gsInitList180 1021))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 1021, (runPrimalTours 1021 170 44000 21 (runPrimalTours 1021 169 44000 3 (runPrimalTours 1021 130 1024 300 (gsInitList180 1021)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 1021 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 1021) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 1021) (le_refl 1021)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 1021) (le_refl 1021)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 304528372 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 1021 W14_D_FIN W14_EPS_172
            (runCone 1021 w14OuterCone (gsSchedUQ24_180 1021 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 1021 W14_D_FIN W14_EPS_172 (runCone 1021 w14OuterCone c171_out) := hmono_n
      _ = 304528372 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((304528372 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((87398886 * 87398886 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
