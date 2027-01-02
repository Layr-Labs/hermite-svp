import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 983` Hermite Multiplier (`gamma = 61702035 / 10000 = 6170.203500`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x15 -> 171x8` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `292845864` (`gamma_exact = 6170.201959 <= 6170.203500`).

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
def W14_GAMMA_NUM : Nat := 61702035
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 15 W14_EPS_172
  , .primal 171 8 W14_EPS_172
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
[0, 2480422016, 4955792256, 7426110720, 9891377408, 12351592320, 14806755456, 17256866816, 19701926400, 22141934208,
  24576890240, 27006794496, 29431646976, 31851447680, 34266196608, 36675893760, 39080539136, 41480132736, 43874674560, 46264164608,
  48648602880, 51027989376, 53402324096, 55771607040, 58135838208, 60495017600, 62849145216, 65198221056, 67542245120, 69881217408,
  72215137920, 74544006656, 76867823616, 79186588800, 81500302208, 83808963840, 86112573696, 88411131776, 90704638080, 92993092608,
  95276495360, 97554846336, 99828145536, 102096392960, 104359588608, 106617732480, 108870824576, 111118864896, 113361853440, 115599790208,
  117832675200, 120060508416, 122283289856, 124501019520, 126713697408, 128921323520, 131123897856, 133321420416, 135513891200, 137701310208,
  139883677440, 142060992896, 144233256576, 146400468480, 148562628608, 150719736960, 152871793536, 155018798336, 157160751360, 159297652608,
  161429502080, 163556299776, 165678045696, 167794739840, 169906382208, 172012972800, 174114511616, 176210998656, 178302433920, 180388817408,
  182470149120, 184546429056, 186617657216, 188683833600, 190744958208, 192801031040, 194852052096, 196898021376, 198938938880, 200974804608,
  203005618560, 205031380736, 207052091136, 209067749760, 211078356608, 213083911680, 215084414976, 217079866496, 219070266240, 221055614208,
  223035910400, 225011154816, 226981347456, 228946488320, 230906577408, 232861614720, 234811600256, 236756534016, 238696416000, 240631246208,
  242561024640, 244485751296, 246405426176, 248320049280, 250229620608, 252134140160, 254033607936, 255928023936, 257817388160, 259701700608,
  261580961280, 263455170176, 265324327296, 267188432640, 269047486208, 270901488000, 272750438016, 274594336256, 276433182720, 278266977408,
  280095720320, 281919411456, 283738050816, 285551638400, 287360174208, 289163658240, 290962090496, 292755470976, 294543799680, 296327076608,
  298105301760, 299878475136, 301646596736, 303409666560, 305167684608, 306920650880, 308668565376, 310411428096, 312149239040, 313881998208,
  315609705600, 317332361216, 319049965056, 320762517120, 322470017408, 324172465920, 325869862656, 327562207616, 329249500800, 330931742208,
  332608931840, 334281069696, 335948155776, 337610190080, 339267172608, 340919103360, 342565982336, 344207809536, 345844584960, 347476308608,
  349102980480, 350724600576, 352341168896, 353952685440, 355559150208, 357160563200, 358756924416, 360348233856, 361934491520, 363515697408,
  365091851520, 366662953856, 368229004416, 369790003200, 371345950208, 372896845440, 374442688896, 375983480576, 377519220480, 379049908608,
  380575544960, 382096129536, 383611662336, 385122143360, 386627572608, 388127950080, 389623275776, 391113549696, 392598771840, 394078942208,
  395554060800, 397024127616, 398489142656, 399949105920, 401404017408, 402853877120, 404298685056, 405738441216, 407173145600, 408602798208,
  410027399040, 411446948096, 412861445376, 414270890880, 415675284608, 417074626560, 418468916736, 419858155136, 421242341760, 422621476608,
  423995559680, 425364590976, 426728570496, 428087498240, 429441374208, 430790198400, 432133970816, 433472691456, 434806360320, 436134977408,
  437458542720, 438777056256, 440090518016, 441398928000, 442702286208, 444000592640, 445293847296, 446582050176, 447865201280, 449143300608,
  450416348160, 451684343936, 452947287936, 454205180160, 455458020608, 456705809280, 457948546176, 459186231296, 460418864640, 461646446208,
  462868976000, 464086454016, 465298880256, 466506254720, 467708577408, 468905848320, 470098067456, 471285234816, 472467350400, 473644414208,
  474816426240, 475983386496, 477145294976, 478302151680, 479453956608, 480600709760, 481742411136, 482879060736, 484010658560, 485137204608,
  486258698880, 487375141376, 488486532096, 489592871040, 490694158208, 491790393600, 492881577216, 493967709056, 495048789120, 496124817408,
  497195793920, 498261718656, 499322591616, 500378412800, 501429182208, 502474899840, 503515565696, 504551179776, 505581742080, 506607252608,
  507627711360, 508643118336, 509653473536, 510658776960, 511659028608, 512654228480, 513644376576, 514629472896, 515609517440, 516584510208,
  517554451200, 518519340416, 519479177856, 520433963520, 521383697408, 522328379520, 523268009856, 524202588416, 525132115200, 526056590208,
  526976013440, 527890384896, 528799704576, 529703972480, 530603188608, 531497352960, 532386465536, 533270526336, 534149535360, 535023492608,
  535892398080, 536756251776, 537615053696, 538468803840, 539317502208, 540161148800, 540999743616, 541833286656, 542661777920, 543485217408,
  544303605120, 545116941056, 545925225216, 546728457600, 547526638208, 548319767040, 549107844096, 549890869376, 550668842880, 551441764608,
  552209634560, 552972452736, 553730219136, 554482933760, 555230596608, 555973207680, 556710766976, 557443274496, 558170730240, 558893134208,
  559610486400, 560322786816, 561030035456, 561732232320, 562429377408, 563121470720, 563808512256, 564490502016, 565167440000, 565839326208,
  566506160640, 567167943296, 567824674176, 568476353280, 569122980608, 569764556160, 570401079936, 571032551936, 571658972160, 572280340608,
  572896657280, 573507922176, 574114135296, 574715296640, 575311406208, 575902464000, 576488470016, 577069424256, 577645326720, 578216177408,
  578781976320, 579342723456, 579898418816, 580449062400, 580994654208, 581535194240, 582070682496, 582601118976, 583126503680, 583646836608,
  584162117760, 584672347136, 585177524736, 585677650560, 586172724608, 586662746880, 587147717376, 587627636096, 588102503040, 588572318208,
  589037081600, 589496793216, 589951453056, 590401061120, 590845617408, 591285121920, 591719574656, 592148975616, 592573324800, 592992622208,
  593406867840, 593816061696, 594220203776, 594619294080, 595013332608, 595402319360, 595786254336, 596165137536, 596538968960, 596907748608,
  597271476480, 597630152576, 597983776896, 598332349440, 598675870208, 599014339200, 599347756416, 599676121856, 599999435520, 600317697408,
  600630907520, 600939065856, 601242172416, 601540227200, 601833230208, 602121181440, 602404080896, 602681928576, 602954724480, 603222468608,
  603485160960, 603742801536, 603995390336, 604242927360, 604485412608, 604722846080, 604955227776, 605182557696, 605404835840, 605622062208,
  605834236800, 606041359616, 606243430656, 606440449920, 606632417408, 606819333120, 607001197056, 607178009216, 607349769600, 607516478208,
  607678135040, 607834740096, 607986293376, 608132794880, 608274244608, 608410642560, 608541988736, 608668283136, 608789525760, 608905716608,
  609016855680, 609122942976, 609223978496, 609319962240, 609410894208, 609496774400, 609577602816, 609653379456, 609724104320, 609789777408,
  609850398720, 609905968256, 609956486016, 610001952000, 610042366208, 610077728640, 610108039296, 610133298176, 610153505280, 610168660608,
  610178764160, 610183815936, 610183815936, 610178764160, 610168660608, 610153505280, 610133298176, 610108039296, 610077728640, 610042366208,
  610001952000, 609956486016, 609905968256, 609850398720, 609789777408, 609724104320, 609653379456, 609577602816, 609496774400, 609410894208,
  609319962240, 609223978496, 609122942976, 609016855680, 608905716608, 608789525760, 608668283136, 608541988736, 608410642560, 608274244608,
  608132794880, 607986293376, 607834740096, 607678135040, 607516478208, 607349769600, 607178009216, 607001197056, 606819333120, 606632417408,
  606440449920, 606243430656, 606041359616, 605834236800, 605622062208, 605404835840, 605182557696, 604955227776, 604722846080, 604485412608,
  604242927360, 603995390336, 603742801536, 603485160960, 603222468608, 602954724480, 602681928576, 602404080896, 602121181440, 601833230208,
  601540227200, 601242172416, 600939065856, 600630907520, 600317697408, 599999435520, 599676121856, 599347756416, 599014339200, 598675870208,
  598332349440, 597983776896, 597630152576, 597271476480, 596907748608, 596538968960, 596165137536, 595786254336, 595402319360, 595013332608,
  594619294080, 594220203776, 593816061696, 593406867840, 592992622208, 592573324800, 592148975616, 591719574656, 591285121920, 590845617408,
  590401061120, 589951453056, 589496793216, 589037081600, 588572318208, 588102503040, 587627636096, 587147717376, 586662746880, 586172724608,
  585677650560, 585177524736, 584672347136, 584162117760, 583646836608, 583126503680, 582601118976, 582070682496, 581535194240, 580994654208,
  580449062400, 579898418816, 579342723456, 578781976320, 578216177408, 577645326720, 577069424256, 576488470016, 575902464000, 575311406208,
  574715296640, 574114135296, 573507922176, 572896657280, 572280340608, 571658972160, 571032551936, 570401079936, 569764556160, 569122980608,
  568476353280, 567824674176, 567167943296, 566506160640, 565839326208, 565167440000, 564490502016, 563808512256, 563121470720, 562429377408,
  561732232320, 561030035456, 560322786816, 559610486400, 558893134208, 558170730240, 557443274496, 556710766976, 555973207680, 555230596608,
  554482933760, 553730219136, 552972452736, 552209634560, 551441764608, 550668842880, 549890869376, 549107844096, 548319767040, 547526638208,
  546728457600, 545925225216, 545116941056, 544303605120, 543485217408, 542661777920, 541833286656, 540999743616, 540161148800, 539317502208,
  538468803840, 537615053696, 536756251776, 535892398080, 535023492608, 534149535360, 533270526336, 532386465536, 531497352960, 530603188608,
  529703972480, 528799704576, 527890384896, 526976013440, 526056590208, 525132115200, 524202588416, 523268009856, 522328379520, 521383697408,
  520433963520, 519479177856, 518519340416, 517554451200, 516584510208, 515609517440, 514629472896, 513644376576, 512654228480, 511659028608,
  510658776960, 509653473536, 508643118336, 507627711360, 506607252608, 505581742080, 504551179776, 503515565696, 502474899840, 501429182208,
  500378412800, 499322591616, 498261718656, 497195793920, 496124817408, 495048789120, 493967709056, 492881577216, 491790393600, 490694158208,
  489592871040, 488486532096, 487375141376, 486258698880, 485137204608, 484010658560, 482879060736, 481742411136, 480600709760, 479453956608,
  478302151680, 477145294976, 475983386496, 474816426240, 473644414208, 472467350400, 471285234816, 470098067456, 468905848320, 467708577408,
  466506254720, 465298880256, 464086454016, 462868976000, 461646446208, 460418864640, 459186231296, 457948546176, 456705809280, 455458020608,
  454205180160, 452947287936, 451684343936, 450416348160, 449143300608, 447865201280, 446582050176, 445293847296, 444000592640, 442702286208,
  441398928000, 440090518016, 438777056256, 437458542720, 436134977408, 434806360320, 433472691456, 432133970816, 430790198400, 429441374208,
  428087498240, 426728570496, 425364590976, 423995559680, 422621476608, 421242341760, 419858155136, 418468916736, 417074626560, 415675284608,
  414270890880, 412861445376, 411446948096, 410027399040, 408602798208, 407173145600, 405738441216, 404298685056, 402853877120, 401404017408,
  399949105920, 398489142656, 397024127616, 395554060800, 394078942208, 392598771840, 391113549696, 389623275776, 388127950080, 386627572608,
  385122143360, 383611662336, 382096129536, 380575544960, 379049908608, 377519220480, 375983480576, 374442688896, 372896845440, 371345950208,
  369790003200, 368229004416, 366662953856, 365091851520, 363515697408, 361934491520, 360348233856, 358756924416, 357160563200, 355559150208,
  353952685440, 352341168896, 350724600576, 349102980480, 347476308608, 345844584960, 344207809536, 342565982336, 340919103360, 339267172608,
  337610190080, 335948155776, 334281069696, 332608931840, 330931742208, 329249500800, 327562207616, 325869862656, 324172465920, 322470017408,
  320762517120, 319049965056, 317332361216, 315609705600, 313881998208, 312149239040, 310411428096, 308668565376, 306920650880, 305167684608,
  303409666560, 301646596736, 299878475136, 298105301760, 296327076608, 294543799680, 292755470976, 290962090496, 289163658240, 287360174208,
  285551638400, 283738050816, 281919411456, 280095720320, 278266977408, 276433182720, 274594336256, 272750438016, 270901488000, 269047486208,
  267188432640, 265324327296, 263455170176, 261580961280, 259701700608, 257817388160, 255928023936, 254033607936, 252134140160, 250229620608,
  248320049280, 246405426176, 244485751296, 242561024640, 240631246208, 238696416000, 236756534016, 234811600256, 232861614720, 230906577408,
  228946488320, 226981347456, 225011154816, 223035910400, 221055614208, 219070266240, 217079866496, 215084414976, 213083911680, 211078356608,
  209067749760, 207052091136, 205031380736, 203005618560, 200974804608, 198938938880, 196898021376, 194852052096, 192801031040, 190744958208,
  188683833600, 186617657216, 184546429056, 182470149120, 180388817408, 178302433920, 176210998656, 174114511616, 172012972800, 169906382208,
  167794739840, 165678045696, 163556299776, 161429502080, 159297652608, 157160751360, 155018798336, 152871793536, 150719736960, 148562628608,
  146400468480, 144233256576, 142060992896, 139883677440, 137701310208, 135513891200, 133321420416, 131123897856, 128921323520, 126713697408,
  124501019520, 122283289856, 120060508416, 117832675200, 115599790208, 113361853440, 111118864896, 108870824576, 106617732480, 104359588608,
  102096392960, 99828145536, 97554846336, 95276495360, 92993092608, 90704638080, 88411131776, 86112573696, 83808963840, 81500302208,
  79186588800, 76867823616, 74544006656, 72215137920, 69881217408, 67542245120, 65198221056, 62849145216, 60495017600, 58135838208,
  55771607040, 53402324096, 51027989376, 48648602880, 46264164608, 43874674560, 41480132736, 39080539136, 36675893760, 34266196608,
  31851447680, 29431646976, 27006794496, 24576890240, 22141934208, 19701926400, 17256866816, 14806755456, 12351592320, 9891377408,
  7426110720, 4955792256, 2480422016, 0]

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
[0, 353857420, 706995335, 1059413745, 1411112650, 1762092050, 2112351945, 2461892335, 2810713220, 3158814600,
  3506196475, 3852858845, 4198801710, 4544025070, 4888528926, 5232313277, 5575378123, 5917723464, 6259349300, 6600255631,
  6940442457, 7279909778, 7618657594, 7956685905, 8293994711, 8630584013, 8966453810, 9301604102, 9636034889, 9969746171,
  10302737948, 10635010220, 10966562987, 11297396249, 11627510006, 11956904258, 12285579005, 12613534247, 12940769984, 13267286216,
  13593082943, 13918160165, 14242517882, 14566156093, 14889074799, 15211274000, 15532753696, 15853513887, 16173554573, 16492875753,
  16811477428, 17129359598, 17446522263, 17762965422, 18078689076, 18393693225, 18707977869, 19021543007, 19334388640, 19646514767,
  19957921389, 20268608506, 20578576117, 20887824223, 21196352823, 21504161918, 21811251507, 22117621591, 22423272169, 22728203242,
  23032414809, 23335906871, 23638679427, 23940732478, 24242066023, 24542680063, 24842574597, 25141749626, 25440205149, 25737941167,
  26034957679, 26331254686, 26626832188, 26921690184, 27215828675, 27509247660, 27801947140, 28093927115, 28385187584, 28675728548,
  28965550007, 29254651961, 29543034409, 29830697352, 30117640790, 30403864723, 30689369151, 30974154074, 31258219492, 31541565405,
  31824191813, 32106098716, 32387286115, 32667754009, 32947502398, 33226531283, 33504840663, 33782430538, 34059300909, 34335451775,
  34610883137, 34885594994, 35159587347, 35432860196, 35705413540, 35977247380, 36248361716, 36518756548, 36788431876, 37057387699,
  37325624018, 37593140833, 37859938144, 38126015951, 38391374254, 38656013053, 38919932348, 39183132139, 39445612426, 39707373209,
  39968414487, 40228736261, 40488338531, 40747221297, 41005384559, 41262828317, 41519552570, 41775557319, 42030842564, 42285408304,
  42539254540, 42792381272, 43044788499, 43296476221, 43547444439, 43797693152, 44047222360, 44296032063, 44544122261, 44791492954,
  45038144142, 45284075825, 45529288003, 45773780675, 46017553842, 46260607503, 46502941659, 46744556309, 46985451453, 47225627091,
  47465083223, 47703819849, 47941836969, 48179134582, 48415712689, 48651571289, 48886710383, 49121129970, 49354830050, 49587810623,
  49820071689, 50051613248, 50282435300, 50512537845, 50741920883, 50970584413, 51198528436, 51425752952, 51652257960, 51878043461,
  52103109454, 52327455940, 52551082918, 52773990389, 52996178352, 53217646808, 53438395756, 53658425197, 53877735130, 54096325556,
  54314196475, 54531347886, 54747779790, 54963492187, 55178485077, 55392758461, 55606312338, 55819146709, 56031261573, 56242656931,
  56453332783, 56663289129, 56872525970, 57081043305, 57288841135, 57495919460, 57702278280, 57907917596, 58112837407, 58317037714,
  58520518518, 58723279818, 58925321615, 59126643909, 59327246700, 59527129989, 59726293776, 59924738061, 60122462844, 60319468126,
  60515753906, 60711320185, 60906166964, 61100294242, 61293702020, 61486390298, 61678359076, 61869608354, 62060138133, 62249948412,
  62439039192, 62627410473, 62815062254, 63001994536, 63188207319, 63373700603, 63558474388, 63742528674, 63925863461, 64108478749,
  64290374537, 64471550826, 64652007615, 64831744904, 65010762693, 65189060982, 65366639771, 65543499059, 65719638846, 65895059132,
  66069759916, 66243741198, 66417002978, 66589545255, 66761368029, 66932471299, 67102855065, 67272519326, 67441464082, 67609689333,
  67777195078, 67943981316, 68110048047, 68275395270, 68440022985, 68603931192, 68767119889, 68929589076, 69091338753, 69252368919,
  69412679574, 69572270717, 69731142347, 69889294464, 70046727067, 70203440156, 70359433731, 70514707790, 70669262334, 70823097362,
  70976212874, 71128608869, 71280285347, 71431242307, 71581479749, 71730997673, 71879796079, 72027874967, 72175234336, 72321874186,
  72467794518, 72612995331, 72757476625, 72901238400, 73044280657, 73186603395, 73328206615, 73469090317, 73609254501, 73748699168,
  73887424318, 74025429951, 74162716068, 74299282670, 74435129757, 74570257330, 74704665390, 74838353938, 74971322974, 75103572500,
  75235102516, 75365913023, 75496004023, 75625375516, 75754027504, 75881959988, 76009172969, 76135666449, 76261440429, 76386494910,
  76510829894, 76634445382, 76757341376, 76879517877, 77000974887, 77121712408, 77241730440, 77361028986, 77479608047, 77597467624,
  77714607719, 77831028334, 77946729470, 78061711128, 78175973310, 78289516017, 78402339250, 78514443010, 78625827299, 78736492117,
  78846437465, 78955663344, 79064169754, 79171956695, 79279024168, 79385372173, 79491000710, 79595909778, 79700099377, 79803569506,
  79906320165, 80008351353, 80109663068, 80210255309, 80310128075, 80409281365, 80507715176, 80605429507, 80702424355, 80798699719,
  80894255596, 80989091984, 81083208880, 81176606281, 81269284185, 81361242589, 81452481490, 81543000885, 81632800770, 81721881143,
  81810242000, 81897883339, 81984805156, 82071007447, 82156490210, 82241253441, 82325297137, 82408621294, 82491225910, 82573110981,
  82654276504, 82734722476, 82814448894, 82893455755, 82971743056, 83049310795, 83126158969, 83202287576, 83277696613, 83352386078,
  83426355970, 83499606286, 83572137025, 83643948186, 83715039767, 83785411767, 83855064186, 83923997023, 83992210278, 84059703950,
  84126478040, 84192532548, 84257867475, 84322482821, 84386378588, 84449554777, 84512011390, 84573748429, 84634765896, 84695063794,
  84754642126, 84813500894, 84871640102, 84929059754, 84985759854, 85041740406, 85097001414, 85151542883, 85205364819, 85258467226,
  85310850110, 85362513477, 85413457333, 85463681684, 85513186537, 85561971898, 85610037775, 85657384174, 85704011103, 85749918569,
  85795106580, 85839575143, 85883324266, 85926353958, 85968664226, 86010255078, 86051126522, 86091278567, 86130711220, 86169424490,
  86207418384, 86244692910, 86281248076, 86317083890, 86352200359, 86386597490, 86420275290, 86453233766, 86485472924, 86516992769,
  86547793308, 86577874544, 86607236483, 86635879128, 86663802482, 86691006548, 86717491327, 86743256820, 86768303028, 86792629949,
  86816237581, 86839125920, 86861294963, 86882744703, 86903475134, 86923486247, 86942778031, 86961350475, 86979203565, 86996337286,
  87012751621, 87028446553, 87043422063, 87057678132, 87071214739, 87084031864, 87096129485, 87107507580, 87118166127, 87128105104,
  87137324488, 87145824257, 87153604389, 87160664861, 87167005651, 87172626738, 87177528101, 87181709719, 87185171572, 87187913640,
  87189935905, 87191238350, 87191820957, 87191683711, 87190826596, 87189249598, 87186952704, 87183935903, 87180199184, 87175742537,
  87170565954, 87164669428, 87158052953, 87150716525, 87142660141, 87133883799, 87124387499, 87114171241, 87103235029, 87091578866,
  87079202758, 87066106712, 87052290737, 87037754843, 87022499042, 87006523347, 86989827772, 86972412334, 86954277051, 86935421941,
  86915847025, 86895552325, 86874537864, 86852803666, 86830349758, 86807176166, 86783282919, 86758670046, 86733337578, 86707285547,
  86680513985, 86653022925, 86624812402, 86595882451, 86566233109, 86535864412, 86504776398, 86472969105, 86440442571, 86407196836,
  86373231938, 86338547918, 86303144815, 86267022669, 86230181520, 86192621408, 86154342373, 86115344454, 86075627690, 86035192119,
  85994037779, 85952164707, 85909572939, 85866262511, 85822233457, 85777485809, 85732019600, 85685834859, 85638931614, 85591309892,
  85542969718, 85493911114, 85444134100, 85393638693, 85342424909, 85290492760, 85237842255, 85184473401, 85130386199, 85075580649,
  85020056746, 84963814481, 84906853840, 84849174806, 84790777356, 84731661463, 84671827093, 84611274207, 84550002761, 84488012704,
  84425303978, 84361876518, 84297730251, 84232865098, 84167280971, 84100977772, 84033955396, 83966213726, 83897752636, 83828571989,
  83758671636, 83688051415, 83616711152, 83544650658, 83471869730, 83398368147, 83324145670, 83249202079, 83173537173, 83097150767,
  83020042692, 82942212796, 82863660942, 82784387014, 82704390907, 82623672530, 82542231807, 82460068676, 82377183088, 82293575008,
  82209244414, 82124191296, 82038415655, 81951917506, 81864696873, 81776753793, 81688088312, 81598700487, 81508590385, 81417758081,
  81326203660, 81233927216, 81140928852, 81047208676, 80952766807, 80857603369, 80761718494, 80665112320, 80567784992, 80469736661,
  80370967482, 80271477616, 80171267229, 80070336491, 79968685576, 79866314663, 79763223933, 79659413575, 79554883792, 79449634786,
  79343666763, 79236979928, 79129574487, 79021450646, 78912608611, 78803048588, 78692770786, 78581775413, 78470062674, 78357632774,
  78244485913, 78130622289, 78016042096, 77900745526, 77784732767, 77668004001, 77550559406, 77432399156, 77313523419, 77193932357,
  77073626126, 76952604876, 76830868753, 76708417896, 76585252437, 76461372497, 76336778191, 76211469622, 76085446886, 75958710067,
  75831259240, 75703094468, 75574215802, 75444623282, 75314316936, 75183296778, 75051562809, 74919115017, 74785953376, 74652077844,
  74517488363, 74382184858, 74246167238, 74109435394, 73971989199, 73833828508, 73694953154, 73555362951, 73415057692, 73274037148,
  73132301068, 72989849176, 72846681171, 72702796729, 72558195497, 72412877095, 72266841116, 72120087121, 71972614643, 71824423181,
  71675512201, 71525881134, 71375529374, 71224456276, 71072661156, 70920143287, 70766901897, 70612936170, 70458245240, 70302828190,
  70146684049, 69989811789, 69832210320, 69673878489, 69514815073, 69355018777, 69194488226, 69033221960, 68871218429, 68708475981,
  68544992855, 68380767170, 68215796909, 68050079902, 67883613805, 67716396063, 67548428800, 67379714183, 67210254260, 67040050917,
  66869106088, 66697421668, 66525000236, 66351843010, 66177951817, 66003328446, 65827974649, 65651892141, 65475082599, 65297547664,
  65119288938, 64940307940, 64760606199, 64580185205, 64399046410, 64217191229, 64034621039, 63851337131, 63667340806, 63482633326,
  63297215915, 63111089759, 62924255955, 62736715611, 62548469796, 62359519541, 62169865835, 61979509629, 61788451833, 61596693318,
  61404234860, 61211077249, 61017221234, 60822667522, 60627416779, 60431469629, 60234827328, 60037491650, 59839462960, 59640741693,
  59441328125, 59241222489, 59040425090, 58838936069, 58636755521, 58433884227, 58230322181, 58026069333, 57821125582, 57615490780,
  57409164729, 57202147181, 56994437970, 56786036744, 56576943101, 56367156584, 56156676822, 55945503248, 55733635240, 55521072264,
  55307813581, 55093858838, 54879207324, 54663858115, 54447810225, 54231062605, 54013614141, 53795463813, 53576610370, 53357052493,
  53136788791, 52915817800, 52694138155, 52471748240, 52248646359, 52024830737, 51800299778, 51575051676, 51349084134, 51122395186,
  50894982676, 50666844181, 50437977495, 50208379965, 49978049232, 49746982383, 49515176690, 49282629224, 49049336920, 48815296612,
  48580504974, 48344958507, 48108653596, 47871586471, 47633753202, 47395149708, 47155771689, 46915614849, 46674674498, 46432945738,
  46190423450, 45947102280, 45702976621, 45458040604, 45212288069, 44965712555, 44718307270, 44470065156, 44220978656, 43971039797,
  43720240150, 43468570787, 43216022228, 42962584384, 42708246486, 42452997037, 42196823619, 41939712826, 41681650107, 41422619565,
  41162603714, 40901583113, 40639535918, 40376437218, 40112257317, 39847601767, 39582478492, 39316874111, 39050769641, 38784173023,
  38517081377, 38249585397, 37981510784, 37712937823, 37443863503, 37174284770, 36904198530, 36633601644, 36362490931, 36090863164,
  35818709169, 35546031532, 35272826886, 34999091813, 34724822847, 34450016467, 34174662912, 33898764753, 33622318310, 33345319857,
  33067765586, 32789645175, 32510961183, 32231709646, 31951886508, 31671487661, 31390508930, 31108946071, 30826794769, 30544043709,
  30260695364, 29976745196, 29692188587, 29407020836, 29121237162, 28834920471, 28548139141, 28260711833, 27972648160, 27683927843,
  27394545382, 27104510564, 26813802301, 26522414799, 26230437175, 25937768237, 25644401804, 25350331600, 25055551188, 24760054012,
  24463833394, 24166899632, 23869228564, 23570813068, 23271645828, 22971737398, 22671062099, 22369612140, 22067398230, 21764393431,
  21460646936, 21156111886, 20850760025, 20544582348, 20237569578, 19929712218, 19621021378, 19311466146, 19001036242, 18689721124,
  18377509913, 18064413919, 17750399129, 17435453687, 17119565404, 16802756022, 16484996390, 16166221126, 15846470779, 15525718875,
  15203928300, 14881124914, 14557248556, 14232334650, 13906308800, 13579192208, 13250956082, 12921579599, 12591046850, 12259333561,
  11926414254, 11592270033, 11256877263, 10920211444, 10582248852, 10242957177, 9902332381, 9560319134, 9216885607, 8871998242,
  8525621305, 8177716601, 7828244350, 7477160998, 7124421119, 6769975374, 6413782316, 6055770083, 5695876875, 5334035664,
  4970172929, 4604207980, 4236052391, 3865607601, 3492768050, 3117402643, 2739370416, 2358509265, 1974629606, 1587508917,
  1196875538, 802397690, 403654908, 0]

private def eVec130 : List Nat :=
[0, 3935867, 7868189, 11796928, 15722046, 19643505, 23561269, 27475299, 31385558, 35292009,
  39194615, 43093339, 46988143, 50878991, 54765845, 58648670, 62527427, 66402080, 70272594, 74138930,
  78001053, 81858927, 85712514, 89561780, 93406686, 97247199, 101083281, 104914896, 108742009, 112564585,
  116382586, 120195978, 124004725, 127808792, 131608144, 135402744, 139192558, 142977551, 146757687, 150532932,
  154303251, 158068609, 161828971, 165584303, 169334570, 173079737, 176819771, 180554636, 184284299, 188008726,
  191727882, 195441734, 199150248, 202853389, 206551125, 210243421, 213930244, 217611561, 221287337, 224957541,
  228622139, 232281097, 235934383, 239581963, 243223806, 246859877, 250490145, 254114577, 257733141, 261345803,
  264952533, 268553296, 272148063, 275736799, 279319474, 282896056, 286466513, 290030813, 293588925, 297140816,
  300686457, 304225815, 307758860, 311285560, 314805884, 318319801, 321827281, 325328293, 328822806, 332310789,
  335792213, 339267046, 342735259, 346196822, 349651703, 353099875, 356541306, 359975966, 363403827, 366824858,
  370239030, 373646314, 377046681, 380440100, 383826544, 387205983, 390578388, 393943731, 397301982, 400653114,
  403997097, 407333904, 410663505, 413985874, 417300981, 420608799, 423909299, 427202455, 430488238, 433766621,
  437037576, 440301077, 443557094, 446805603, 450046574, 453279982, 456505800, 459724000, 462934556, 466137442,
  469332631, 472520096, 475699812, 478871753, 482035891, 485192202, 488340659, 491481237, 494613911, 497738653,
  500855440, 503964246, 507065046, 510157814, 513242525, 516319156, 519387680, 522448073, 525500311, 528544369,
  531580223, 534607849, 537627222, 540638318, 543641114, 546635585, 549621709, 552599460, 555568817, 558529755,
  561482251, 564426282, 567361825, 570288857, 573207356, 576117297, 579018659, 581911420, 584795556, 587671046,
  590537868, 593395998, 596245416, 599086099, 601918026, 604741175, 607555525, 610361054, 613157740, 615945563,
  618724502, 621494535, 624255642, 627007802, 629750994, 632485198, 635210393, 637926560, 640633677, 643331725,
  646020684, 648700533, 651371254, 654032827, 656685232, 659328449, 661962460, 664587244, 667202785, 669809061,
  672406054, 674993746, 677572119, 680141152, 682700829, 685251131, 687792039, 690323536, 692845604, 695358224,
  697861380, 700355054, 702839227, 705313883, 707779005, 710234575, 712680577, 715116993, 717543807, 719961001,
  722368561, 724766468, 727154707, 729533261, 731902115, 734261252, 736610656, 738950313, 741280205, 743600318,
  745910637, 748211145, 750501828, 752782670, 755053658, 757314775, 759566007, 761807340, 764038759, 766260250,
  768471798, 770673390, 772865011, 775046647, 777218285, 779379911, 781531511, 783673073, 785804582, 787926025,
  790037390, 792138663, 794229832, 796310883, 798381805, 800442584, 802493208, 804533666, 806563944, 808584031,
  810593915, 812593584, 814583026, 816562230, 818531185, 820489878, 822438299, 824376437, 826304280, 828221819,
  830129041, 832025937, 833912495, 835788706, 837654559, 839510044, 841355151, 843189871, 845014192, 846828106,
  848631602, 850424672, 852207306, 853979495, 855741230, 857492502, 859233301, 860963619, 862683448, 864392778,
  866091602, 867779911, 869457698, 871124953, 872781669, 874427838, 876063452, 877688505, 879302987, 880906893,
  882500214, 884082944, 885655075, 887216602, 888767516, 890307811, 891837481, 893356519, 894864919, 896362675,
  897849780, 899326229, 900792016, 902247135, 903691580, 905125346, 906548428, 907960821, 909362518, 910753515,
  912133808, 913503391, 914862260, 916210410, 917547836, 918874535, 920190502, 921495732, 922790223, 924073970,
  925346969, 926609217, 927860709, 929101444, 930331417, 931550624, 932759064, 933956734, 935143629, 936319748,
  937485087, 938639645, 939783419, 940916407, 942038606, 943150015, 944250630, 945340452, 946419478, 947487705,
  948545134, 949591762, 950627588, 951652611, 952666830, 953670245, 954662853, 955644655, 956615649, 957575836,
  958525215, 959463786, 960391549, 961308503, 962214648, 963109986, 963994516, 964868238, 965731153, 966583262,
  967424566, 968255065, 969074760, 969883653, 970681744, 971469036, 972245528, 973011223, 973766123, 974510230,
  975243544, 975966068, 976677805, 977378756, 978068924, 978748311, 979416919, 980074752, 980721812, 981358102,
  981983625, 982598383, 983202381, 983795622, 984378108, 984949844, 985510833, 986061078, 986600585, 987129356,
  987647395, 988154708, 988651298, 989137169, 989612326, 990076774, 990530518, 990973562, 991405911, 991827570,
  992238545, 992638840, 993028462, 993407415, 993775705, 994133338, 994480320, 994816656, 995142352, 995457416,
  995761852, 996055667, 996338868, 996611462, 996873454, 997124851, 997365662, 997595891, 997815547, 998024637,
  998223167, 998411146, 998588580, 998755478, 998911846, 999057694, 999193028, 999317857, 999432188, 999536030,
  999629392, 999712281, 999784706, 999846675, 999898198, 999939283, 999969939, 999990175, 1000000000, 999999423,
  999988454, 999967101, 999935375, 999893284, 999840839, 999778049, 999704924, 999621474, 999527710, 999423640,
  999309276, 999184627, 999049705, 998904519, 998749080, 998583400, 998407487, 998221355, 998025012, 997818472,
  997601743, 997374839, 997137770, 996890547, 996633183, 996365688, 996088075, 995800354, 995502539, 995194641,
  994876672, 994548644, 994210570, 993862462, 993504333, 993136194, 992758059, 992369940, 991971851, 991563804,
  991145813, 990717890, 990280048, 989832302, 989374664, 988907148, 988429768, 987942538, 987445471, 986938580,
  986421882, 985895388, 985359114, 984813074, 984257283, 983691754, 983116503, 982531543, 981936891, 981332560,
  980718567, 980094925, 979461650, 978818757, 978166262, 977504180, 976832527, 976151318, 975460569, 974760295,
  974050514, 973331239, 972602489, 971864278, 971116623, 970359541, 969593048, 968817159, 968031893, 967237265,
  966433293, 965619993, 964797381, 963965476, 963124294, 962273852, 961414168, 960545258, 959667141, 958779834,
  957883353, 956977718, 956062945, 955139053, 954206059, 953263980, 952312836, 951352645, 950383423, 949405190,
  948417964, 947421763, 946416606, 945402510, 944379496, 943347580, 942306783, 941257122, 940198617, 939131286,
  938055148, 936970222, 935876528, 934774085, 933662911, 932543026, 931414449, 930277200, 929131297, 927976761,
  926813611, 925641867, 924461547, 923272672, 922075262, 920869336, 919654915, 918432017, 917200663, 915960874,
  914712668, 913456066, 912191088, 910917755, 909636086, 908346101, 907047822, 905741268, 904426460, 903103418,
  901772162, 900432714, 899085093, 897729320, 896365416, 894993401, 893613297, 892225123, 890828901, 889424652,
  888012397, 886592158, 885163956, 883727813, 882283751, 880831792, 879371958, 877904272, 876428754, 874945429,
  873454319, 871955446, 870448834, 868934504, 867412481, 865882788, 864345447, 862800482, 861247916, 859687774,
  858120078, 856544853, 854962121, 853371908, 851774236, 850169131, 848556616, 846936714, 845309452, 843674851,
  842032938, 840383737, 838727271, 837063566, 835392646, 833714535, 832029259, 830336842, 828637309, 826930684,
  825216993, 823496260, 821768511, 820033769, 818292061, 816543411, 814787845, 813025386, 811256061, 809479895,
  807696912, 805907138, 804110598, 802307317, 800497321, 798680634, 796857281, 795027289, 793190682, 791347485,
  789497724, 787641424, 785778610, 783909307, 782033541, 780151337, 778262720, 776367715, 774466347, 772558643,
  770644626, 768724322, 766797756, 764864954, 762925940, 760980740, 759029378, 757071881, 755108272, 753138576,
  751162820, 749181027, 747193224, 745199434, 743199682, 741193994, 739182394, 737164908, 735141559, 733112373,
  731077375, 729036588, 726990038, 724937749, 722879747, 720816054, 718746697, 716671699, 714591084, 712504878,
  710413104, 708315787, 706212950, 704104619, 701990817, 699871569, 697746898, 695616828, 693481384, 691340589,
  689194468, 687043043, 684886339, 682724380, 680557188, 678384788, 676207204, 674024458, 671836574, 669643576,
  667445487, 665242330, 663034128, 660820905, 658602684, 656379487, 654151353, 651918320, 649680425, 647437707,
  645190201, 642937946, 640680977, 638419331, 636153043, 633882150, 631606686, 629326688, 627042189, 624753225,
  622459830, 620162038, 617859882, 615553397, 613242615, 610927570, 608608295, 606284821, 603957182, 601625409,
  599289534, 596949589, 594605605, 592257613, 589905644, 587549728, 585189896, 582826178, 580458604, 578087204,
  575712006, 573333041, 570950336, 568563922, 566173826, 563780077, 561382703, 558981731, 556577190, 554169107,
  551757509, 549342423, 546923876, 544501895, 542076506, 539647735, 537215608, 534780151, 532341390, 529899351,
  527454057, 525005535, 522553809, 520098904, 517640844, 515179654, 512715357, 510247978, 507777541, 505304068,
  502827583, 500348109, 497865670, 495380288, 492891985, 490400785, 487906709, 485409780, 482910020, 480407449,
  477902091, 475393966, 472883096, 470369502, 467853204, 465334224, 462812582, 460288299, 457761394, 455231889,
  452699803, 450165156, 447627968, 445088258, 442546046, 440001350, 437454191, 434904586, 432352555, 429798117,
  427241290, 424682091, 422120541, 419556656, 416990455, 414421955, 411851174, 409278130, 406702840, 404125321,
  401545591, 398963666, 396379564, 393793300, 391204893, 388614358, 386021711, 383426969, 380830148, 378231264,
  375630333, 373027371, 370422393, 367815414, 365206450, 362595517, 359982630, 357367803, 354751051, 352132390,
  349511833, 346889397, 344265094, 341638939, 339010948, 336382957, 333754966, 331126975, 328498984, 325870993,
  323243002, 320615011, 317987020, 315359029, 312731038, 310103047, 307475056, 304847065, 302219074, 299591083,
  296963092, 294335101, 291707110, 289079119, 286451128, 283823136, 281195144, 278567152, 275939160, 273311168,
  270683176, 268055184, 265427192, 262799200, 260171208, 257543216, 254915224, 252287232, 249659240, 247031248,
  244403256, 241775264, 239147272, 236519280, 233891288, 231263296, 228635304, 226007312, 223379320, 220751328,
  218123336, 215495344, 212867352, 210239360, 207611368, 204983376, 202355384, 199727392, 197099400, 194471408,
  191843416, 189215424, 186587432, 183959440, 181331448, 178703456, 176075464, 173447472, 170819480, 168191488,
  165563496, 162935504, 160307512, 157679520, 155051528, 152423536, 149795544, 147167552, 144539560, 141911568,
  139283576, 136655584, 134027592, 131399600, 128771608, 126143616, 123515624, 120887632, 118259640, 115631648,
  113003656, 110375664, 107747672, 105119680, 102491688, 99863696, 97235704, 94607712, 91979720, 89351728,
  86723736, 84095744, 81467752, 78839760, 76211768, 73583776, 70955784, 68327792, 65699800, 63071808,
  60443816, 57815824, 55187832, 52559840, 49931848, 47303856, 44675864, 42047872, 39419880, 36791888,
  34163896, 31535904, 28907912, 26279920, 23651928, 21023936, 18395944, 15767952, 13139960, 10511968,
  7883976, 5255984, 2627992, 0]

private def u130 : List Nat :=
[0, 353857421, 706995336, 1059413746, 1411112651, 1762092051, 2112351946, 2461892336, 2810713221, 3158814601,
  3506196476, 3852858846, 4198801711, 4544025071, 4888528927, 5232313278, 5575378124, 5917723465, 6259349301, 6600255632,
  6940442458, 7279909779, 7618657595, 7956685906, 8293994712, 8630584014, 8966453811, 9301604103, 9636034890, 9969746172,
  10302737949, 10635010221, 10966562988, 11297396250, 11627510007, 11956904259, 12285579006, 12613534248, 12940769985, 13267286217,
  13593082944, 13918160166, 14242517883, 14566156094, 14889074800, 15211274001, 15532753697, 15853513888, 16173554574, 16492875754,
  16811477429, 17129359599, 17446522264, 17762965424, 18078689078, 18393693227, 18707977871, 19021543009, 19334388642, 19646514769,
  19957921391, 20268608508, 20578576119, 20887824225, 21196352825, 21504161920, 21811251509, 22117621593, 22423272171, 22728203244,
  23032414811, 23335906873, 23638679429, 23940732480, 24242066025, 24542680065, 24842574599, 25141749628, 25440205151, 25737941169,
  26034957681, 26331254688, 26626832190, 26921690186, 27215828677, 27509247662, 27801947142, 28093927117, 28385187586, 28675728550,
  28965550009, 29254651963, 29543034411, 29830697354, 30117640792, 30403864725, 30689369153, 30974154076, 31258219494, 31541565407,
  31824191815, 32106098718, 32387286117, 32667754011, 32947502400, 33226531285, 33504840665, 33782430540, 34059300911, 34335451778,
  34610883140, 34885594997, 35159587350, 35432860199, 35705413543, 35977247383, 36248361719, 36518756551, 36788431879, 37057387702,
  37325624021, 37593140836, 37859938147, 38126015954, 38391374257, 38656013056, 38919932351, 39183132142, 39445612429, 39707373212,
  39968414490, 40228736264, 40488338534, 40747221300, 41005384562, 41262828320, 41519552573, 41775557322, 42030842567, 42285408307,
  42539254543, 42792381275, 43044788502, 43296476224, 43547444442, 43797693155, 44047222363, 44296032066, 44544122264, 44791492957,
  45038144145, 45284075828, 45529288006, 45773780678, 46017553845, 46260607506, 46502941662, 46744556312, 46985451456, 47225627094,
  47465083226, 47703819852, 47941836972, 48179134585, 48415712692, 48651571292, 48886710386, 49121129973, 49354830053, 49587810626,
  49820071692, 50051613251, 50282435303, 50512537848, 50741920887, 50970584417, 51198528440, 51425752956, 51652257964, 51878043465,
  52103109458, 52327455944, 52551082922, 52773990393, 52996178356, 53217646812, 53438395760, 53658425201, 53877735134, 54096325560,
  54314196479, 54531347890, 54747779794, 54963492191, 55178485081, 55392758465, 55606312342, 55819146713, 56031261577, 56242656935,
  56453332787, 56663289133, 56872525974, 57081043309, 57288841139, 57495919464, 57702278284, 57907917600, 58112837411, 58317037718,
  58520518522, 58723279822, 58925321619, 59126643913, 59327246704, 59527129993, 59726293780, 59924738065, 60122462848, 60319468130,
  60515753910, 60711320189, 60906166968, 61100294246, 61293702024, 61486390302, 61678359080, 61869608358, 62060138137, 62249948416,
  62439039196, 62627410477, 62815062258, 63001994540, 63188207323, 63373700607, 63558474392, 63742528678, 63925863465, 64108478753,
  64290374541, 64471550830, 64652007619, 64831744908, 65010762697, 65189060986, 65366639775, 65543499063, 65719638850, 65895059136,
  66069759920, 66243741202, 66417002982, 66589545259, 66761368033, 66932471304, 67102855070, 67272519331, 67441464087, 67609689338,
  67777195083, 67943981321, 68110048052, 68275395275, 68440022990, 68603931197, 68767119894, 68929589081, 69091338758, 69252368924,
  69412679579, 69572270722, 69731142352, 69889294469, 70046727072, 70203440161, 70359433736, 70514707795, 70669262339, 70823097367,
  70976212879, 71128608874, 71280285352, 71431242312, 71581479754, 71730997678, 71879796084, 72027874972, 72175234341, 72321874191,
  72467794523, 72612995336, 72757476630, 72901238405, 73044280662, 73186603400, 73328206620, 73469090322, 73609254506, 73748699173,
  73887424323, 74025429956, 74162716073, 74299282675, 74435129762, 74570257335, 74704665395, 74838353943, 74971322979, 75103572505,
  75235102521, 75365913028, 75496004028, 75625375521, 75754027509, 75881959993, 76009172974, 76135666454, 76261440434, 76386494915,
  76510829899, 76634445387, 76757341381, 76879517882, 77000974892, 77121712413, 77241730445, 77361028991, 77479608052, 77597467629,
  77714607724, 77831028339, 77946729475, 78061711133, 78175973315, 78289516022, 78402339255, 78514443015, 78625827304, 78736492122,
  78846437470, 78955663349, 79064169759, 79171956700, 79279024173, 79385372178, 79491000715, 79595909783, 79700099382, 79803569511,
  79906320170, 80008351358, 80109663073, 80210255314, 80310128080, 80409281370, 80507715181, 80605429512, 80702424360, 80798699724,
  80894255601, 80989091989, 81083208885, 81176606286, 81269284190, 81361242594, 81452481495, 81543000890, 81632800775, 81721881148,
  81810242005, 81897883344, 81984805161, 82071007452, 82156490215, 82241253446, 82325297142, 82408621299, 82491225915, 82573110986,
  82654276509, 82734722481, 82814448899, 82893455760, 82971743061, 83049310800, 83126158974, 83202287581, 83277696618, 83352386083,
  83426355975, 83499606291, 83572137030, 83643948191, 83715039772, 83785411772, 83855064191, 83923997028, 83992210283, 84059703955,
  84126478045, 84192532553, 84257867480, 84322482826, 84386378593, 84449554782, 84512011395, 84573748434, 84634765901, 84695063799,
  84754642131, 84813500899, 84871640107, 84929059759, 84985759859, 85041740411, 85097001419, 85151542888, 85205364824, 85258467231,
  85310850115, 85362513482, 85413457338, 85463681689, 85513186542, 85561971903, 85610037780, 85657384179, 85704011108, 85749918574,
  85795106585, 85839575148, 85883324271, 85926353963, 85968664231, 86010255083, 86051126527, 86091278572, 86130711225, 86169424495,
  86207418389, 86244692915, 86281248081, 86317083895, 86352200364, 86386597495, 86420275295, 86453233771, 86485472929, 86516992774,
  86547793313, 86577874549, 86607236488, 86635879133, 86663802487, 86691006553, 86717491332, 86743256825, 86768303033, 86792629954,
  86816237586, 86839125925, 86861294968, 86882744708, 86903475139, 86923486252, 86942778036, 86961350480, 86979203570, 86996337291,
  87012751626, 87028446558, 87043422068, 87057678137, 87071214744, 87084031869, 87096129490, 87107507585, 87118166132, 87128105109,
  87137324493, 87145824262, 87153604394, 87160664866, 87167005656, 87172626743, 87177528106, 87181709724, 87185171577, 87187913645,
  87189935910, 87191238355, 87191820962, 87191683716, 87190826601, 87189249603, 87186952709, 87183935908, 87180199189, 87175742542,
  87170565959, 87164669433, 87158052958, 87150716530, 87142660146, 87133883804, 87124387504, 87114171246, 87103235034, 87091578871,
  87079202763, 87066106717, 87052290742, 87037754848, 87022499047, 87006523352, 86989827777, 86972412339, 86954277056, 86935421946,
  86915847030, 86895552330, 86874537869, 86852803671, 86830349763, 86807176171, 86783282924, 86758670051, 86733337583, 86707285552,
  86680513990, 86653022930, 86624812407, 86595882456, 86566233114, 86535864417, 86504776403, 86472969110, 86440442576, 86407196841,
  86373231943, 86338547923, 86303144820, 86267022674, 86230181525, 86192621413, 86154342378, 86115344459, 86075627695, 86035192124,
  85994037784, 85952164712, 85909572944, 85866262516, 85822233462, 85777485814, 85732019605, 85685834864, 85638931619, 85591309897,
  85542969723, 85493911119, 85444134105, 85393638698, 85342424914, 85290492765, 85237842260, 85184473406, 85130386204, 85075580654,
  85020056751, 84963814486, 84906853845, 84849174811, 84790777361, 84731661468, 84671827098, 84611274212, 84550002766, 84488012709,
  84425303983, 84361876523, 84297730256, 84232865103, 84167280976, 84100977777, 84033955401, 83966213731, 83897752641, 83828571994,
  83758671641, 83688051420, 83616711157, 83544650663, 83471869735, 83398368152, 83324145675, 83249202084, 83173537178, 83097150772,
  83020042697, 82942212801, 82863660947, 82784387019, 82704390912, 82623672535, 82542231812, 82460068681, 82377183093, 82293575013,
  82209244419, 82124191301, 82038415660, 81951917511, 81864696878, 81776753798, 81688088317, 81598700492, 81508590390, 81417758086,
  81326203665, 81233927221, 81140928857, 81047208681, 80952766812, 80857603374, 80761718499, 80665112325, 80567784997, 80469736666,
  80370967487, 80271477621, 80171267234, 80070336496, 79968685581, 79866314668, 79763223938, 79659413580, 79554883797, 79449634791,
  79343666768, 79236979933, 79129574492, 79021450651, 78912608616, 78803048593, 78692770791, 78581775418, 78470062679, 78357632779,
  78244485918, 78130622294, 78016042101, 77900745531, 77784732772, 77668004005, 77550559410, 77432399160, 77313523423, 77193932361,
  77073626130, 76952604880, 76830868757, 76708417900, 76585252441, 76461372501, 76336778195, 76211469626, 76085446890, 75958710071,
  75831259244, 75703094472, 75574215806, 75444623286, 75314316940, 75183296782, 75051562813, 74919115021, 74785953380, 74652077848,
  74517488367, 74382184862, 74246167242, 74109435398, 73971989203, 73833828512, 73694953158, 73555362955, 73415057696, 73274037152,
  73132301072, 72989849180, 72846681175, 72702796733, 72558195501, 72412877099, 72266841120, 72120087125, 71972614647, 71824423185,
  71675512205, 71525881138, 71375529378, 71224456280, 71072661160, 70920143291, 70766901901, 70612936174, 70458245244, 70302828194,
  70146684053, 69989811793, 69832210324, 69673878493, 69514815077, 69355018781, 69194488230, 69033221964, 68871218433, 68708475985,
  68544992859, 68380767174, 68215796913, 68050079906, 67883613809, 67716396067, 67548428804, 67379714187, 67210254264, 67040050921,
  66869106092, 66697421672, 66525000240, 66351843014, 66177951821, 66003328450, 65827974653, 65651892145, 65475082603, 65297547668,
  65119288942, 64940307944, 64760606203, 64580185209, 64399046414, 64217191233, 64034621043, 63851337135, 63667340810, 63482633330,
  63297215918, 63111089762, 62924255958, 62736715614, 62548469799, 62359519544, 62169865838, 61979509632, 61788451836, 61596693321,
  61404234863, 61211077252, 61017221237, 60822667525, 60627416782, 60431469632, 60234827331, 60037491653, 59839462963, 59640741696,
  59441328128, 59241222492, 59040425093, 58838936072, 58636755524, 58433884230, 58230322184, 58026069336, 57821125585, 57615490783,
  57409164732, 57202147184, 56994437973, 56786036747, 56576943104, 56367156587, 56156676825, 55945503251, 55733635243, 55521072267,
  55307813584, 55093858841, 54879207327, 54663858118, 54447810228, 54231062608, 54013614144, 53795463816, 53576610373, 53357052496,
  53136788794, 52915817803, 52694138158, 52471748243, 52248646362, 52024830740, 51800299781, 51575051679, 51349084137, 51122395189,
  50894982679, 50666844184, 50437977498, 50208379968, 49978049235, 49746982386, 49515176693, 49282629227, 49049336923, 48815296615,
  48580504977, 48344958510, 48108653599, 47871586474, 47633753205, 47395149711, 47155771692, 46915614852, 46674674501, 46432945741,
  46190423453, 45947102282, 45702976623, 45458040606, 45212288071, 44965712557, 44718307272, 44470065158, 44220978658, 43971039799,
  43720240152, 43468570789, 43216022230, 42962584386, 42708246488, 42452997039, 42196823621, 41939712828, 41681650109, 41422619567,
  41162603716, 40901583115, 40639535920, 40376437220, 40112257319, 39847601769, 39582478494, 39316874113, 39050769643, 38784173025,
  38517081379, 38249585399, 37981510786, 37712937825, 37443863505, 37174284772, 36904198532, 36633601646, 36362490933, 36090863166,
  35818709171, 35546031534, 35272826888, 34999091815, 34724822849, 34450016469, 34174662914, 33898764755, 33622318312, 33345319859,
  33067765588, 32789645177, 32510961185, 32231709648, 31951886510, 31671487663, 31390508932, 31108946073, 30826794771, 30544043711,
  30260695366, 29976745198, 29692188589, 29407020838, 29121237164, 28834920473, 28548139143, 28260711835, 27972648162, 27683927845,
  27394545384, 27104510566, 26813802303, 26522414801, 26230437177, 25937768239, 25644401806, 25350331601, 25055551189, 24760054013,
  24463833395, 24166899633, 23869228565, 23570813069, 23271645829, 22971737399, 22671062100, 22369612141, 22067398231, 21764393432,
  21460646937, 21156111887, 20850760026, 20544582349, 20237569579, 19929712219, 19621021379, 19311466147, 19001036243, 18689721125,
  18377509914, 18064413920, 17750399130, 17435453688, 17119565405, 16802756023, 16484996391, 16166221127, 15846470780, 15525718876,
  15203928301, 14881124915, 14557248557, 14232334651, 13906308801, 13579192209, 13250956083, 12921579600, 12591046851, 12259333562,
  11926414255, 11592270034, 11256877264, 10920211445, 10582248853, 10242957178, 9902332382, 9560319135, 9216885608, 8871998243,
  8525621306, 8177716602, 7828244351, 7477160999, 7124421120, 6769975375, 6413782317, 6055770084, 5695876876, 5334035665,
  4970172930, 4604207981, 4236052392, 3865607602, 3492768051, 3117402644, 2739370417, 2358509266, 1974629607, 1587508918,
  1196875539, 802397691, 403654909, 0]

private def c169_out : List Nat :=
[0, 332308195, 663980455, 995016498, 1325416043, 1655178809, 1984304516, 2312792885, 2640643637, 2967856494,
  3294431179, 3620367415, 3945664926, 4270323437, 4594342674, 4917722363, 5240462231, 5562562005, 5884021414, 6204840186,
  6525018051, 6844554740, 7163449984, 7481703514, 7799315063, 8116284364, 8432611150, 8748295156, 9063336118, 9377733771,
  9691487852, 10004598098, 10317064246, 10628886036, 10940063207, 11250595499, 11560482652, 11869724408, 12178320509, 12486270697,
  12793574716, 13100232310, 13406243224, 13711607204, 14016323995, 14320393345, 14623815001, 14926588711, 15228714224, 15530191289,
  15831019657, 16131199079, 16430729306, 16729610091, 17027841186, 17325422346, 17622353324, 17918633876, 18214263757, 18509242724,
  18803570534, 19097246944, 19390271713, 19682644600, 19974365365, 20265433768, 20555849570, 20845612533, 21134722420, 21423178993,
  21710982017, 21998131255, 22284626473, 22570467437, 22855653913, 23140185669, 23424062472, 23707284091, 23989850295, 24271760853,
  24553015536, 24833614116, 25113556364, 25392842053, 25671470955, 25949442845, 26226757497, 26503414686, 26779414188, 27054755779,
  27329439237, 27603464339, 27876830863, 28149538589, 28421587296, 28692976765, 28963706777, 29233777113, 29503187555, 29771937887,
  30040027892, 30307457354, 30574226058, 30840333790, 31105780336, 31370565482, 31634689016, 31898150726, 32160950401, 32423087830,
  32684562802, 32945375109, 33205524541, 33465010890, 33723833949, 33981993511, 34239489369, 34496321318, 34752489152, 35007992667,
  35262831659, 35517005925, 35770515262, 36023359468, 36275538341, 36527051681, 36777899287, 37028080960, 37277596500, 37526445710,
  37774628391, 38022144346, 38268993379, 38515175293, 38760689893, 39005536984, 39249716372, 39493227863, 39736071264, 39978246383,
  40219753027, 40460591006, 40700760129, 40940260205, 41179091045, 41417252461, 41654744263, 41891566264, 42127718277, 42363200116,
  42598011594, 42832152526, 43065622727, 43298422013, 43530550200, 43762007105, 43992792546, 44222906341, 44452348308, 44681118267,
  44909216038, 45136641441, 45363394297, 45589474428, 45814881656, 46039615803, 46263676693, 46487064151, 46709778000, 46931818066,
  47153184174, 47373876151, 47593893823, 47813237018, 48031905565, 48249899291, 48467218026, 48683861600, 48899829842, 49115122584,
  49329739658, 49543680895, 49756946128, 49969535191, 50181447917, 50392684140, 50603243696, 50813126420, 51022332148, 51230860716,
  51438711962, 51645885724, 51852381840, 52058200150, 52263340492, 52467802707, 52671586635, 52874692118, 53077118997, 53278867114,
  53479936313, 53680326436, 53880037328, 54079068833, 54277420797, 54475093064, 54672085481, 54868397895, 55064030152, 55258982101,
  55453253589, 55646844466, 55839754580, 56031983781, 56223531920, 56414398847, 56604584414, 56794088472, 56982910873, 57171051471,
  57358510118, 57545286668, 57731380975, 57916792893, 58101522277, 58285568983, 58468932867, 58651613784, 58833611592, 59014926147,
  59195557307, 59375504930, 59554768874, 59733348998, 59911245161, 60088457223, 60264985044, 60440828484, 60615987403, 60790461663,
  60964251126, 61137355653, 61309775107, 61481509351, 61652558248, 61822921661, 61992599455, 62161591494, 62329897643, 62497517767,
  62664451732, 62830699404, 62996260650, 63161135336, 63325323331, 63488824502, 63651638717, 63813765845, 63975205756, 64135958319,
  64296023404, 64455400882, 64614090624, 64772092501, 64929406386, 65086032151, 65241969669, 65397218813, 65551779458, 65705651477,
  65858834746, 66011329140, 66163134536, 66314250809, 66464677837, 66614415497, 66763463667, 66911822225, 67059491051, 67206470024,
  67352759024, 67498357932, 67643266629, 67787484997, 67931012918, 68073850275, 68215996951, 68357452830, 68498217796, 68638291735,
  68777674531, 68916366071, 69054366242, 69191674931, 69328292025, 69464217413, 69599450983, 69733992625, 69867842229, 70000999685,
  70133464885, 70265237719, 70396318080, 70526705860, 70656400953, 70785403252, 70913712651, 71041329045, 71168252329, 71294482399,
  71420019151, 71544862482, 71669012289, 71792468469, 71915230920, 72037299542, 72158674233, 72279354892, 72399341419, 72518633715,
  72637231680, 72755135216, 72872344224, 72988858605, 73104678262, 73219803098, 73334233015, 73447967916, 73561007705, 73673352285,
  73785001561, 73895955436, 74006213815, 74115776602, 74224643703, 74332815021, 74440290462, 74547069931, 74653153333, 74758540573,
  74863231556, 74967226187, 75070524371, 75173126013, 75275031017, 75376239288, 75476750730, 75576565247, 75675682742, 75774103119,
  75871826280, 75968852127, 76065180562, 76160811487, 76255744803, 76349980411, 76443518212, 76536358107, 76628499997, 76719943784,
  76810689368, 76900736651, 76990085534, 77078735918, 77166687706, 77253940800, 77340495103, 77426350518, 77511506948, 77595964297,
  77679722470, 77762781372, 77845140909, 77926800986, 78007761511, 78088022391, 78167583535, 78246444851, 78324606249, 78402067640,
  78478828935, 78554890046, 78630250887, 78704911370, 78778871411, 78852130925, 78924689829, 78996548040, 79067705477, 79138162058,
  79207917704, 79276972336, 79345325876, 79412978248, 79479929376, 79546179184, 79611727600, 79676574550, 79740719963, 79804163768,
  79866905895, 79928946276, 79990284843, 80050921529, 80110856268, 80170088996, 80228619649, 80286448164, 80343574479, 80399998533,
  80455720266, 80510739619, 80565056533, 80618670951, 80671582815, 80723792070, 80775298660, 80826102530, 80876203627, 80925601898,
  80974297290, 81022289750, 81069579228, 81116165672, 81162049032, 81207229258, 81251706301, 81295480111, 81338550639, 81380917837,
  81422581657, 81463542050, 81503798968, 81543352363, 81582202187, 81620348392, 81657790929, 81694529751, 81730564808, 81765896052,
  81800523434, 81834446904, 81867666412, 81900181907, 81931993338, 81963100653, 81993503798, 82023202720, 82052197364, 82080487673,
  82108073591, 82134955059, 82161132017, 82186604404, 82211372156, 82235435209, 82258793496, 82281446948, 82303395495, 82324639063,
  82345177577, 82365010959, 82384139128, 82402562000, 82420279488, 82437291502, 82453597948, 82469198728, 82484093742, 82498282883,
  82511766042, 82524543104, 82536613948, 82547978450, 82558636478, 82568587895, 82577832558, 82586370315, 82594201007, 82601324467,
  82607740541, 82613449090, 82618449990, 82622743131, 82626328413, 82629205750, 82631375066, 82632836297, 82633589391, 82633634306,
  82632971012, 82631599489, 82629519728, 82626731730, 82623235505, 82619031075, 82614118471, 82608497732, 82602168908, 82595132058,
  82587387249, 82578934558, 82569774069, 82559905876, 82549330081, 82538046796, 82526056139, 82513358236, 82499953220, 82485841233,
  82471022422, 82455496943, 82439264957, 82422326632, 82404682143, 82386331671, 82367275403, 82347513532, 82327046256, 82305873781,
  82283996316, 82261414077, 82238127284, 82214136163, 82189440943, 82164041862, 82137939159, 82111133077, 82083623864, 82055411772,
  82026497056, 81996879976, 81966560794, 81935539776, 81903817192, 81871393313, 81838268415, 81804442775, 81769916674, 81734690395,
  81698764222, 81662138442, 81624813343, 81586789216, 81548066353, 81508645047, 81468525593, 81427708286, 81386193422, 81343981298,
  81301072213, 81257466464, 81213164350, 81168166169, 81122472220, 81076082800, 81028998207, 80981218738, 80932744689, 80883576358,
  80833714048, 80783158060, 80731908694, 80679966246, 80627331011, 80574003282, 80519983349, 80465271498, 80409868016, 80353773187,
  80296987291, 80239510604, 80181343399, 80122485943, 80062938501, 80002701332, 79941774691, 79880158828, 79817853988, 79754860412,
  79691178334, 79626807983, 79561749582, 79496003348, 79429569494, 79362448227, 79294639747, 79226144245, 79156961907, 79087092910,
  79016537424, 78945295611, 78873367623, 78800753606, 78727453694, 78653468014, 78578796683, 78503439808, 78427397486, 78350669804,
  78273256839, 78195158655, 78116375306, 78036906834, 77956753267, 77875914623, 77794390904, 77712182102, 77629288192, 77545709137,
  77461444883, 77376495362, 77290860490, 77204540167, 77117534276, 77029842681, 76941465230, 76852401750, 76762652050, 76672215919,
  76581093125, 76489283414, 76396786509, 76303602110, 76209729893, 76115169507, 76019920575, 75923982693, 75827355426, 75730038309,
  75632030846, 75533332507, 75433942726, 75333860900, 75233086387, 75131618502, 75029456516, 74926599653, 74823047086, 74718797934,
  74613851257, 74508206051, 74401861242, 74294815680, 74187068130, 74078617261, 73969461631, 73859599667, 73749033242, 73637764575,
  73525796031, 73413129402, 73299766461, 73185708932, 73070958545, 72955517008, 72839386007, 72722567208, 72605062230, 72486872696,
  72368000207, 72248446345, 72128212670, 72007300693, 71885711878, 71763447721, 71640509752, 71516899371, 71392617927, 71267666860,
  71142047561, 71015761427, 70888809975, 70761194503, 70632916257, 70503976492, 70374376499, 70244117488, 70113200649, 69981627149,
  69849398135, 69716514731, 69582978070, 69448789264, 69313949371, 69178459427, 69042320479, 68905533551, 68768099707, 68630019926,
  68491295069, 68351926039, 68211913716, 68071259513, 67929963801, 67788027426, 67645451210, 67502235951, 67358382427, 67213891390,
  67068763569, 66922999671, 66776600344, 66629566247, 66481898015, 66333596260, 66184661569, 66035094505, 65884895569, 65734065276,
  65582604115, 65430512549, 65277791018, 65124439897, 64970459574, 64815850412, 64660612746, 64504746887, 64348253117, 64191131693,
  64033382845, 63875006733, 63716003533, 63556373391, 63396116425, 63235232725, 63073722353, 62911585860, 62748824199, 62585437243,
  62421424924, 62256787054, 62091523414, 61925633843, 61759118056, 61591975737, 61424207098, 61255811752, 61086789276, 60917139213,
  60746861072, 60575954324, 60404418404, 60232252812, 60059456908, 59886030013, 59711971408, 59537280443, 59361956317, 59185998190,
  59009405288, 58832176684, 58654311747, 58475809572, 58296669093, 58116889196, 57936468718, 57755406448, 57573701248, 57391351803,
  57208356744, 57024714650, 56840424042, 56655483517, 56469891479, 56283646271, 56096746175, 55909189610, 55720974832, 55532099721,
  55342562409, 55152360882, 54961492919, 54769956464, 54577749118, 54384868705, 54191312622, 53997078407, 53802163441, 53606564997,
  53410280271, 53213306331, 53015640111, 52817278452, 52618218073, 52418455568, 52217987409, 52016809899, 51814919338, 51612311720,
  51408982874, 51204928455, 51000143931, 50794624572, 50588365439, 50381361364, 50173606940, 49965096500, 49755824164, 49545783661,
  49334968391, 49123371394, 48910985316, 48697802368, 48483814281, 48269012250, 48053386897, 47836928118, 47619625034, 47401465865,
  47182437773, 46962526671, 46741716935, 46519991050, 46297329073, 46073706969, 45849695324, 45625353977, 45400710174, 45175669493,
  44950230132, 44724386002, 44498139529, 44271488853, 44044432093, 43816967350, 43589088315, 43360797440, 43132092765, 42902972307,
  42673434065, 42443471494, 42213077963, 41982260516, 41751026279, 41519354640, 41287238741, 41054695130, 40821716915, 40588306634,
  40354485978, 40120219171, 39885499069, 39650328164, 39414713883, 39178644021, 38942116148, 38705127796, 38467676487, 38229759701,
  37991379992, 37752534812, 37513216407, 37273422121, 37033154542, 36792410981, 36551199359, 36309506293, 36067312797, 35824626809,
  35581445446, 35337859400, 35093694368, 34849030634, 34603865182, 34358194956, 34112016859, 33865327749, 33618124441, 33370403706,
  33122156365, 32873385002, 32624086246, 32374256677, 32123892823, 31872991161, 31621541926, 31369547686, 31117004756, 30863909407,
  30610257827, 30356039689, 30101257549, 29845907439, 29589985298, 29333487014, 29076408407, 28818745230, 28560493162, 28301640883,
  28042190863, 27782138557, 27521479343, 27260208515, 26998321286, 26735900557, 26473014701, 26209482373, 25945313181, 25680486839,
  25414997841, 25148855968, 24882040126, 24614544515, 24346458245, 24077680117, 23808203943, 23538023440, 23267132163, 22995523549,
  22723190912, 22450144543, 22176360270, 21901830964, 21626549300, 21350525824, 21073734847, 20796168569, 20517837688, 20238715257,
  19958850459, 19678196423, 19396724884, 19114426824, 18831292954, 18547313766, 18262500357, 17976821802, 17690267807, 17402827818,
  17114490939, 16825268467, 16535126372, 16244052782, 15952035492, 15659096226, 15365205815, 15070298858, 14774415883, 14477530397,
  14179605263, 13880666318, 13580653377, 13279601840, 12977437285, 12674180886, 12369803823, 12064285241, 11757609199, 11449751389,
  11140686298, 10830394990, 10518853790, 10206038155, 9891924315, 9576479909, 9259700848, 8941531744, 8621940707, 8300894113,
  7978356156, 7654288564, 7328651472, 7001401232, 6672492316, 6341875272, 6009508528, 5675320081, 5339247973, 5001224998,
  4661177428, 4319024339, 3974677029, 3628036611, 3278997134, 2927427027, 2573184727, 2216107364, 1856004330, 1492651671,
  1125775579, 755040693, 380019385, 0]

private def c170_m0 : List Nat :=
[0, 299231102, 597859165, 895884140, 1193305978, 1490124629, 1786340044, 2081952175, 2376960972, 2671366388,
  2965168373, 3258366879, 3550961858, 3842953261, 4134341041, 4425125149, 4715305538, 5004882159, 5293854966, 5582223910,
  5869988945, 6157150023, 6443707097, 6729660120, 7015009045, 7299753825, 7583894414, 7867430765, 8150362831, 8432690567,
  8714413926, 8995532862, 9276047330, 9555957283, 9835262676, 10113963464, 10392059601, 10669551042, 10946437741, 11222719654,
  11498396736, 11773468942, 12047936228, 12321798549, 12595055861, 12867708119, 13139755280, 13411197299, 13682034133, 13952265739,
  14221892073, 14490913091, 14759328751, 15027139009, 15294343823, 15560943149, 15826936946, 16092325170, 16357107780, 16621284733,
  16884855987, 17147821501, 17410181233, 17671935141, 17933083184, 18193625321, 18453561510, 18712891711, 18971615883, 19229733986,
  19487245979, 19744151822, 20000451475, 20256144898, 20511232051, 20765712895, 21019587390, 21272855497, 21525517177, 21777572391,
  22029021100, 22279863266, 22530098851, 22779727816, 23028750123, 23277165735, 23524974614, 23772176722, 24018772022, 24264760477,
  24510142049, 24754916702, 24999084400, 25242645106, 25485598784, 25727945398, 25969684912, 26210817290, 26451342496, 26691260496,
  26930571254, 27169274735, 27407370905, 27644859729, 27881741172, 28118015200, 28353681779, 28588740875, 28823192455, 29057036485,
  29290272931, 29522901761, 29754922941, 29986336439, 30217142222, 30447340257, 30676930512, 30905912955, 31134287554, 31362054278,
  31589213094, 31815763971, 32041706878, 32267041784, 32491768657, 32715887467, 32939398183, 33162300775, 33384595212, 33606281464,
  33827359501, 34047829293, 34267690810, 34486944022, 34705588900, 34923625414, 35141053535, 35357873233, 35574084480, 35789687247,
  36004681504, 36219067223, 36432844375, 36646012932, 36858572865, 37070524145, 37281866744, 37492600634, 37702725787, 37912242174,
  38121149768, 38329448540, 38537138463, 38744219509, 38950691650, 39156554858, 39361809106, 39566454366, 39770490611, 39973917813,
  40176735945, 40378944980, 40580544891, 40781535651, 40981917233, 41181689610, 41380852755, 41579406642, 41777351244, 41974686535,
  42171412488, 42367529078, 42563036278, 42757934062, 42952222404, 43145901278, 43338970659, 43531430522, 43723280841, 43914521590,
  44105152745, 44295174281, 44484586172, 44673388395, 44861580924, 45049163736, 45236136806, 45422500110, 45608253624, 45793397325,
  45977931189, 46161855193, 46345169314, 46527873529, 46709967815, 46891452149, 47072326510, 47252590875, 47432245222, 47611289529,
  47789723776, 47967547940, 48144762001, 48321365938, 48497359731, 48672743359, 48847516802, 49021680040, 49195233054, 49368175824,
  49540508332, 49712230558, 49883342484, 50053844092, 50223735364, 50393016282, 50561686828, 50729746985, 50897196737, 51064036066,
  51230264957, 51395883393, 51560891359, 51725288839, 51889075818, 52052252281, 52214818213, 52376773600, 52538118428, 52698852684,
  52858976354, 53018489425, 53177391884, 53335683718, 53493364916, 53650435465, 53806895354, 53962744572, 54117983108, 54272610951,
  54426628090, 54580034516, 54732830219, 54885015189, 55036589417, 55187552895, 55337905614, 55487647565, 55636778740, 55785299132,
  55933208733, 56080507536, 56227195534, 56373272721, 56518739090, 56663594635, 56807839350, 56951473229, 57094496267, 57236908459,
  57378709800, 57519900286, 57660479911, 57800448672, 57939806565, 58078553585, 58216689729, 58354214994, 58491129376, 58627432872,
  58763125479, 58898207194, 59032678014, 59166537936, 59299786958, 59432425078, 59564452293, 59695868601, 59826673999, 59956868486,
  60086452059, 60215424716, 60343786454, 60471537272, 60598677167, 60725206137, 60851124179, 60976431291, 61101127470, 61225212713,
  61348687017, 61471550379, 61593802796, 61715444264, 61836474780, 61956894339, 62076702936, 62195900567, 62314487227, 62432462910,
  62549827610, 62666581320, 62782724034, 62898255744, 63013176441, 63127486117, 63241184762, 63354272366, 63466748918, 63578614406,
  63689868818, 63800512142, 63910544364, 64019965471, 64128775449, 64236974284, 64344561962, 64451538468, 64557903788, 64663657907,
  64768800810, 64873332482, 64977252909, 65080562076, 65183259969, 65285346573, 65386821874, 65487685858, 65587938511, 65687579819,
  65786609770, 65885028351, 65982835549, 66080031353, 66176615751, 66272588732, 66367950285, 66462700401, 66556839070, 66650366283,
  66743282031, 66835586307, 66927279104, 67018360416, 67108830237, 67198688562, 67287935386, 67376570706, 67464594519, 67552006823,
  67638807616, 67724996898, 67810574669, 67895540931, 67979895685, 68063638933, 68146770679, 68229290928, 68311199684, 68392496954,
  68473182744, 68553257062, 68632719917, 68711571318, 68789811275, 68867439799, 68944456903, 69020862599, 69096656901, 69171839824,
  69246411383, 69320371594, 69393720474, 69466458041, 69538584315, 69610099314, 69681003059, 69751295572, 69820976874, 69890046988,
  69958505938, 70026353749, 70093590445, 70160216052, 70226230597, 70291634107, 70356426610, 70420608135, 70484178711, 70547138368,
  70609487137, 70671225050, 70732352138, 70792868434, 70852773971, 70912068783, 70970752904, 71028826369, 71086289214, 71143141474,
  71199383185, 71255014384, 71310035107, 71364445392, 71418245277, 71471434800, 71524013998, 71575982910, 71627341574, 71678090029,
  71728228313, 71777756465, 71826674524, 71874982528, 71922680516, 71969768526, 72016246597, 72062114766, 72107373072, 72152021552,
  72196060243, 72239489182, 72282308405, 72324517949, 72366117848, 72407108137, 72447488850, 72487260020, 72526421679, 72564973860,
  72602916592, 72640249906, 72676973830, 72713088392, 72748593617, 72783489531, 72817776158, 72851453520, 72884521638, 72916980531,
  72948830217, 72980070711, 73010702028, 73040724180, 73070137177, 73098941027, 73127135735, 73154721306, 73181697740, 73208065036,
  73233823190, 73258972195, 73283512042, 73307442717, 73330764205, 73353476487, 73375579541, 73397073340, 73417957855, 73438233052,
  73457898893, 73476955336, 73495402335, 73513239838, 73530467790, 73547086130, 73563094791, 73578493701, 73593282782, 73607461950,
  73621031115, 73633990178, 73646339035, 73658077574, 73669205673, 73679723203, 73689630024, 73698926006, 73707611028, 73715684981,
  73723147767, 73729999296, 73736239488, 73741868270, 73746885578, 73751291355, 73755085552, 73758268127, 73760839047, 73762798285,
  73764145822, 73764881645, 73765005748, 73764518133, 73763418806, 73761707781, 73759385079, 73756450725, 73752904751, 73748747194,
  73743978097, 73738597509, 73732605485, 73726002086, 73718787376, 73710961426, 73702524310, 73693476108, 73683816903, 73673546783,
  73662665841, 73651174172, 73639071876, 73626359057, 73613035822, 73599102282, 73584558552, 73569404748, 73553640992, 73537267408,
  73520284122, 73502691263, 73484488962, 73465677357, 73446256584, 73426226781, 73405588089, 73384340651, 73362484611, 73340020115,
  73316947311, 73293266348, 73268977376, 73244080547, 73218576012, 73192463926, 73165744441, 73138417713, 73110483896, 73081943146,
  73052795617, 73023041465, 72992680846, 72961713914, 72930140824, 72897961730, 72865176785, 72831786141, 72797789951, 72763188365,
  72727981532, 72692169601, 72655752718, 72618731027, 72581104672, 72542873793, 72504038530, 72464599023, 72424555414, 72383907843,
  72342656448, 72300801362, 72258342715, 72215280634, 72171615241, 72127346656, 72082474996, 72037000375, 71990922901, 71944242679,
  71896959807, 71849074379, 71800586484, 71751496206, 71701803622, 71651508805, 71600611820, 71549112729, 71497011585, 71444308436,
  71391003323, 71337096280, 71282587336, 71227476513, 71171763826, 71115449281, 71058532877, 71001014603, 70942894441, 70884172365,
  70824848338, 70764922315, 70704394241, 70643264051, 70581531671, 70519197016, 70456259990, 70392720487, 70328578390, 70263833570,
  70198485886, 70132535185, 70065981300, 69998824052, 69931063249, 69862698685, 69793730139, 69724157375, 69653980144, 69583198179,
  69511811199, 69439818904, 69367220979, 69294017090, 69220206885, 69145789993, 69070766024, 68995134566, 68918895188, 68842047436,
  68764590834, 68686524882, 68607849056, 68528562805, 68448665552, 68368156692, 68287035591, 68205301585, 68122953977, 68039992038,
  67956415002, 67872222067, 67787412392, 67701985093, 67615939243, 67529273867, 67441987940, 67354080384, 67265550061, 67176395771,
  67086616245, 66996210138, 66905176020, 66813512366, 66721217543, 66628289785, 66534730534, 66440541214, 66345723592, 66250279584,
  66154210540, 66057517792, 65960202628, 65862266342, 65763710210, 65664535490, 65564743420, 65464335195, 65363312017, 65261675069,
  65159425516, 65056564503, 64953093132, 64849012458, 64744323571, 64639027597, 64533125534, 64426618335, 64319507043, 64211792655,
  64103476177, 63994558737, 63885041245, 63774924565, 63664209569, 63552897169, 63440988200, 63328483476, 63215383793, 63101689928,
  62987402637, 62872522688, 62757050830, 62640987760, 62524334157, 62407090711, 62289258091, 62170837010, 62051828098, 61932231868,
  61812048878, 61691279666, 61569925300, 61447985816, 61325461722, 61202353506, 61078661635, 60954386554, 60829528688, 60704088441,
  60578066195, 60451462275, 60324277021, 60196510750, 60068163757, 59939236316, 59809728677, 59679641032, 59548973587, 59417726525,
  59285900006, 59153494167, 59020509083, 58886944843, 58752801513, 58618079135, 58482777726, 58346897278, 58210437759, 58073399111,
  57935781209, 57797583946, 57658807186, 57519450768, 57379514504, 57238998179, 57097902067, 56956226843, 56813972110, 56671137530,
  56527722650, 56383726984, 56239150109, 56093991479, 55948250517, 55801927174, 55655020807, 55507530739, 55359456260, 55210796627,
  55061551062, 54911718753, 54761298953, 54610290778, 54458693305, 54306505576, 54153726699, 54000355637, 53846391312, 53691832717,
  53536678691, 53380928370, 53224580619, 53067634144, 52910087604, 52751939613, 52593188736, 52433833612, 52273872707, 52113304434,
  51952127155, 51790339176, 51627938880, 51464924459, 51301294047, 51137045715, 50972177676, 50806687979, 50640574302, 50473834574,
  50306466580, 50138467901, 49969836282, 49800569130, 49630664073, 49460118317, 49288929208, 49117093938, 48944609593, 48771473183,
  48597681592, 48423231572, 48248119783, 48072342766, 47895896937, 47718778594, 47540983866, 47362508881, 47183349463, 47003501274,
  46822959804, 46641720358, 46459778045, 46277127766, 46093764197, 45909681776, 45724874684, 45539336892, 45353061982, 45166043210,
  44978273476, 44789745287, 44600450720, 44410381376, 44219528323, 44027882059, 43835432365, 43642168247, 43448077819, 43253148144,
  43057365044, 42860712812, 42663173862, 42464728196, 42265351747, 42065587497, 41865433706, 41664950213, 41464164264, 41262981437,
  41061399930, 40859413654, 40657025035, 40454232213, 40251033307, 40047426418, 39843405237, 39638972216, 39434125395, 39228862791,
  39023182403, 38817077686, 38610542009, 38403582416, 38196206033, 37988392248, 37780134203, 37571448446, 37362328085, 37152775658,
  36942812856, 36732403903, 36521541655, 36310228604, 36098472177, 35886260169, 35673590150, 35460459652, 35246866197, 35032807265,
  34818285410, 34603298084, 34387837533, 34171901101, 33955491376, 33738605669, 33521251901, 33303416689, 33085081047, 32866252913,
  32646929404, 32427201212, 32206894034, 31986088154, 31764780556, 31542968184, 31320647941, 31097816685, 30874471231, 30650608350,
  30426218863, 30201305354, 29975864452, 29749892737, 29523386737, 29296342929, 29068751548, 28840615162, 28611930086, 28382692591,
  28152898865, 27922538581, 27691614295, 27460122039, 27228057752, 26995417322, 26762196569, 26528391246, 26293997032, 26059002607,
  25823410441, 25587215989, 25350414629, 25113001655, 24874972280, 24636409405, 24397381403, 24157706929, 23917395591, 23676427103,
  23434795959, 23192511940, 22949553952, 22705916195, 22461687779, 22216767505, 21971149185, 21724826536, 21477793113, 21230042353,
  20981567570, 20732379055, 20482452636, 20231781184, 19980357374, 19728191752, 19475258629, 19221550205, 18967077178, 18711812601,
  18455805657, 18199009475, 17941395790, 17682955584, 17423679568, 17163558234, 16902602679, 16640781978, 16378085837, 16114503702,
  15850024677, 15584660059, 15318375818, 15051160082, 14783000646, 14513919234, 14243886677, 13972837574, 13700812453, 13427784821,
  13153717541, 12878636450, 12602481363, 12325287680, 12046980979, 11767582434, 11487063225, 11205402497, 10922584309, 10638584353,
  10353377116, 10066943662, 9779260316, 9490302535, 9200046549, 8908459997, 8615538790, 8321227540, 8025494357, 7728305617,
  7429625514, 7129415776, 6827636538, 6524244152, 6219193090, 5912433900, 5603925010, 5293594417, 4981380163, 4667215042,
  4351025326, 4032730091, 3712240635, 3389458071, 3064276448, 2736564195, 2406179749, 2072960240, 1736715060, 1397220255,
  1054202017, 707324985, 356161531, 0]

private def c170_out : List Nat :=
[0, 298483202, 596364247, 893643093, 1190319698, 1486394019, 1781866014, 2076735640, 2371002856, 2664667620,
  2957729889, 3250189622, 3542046778, 3833301315, 4123953191, 4414002365, 4703448796, 4992292442, 5280533262, 5568171216,
  5855206263, 6141638361, 6427467471, 6712693551, 6997316562, 7281336462, 7564753212, 7847566771, 8129777100, 8411384158,
  8692387906, 8972788304, 9252585313, 9531778892, 9810369003, 10088355606, 10365738662, 10642518132, 10918693977, 11194266159,
  11469234638, 11743599376, 12017360335, 12290517476, 12563070761, 12835020152, 13106365610, 13377107098, 13647244579, 13916778014,
  14185707366, 14454032598, 14721753672, 14988870551, 15255383199, 15521291578, 15786595652, 16051295384, 16315390737, 16578881675,
  16841768162, 17104050162, 17365727639, 17626800557, 17887268880, 18147132573, 18406391601, 18665045928, 18923095519, 19180540339,
  19437380353, 19693615527, 19949245826, 20204271215, 20458691661, 20712507129, 20965717585, 21218322996, 21470323328, 21721718547,
  21972508620, 22222693514, 22472273195, 22721247631, 22969616789, 23217380637, 23464539142, 23711092272, 23957039994, 24202382277,
  24447119089, 24691250398, 24934776173, 25177696382, 25420010994, 25661719979, 25902823305, 26143320942, 26383212859, 26622499026,
  26861179412, 27099253988, 27336722723, 27573585588, 27809842554, 28045493591, 28280538669, 28514977760, 28748810834, 28982037863,
  29214658819, 29446673672, 29678082395, 29908884959, 30139081336, 30368671499, 30597655419, 30826033069, 31053804422, 31280969451,
  31507528128, 31733480426, 31958826319, 32183565780, 32407698782, 32631225299, 32854145304, 33076458771, 33298165675, 33519265989,
  33739759687, 33959646744, 34178927135, 34397600833, 34615667814, 34833128052, 35049981522, 35266228199, 35481868058, 35696901074,
  35911327222, 36125146477, 36338358815, 36550964211, 36762962641, 36974354080, 37185138504, 37395315888, 37604886208, 37813849440,
  38022205559, 38229954542, 38437096364, 38643631001, 38849558430, 39054878626, 39259591566, 39463697226, 39667195582, 39870086610,
  40072370287, 40274046589, 40475115492, 40675576974, 40875431010, 41074677578, 41273316654, 41471348215, 41668772239, 41865588702,
  42061797581, 42257398853, 42452392496, 42646778487, 42840556803, 43033727422, 43226290322, 43418245480, 43609592874, 43800332483,
  43990464284, 44179988255, 44368904375, 44557212623, 44744912977, 44932005415, 45118489917, 45304366462, 45489635028, 45674295595,
  45858348143, 46041792651, 46224629099, 46406857467, 46588477736, 46769489885, 46949893895, 47129689747, 47308877422, 47487456900,
  47665428163, 47842791193, 48019545971, 48195692479, 48371230699, 48546160613, 48720482204, 48894195455, 49067300349, 49239796869,
  49411684998, 49582964720, 49753636019, 49923698879, 50093153285, 50261999221, 50430236672, 50597865623, 50764886060, 50931297969,
  51097101335, 51262296145, 51426882385, 51590860041, 51754229101, 51916989552, 52079141382, 52240684578, 52401619129, 52561945023,
  52721662248, 52880770794, 53039270649, 53197161804, 53354444248, 53511117971, 53667182963, 53822639215, 53977486718, 54131725463,
  54285355442, 54438376646, 54590789067, 54742592698, 54893787531, 55044373559, 55194350775, 55343719173, 55492478746, 55640629488,
  55788171393, 55935104456, 56081428671, 56227144033, 56372250537, 56516748179, 56660636954, 56803916858, 56946587887, 57088650038,
  57230103306, 57370947689, 57511183183, 57650809786, 57789827494, 57928236305, 58066036217, 58203227227, 58339809334, 58475782535,
  58611146828, 58745902212, 58880048684, 59013586244, 59146514890, 59278834620, 59410545433, 59541647328, 59672140303, 59802024357,
  59931299489, 60059965698, 60188022982, 60315471340, 60442310771, 60568541272, 60694162843, 60819175481, 60943579185, 61067373953,
  61190559782, 61313136670, 61435104614, 61556463611, 61677213658, 61797354752, 61916886888, 62035810063, 62154124272, 62271829509,
  62388925769, 62505413046, 62621291334, 62736560625, 62851220912, 62965272186, 63078714438, 63191547658, 63303771835, 63415386959,
  63526393017, 63636789997, 63746577886, 63855756671, 63964326338, 64072286874, 64179638264, 64286380494, 64392513550, 64498037417,
  64602952080, 64707257524, 64810953735, 64914040699, 65016518400, 65118386825, 65219645959, 65320295788, 65420336298, 65519767476,
  65618589309, 65716801783, 65814404886, 65911398606, 66007782931, 66103557850, 66198723352, 66293279427, 66387226065, 66480563257,
  66573290994, 66665409268, 66756918072, 66847817399, 66938107243, 67027787598, 67116858460, 67205319824, 67293171687, 67380414047,
  67467046901, 67553070248, 67638484088, 67723288421, 67807483249, 67891068573, 67974044397, 68056410724, 68138167558, 68219314904,
  68299852769, 68379781159, 68459100083, 68537809548, 68615909565, 68693400143, 68770281294, 68846553029, 68922215361, 68997268304,
  69071711873, 69145546082, 69218770948, 69291386487, 69363392718, 69434789659, 69505577329, 69575755748, 69645324937, 69714284918,
  69782635714, 69850377347, 69917509842, 69984033223, 70049947515, 70115252744, 70179948937, 70244036122, 70307514326, 70370383578,
  70432643908, 70494295345, 70555337920, 70615771665, 70675596611, 70734812790, 70793420235, 70851418980, 70908809058, 70965590503,
  71021763350, 71077327634, 71132283390, 71186630654, 71240369462, 71293499850, 71346021855, 71397935513, 71449240860, 71499937934,
  71550026771, 71599507408, 71648379883, 71696644232, 71744300491, 71791348698, 71837788889, 71883621100, 71928845367, 71973461725,
  72017470210, 72060870857, 72103663700, 72145848773, 72187426109, 72228395741, 72268757700, 72308512018, 72347658726, 72386197852,
  72424129426, 72461453475, 72498170025, 72534279102, 72569780730, 72604674932, 72638961729, 72672641142, 72705713189, 72738177888,
  72770035253, 72801285299, 72831928037, 72861963477, 72891391627, 72920212492, 72948426076, 72976032380, 73003031404, 73029423143,
  73055207591, 73080384738, 73104954573, 73128917081, 73152272243, 73175020038, 73197160441, 73218693423, 73239618952, 73259936992,
  73279647503, 73298750440, 73317245754, 73335133392, 73352413295, 73369085399, 73385149636, 73400605931, 73415454203, 73429694366,
  73443326326, 73456349983, 73468765230, 73480571951, 73491770023, 73502359313, 73512339679, 73521710989, 73530473119, 73538625956,
  73546169400, 73553103359, 73559427749, 73565142494, 73570247527, 73574742789, 73578628227, 73581903798, 73584569464, 73586625196,
  73588070971, 73588906773, 73589132594, 73588748431, 73587754289, 73586150178, 73583936115, 73581112122, 73577678228, 73573634467,
  73568980879, 73563717509, 73557844409, 73551361636, 73544269252, 73536567323, 73528255921, 73519335122, 73509805005, 73499665656,
  73488917162, 73477559617, 73465593116, 73453017760, 73439833653, 73426040902, 73411639617, 73396629913, 73381011907, 73364785719,
  73347951472, 73330509291, 73312459304, 73293801644, 73274536444, 73254663839, 73234183965, 73213096962, 73191402970, 73169102132,
  73146194592, 73122680494, 73098559986, 73073833215, 73048500329, 73022561477, 72996016810, 72968866479, 72941110634, 72912749427,
  72883783009, 72854211531, 72824035145, 72793254002, 72761868253, 72729878048, 72697283536, 72664084865, 72630282184, 72595875639,
  72560865376, 72525251539, 72489034270, 72452213710, 72414789997, 72376763269, 72338133661, 72298901309, 72259066352, 72218628926,
  72177589164, 72135947195, 72093703146, 72050857139, 72007409293, 71963359723, 71918708542, 71873455860, 71827601782, 71781146407,
  71734089831, 71686432143, 71638173428, 71589313765, 71539853229, 71489791887, 71439129802, 71387867030, 71336003621, 71283539618,
  71230475059, 71176809973, 71122544386, 71067678316, 71012211773, 70956144759, 70899477269, 70842209288, 70784340795, 70725871758,
  70666802137, 70607131883, 70546860937, 70485989230, 70424516683, 70362443208, 70299768704, 70236493062, 70172616160, 70108137866,
  70043058034, 69977376507, 69911093114, 69844207673, 69776719986, 69708629844, 69639937022, 69570641281, 69500742366, 69430240007,
  69359133919, 69287423798, 69215109325, 69142190162, 69068665953, 68994536322, 68919800875, 68844459197, 68768510853, 68691955385,
  68614792313, 68537021132, 68458641315, 68379652306, 68300053525, 68219844363, 68139024182, 68057592313, 67975548056, 67892890678,
  67809619409, 67725733444, 67641231936, 67556113998, 67470378699, 67384025060, 67297052053, 67209458595, 67121243545, 67032405698,
  66942943782, 66852856447, 66762142260, 66670799692, 66578827106, 66486222732, 66392988006, 66299124344, 66204633507, 66109517404,
  66013777380, 65917414759, 65820430822, 65722826857, 65624604134, 65525763905, 65426307401, 65326235811, 65225550330, 65124252135,
  65022342385, 64919822219, 64816692732, 64712954974, 64608610028, 64503659015, 64398102927, 64291942710, 64185179401, 64077813992,
  63969847483, 63861280996, 63752115436, 63642351660, 63531990535, 63421032967, 63309479785, 63197331798, 63084589796, 62971254550,
  62857326812, 62742807344, 62627696888, 62511996138, 62395705766, 62278826457, 62161358875, 62043303727, 61924661637, 61805433115,
  61685618713, 61565218963, 61444234928, 61322666639, 61200514600, 61077779293, 60954461180, 60830560701, 60706078276, 60581014304,
  60455369162, 60329143171, 60202336665, 60074949957, 59946983337, 59818437074, 59689311413, 59559606542, 59429322662, 59298459952,
  59167018566, 59034998637, 58902400236, 58769223447, 58635468332, 58501134927, 58366223246, 58230733276, 58094664981, 57958018298,
  57820793099, 57682989271, 57544606674, 57405645143, 57266104486, 57125984484, 56985285406, 56844007923, 56702151634, 56559716197,
  56416701154, 56273106016, 56128930356, 55984173623, 55838835237, 55692915145, 55546412699, 55399327218, 55251657989, 55103404265,
  54954565264, 54805140171, 54655128234, 54504528565, 54353340238, 54201562291, 54049193828, 53896233808, 53742681150, 53588534843,
  53433793723, 53278456922, 53122523301, 52965991562, 52808860361, 52651128308, 52492793965, 52333855968, 52174312779, 52014162808,
  51853404412, 51692035895, 51530055636, 51367461824, 51204252589, 51040426000, 50875980265, 50710913431, 50545223172, 50378907414,
  50211963939, 50044390324, 49876184312, 49707343305, 49537864930, 49367746388, 49196985022, 49025578022, 48853522471, 48680815375,
  48507453615, 48333433940, 48158753008, 47983407356, 47807393397, 47630707426, 47453345569, 47275303952, 47096578396, 46917164559,
  46737057929, 46556253808, 46374747301, 46192533307, 46009606499, 45825961313, 45641591927, 45456492309, 45270656038, 45084076367,
  44896746193, 44708658022, 44519803927, 44330175507, 44139763827, 43948559383, 43756551951, 43563730537, 43370083252, 43175597156,
  42980258067, 42784050277, 42586956198, 42388955828, 42190025099, 41990706569, 41790998498, 41590960725, 41390620495, 41189883388,
  40988747601, 40787207045, 40585264146, 40382917043, 40180163857, 39977002687, 39773427226, 39569439925, 39365038824, 39160221940,
  38954987272, 38749328275, 38543238318, 38336724445, 38129793782, 37922425717, 37714613392, 37506373355, 37297698713, 37088592006,
  36879074924, 36669111691, 36458695163, 36247827831, 36036517124, 35824750836, 35612526537, 35399841758, 35186694022, 34973080810,
  34759004675, 34544463069, 34329448238, 34113957526, 33897993521, 33681553534, 33464645486, 33247255994, 33029366071, 32810983657,
  32592105868, 32372823396, 32152961938, 31932601777, 31711739899, 31490373247, 31268498724, 31046113188, 30823213454, 30599796292,
  30375852525, 30151384736, 29926389554, 29700863558, 29474803278, 29248205190, 29021059529, 28793368863, 28565129507, 28336337732,
  28106989726, 27877075162, 27646596596, 27415550059, 27183931492, 26951736782, 26718961749, 26485602146, 26251653651, 26017104946,
  25781958499, 25546209767, 25309854126, 25072886871, 24835303216, 24597186061, 24358603779, 24119375025, 23879509406, 23638986638,
  23397801214, 23155962915, 22913450647, 22670258610, 22426475914, 22182001360, 21936828760, 21690951830, 21444364127, 21197059086,
  20949030023, 20700287227, 20450806528, 20200580796, 19949602706, 19697882804, 19445395400, 19192132695, 18938105388, 18683286531,
  18427725306, 18171374844, 17914206878, 17656212392, 17397382096, 17137706482, 16877196647, 16615821666, 16353571245, 16090434829,
  15826401524, 15561482626, 15295644105, 15028874089, 14761160373, 14492524681, 14222937844, 13952334461, 13680755060, 13408173147,
  13134551587, 12859916215, 12584206848, 12307458885, 12029597904, 11750645079, 11470571589, 11189356581, 10906984113, 10623429877,
  10338668360, 10052680626, 9765443000, 9476930939, 9187120673, 8895979841, 8603504354, 8309638824, 8014351361, 7717608341,
  7419373958, 7119609940, 6818276422, 6515329756, 6210724414, 5904410944, 5596347774, 5286462901, 4974694367, 4660974965,
  4345230969, 4027381453, 3707337716, 3385000872, 3060264969, 2732998435, 2403059709, 2070285920, 1734486460, 1395437375,
  1052864857, 706433545, 355715811, 0]

private def c171_out : List Nat :=
[0, 294410112, 588223939, 881441465, 1174062673, 1466087548, 1757516073, 2048348231, 2338584007, 2628223385,
  2917266348, 3205712880, 3493562965, 3780816588, 4067473732, 4353534381, 4638998519, 4923866131, 5208137200, 5491811711,
  5774889647, 6057370993, 6339255734, 6620543853, 6901235335, 7181330164, 7460828325, 7739729802, 8018034579, 8295742641,
  8572853972, 8849368557, 9125286381, 9400607428, 9675331683, 9949459130, 10222989755, 10495923542, 10768260476, 11040000542,
  11311143725, 11581690009, 11851639380, 12120991823, 12389747323, 12657905865, 12925467434, 13192432016, 13458799595, 13724570158,
  13989743689, 14254320174, 14518299599, 14781681949, 15044467209, 15306655366, 15568246405, 15829240312, 16089637072, 16349436672,
  16608639097, 16867244334, 17125252368, 17382663186, 17639476774, 17895693118, 18151312205, 18406334021, 18660758552, 18914585785,
  19167815706, 19420448302, 19672483560, 19923921467, 20174762009, 20425005174, 20674650948, 20923699319, 21172150274, 21420003799,
  21667259883, 21913918512, 22159979674, 22405443357, 22650309548, 22894578235, 23138249405, 23381323047, 23623799148, 23865677696,
  24106958680, 24347642087, 24587727906, 24827216125, 25066106732, 25304399716, 25542095065, 25779192768, 26015692813, 26251595189,
  26486899885, 26721606890, 26955716193, 27189227783, 27422141649, 27654457781, 27886176167, 28117296797, 28347819660, 28577744746,
  28807072044, 29035801544, 29263933235, 29491467107, 29718403150, 29944741354, 30170481709, 30395624204, 30620168830, 30844115577,
  31067464434, 31290215392, 31512368441, 31733923572, 31954880775, 32175240039, 32395001356, 32614164715, 32832730108, 33050697524,
  33268066954, 33484838388, 33701011817, 33916587231, 34131564621, 34345943977, 34559725290, 34772908550, 34985493747, 35197480872,
  35408869915, 35619660867, 35829853718, 36039448458, 36248445077, 36456843566, 36664643914, 36871846112, 37078450151, 37284456020,
  37489863709, 37694673209, 37898884509, 38102497600, 38305512471, 38507929112, 38709747514, 38910967666, 39111589558, 39311613180,
  39511038522, 39709865574, 39908094325, 40105724765, 40302756885, 40499190673, 40695026120, 40890263216, 41084901950, 41278942312,
  41472384292, 41665227880, 41857473066, 42049119840, 42240168191, 42430618110, 42620469586, 42809722610, 42998377171, 43186433260,
  43373890867, 43560749982, 43747010595, 43932672697, 44117736278, 44302201328, 44486067838, 44669335799, 44852005201, 45034076035,
  45215548292, 45396421963, 45576697039, 45756373510, 45935451369, 46113930606, 46291811213, 46469093182, 46645776504, 46821861171,
  46997347175, 47172234508, 47346523163, 47520213131, 47693304405, 47865796978, 48037690842, 48208985991, 48379682417, 48549780114,
  48719279075, 48888179293, 49056480763, 49224183478, 49391287432, 49557792619, 49723699034, 49889006671, 50053715525, 50217825591,
  50381336864, 50544249339, 50706563012, 50868277878, 51029393933, 51189911173, 51349829595, 51509149195, 51667869969, 51825991914,
  51983515027, 52140439305, 52296764746, 52452491347, 52607619106, 52762148021, 52916078090, 53069409311, 53222141683, 53374275204,
  53525809873, 53676745690, 53827082653, 53976820762, 54125960016, 54274500416, 54422441961, 54569784651, 54716528486, 54862673467,
  55008219594, 55153166868, 55297515290, 55441264861, 55584415582, 55726967454, 55868920478, 56010274656, 56151029990, 56291186481,
  56430744131, 56569702942, 56708062915, 56845824053, 56982986358, 57119549831, 57255514475, 57390880292, 57525647285, 57659815455,
  57793384805, 57926355336, 58058727051, 58190499952, 58321674041, 58452249320, 58582225791, 58711603456, 58840382316, 58968562373,
  59096143628, 59223126083, 59349509738, 59475294595, 59600480654, 59725067915, 59849056379, 59972446045, 60095236913, 60217428982,
  60339022250, 60460016717, 60580412380, 60700209237, 60819407285, 60938006520, 61056006939, 61173408537, 61290211309, 61406415250,
  61522020352, 61637026609, 61751434013, 61865242555, 61978452225, 62091063013, 62203074908, 62314487898, 62425301972, 62535517117,
  62645133320, 62754150568, 62862568847, 62970388143, 63077608441, 63184229728, 63290251989, 63395675209, 63500499374, 63604724469,
  63708350479, 63811377389, 63913805185, 64015633853, 64116863378, 64217493745, 64317524941, 64416956952, 64515789765, 64614023367,
  64711657745, 64808692886, 64905128778, 65000965410, 65096202770, 65190840848, 65284879633, 65378319116, 65471159287, 65563400138,
  65655041661, 65746083848, 65836526692, 65926370186, 66015614325, 66104259104, 66192304518, 66279750563, 66366597236, 66452844535,
  66538492458, 66623541004, 66707990173, 66791839965, 66875090381, 66957741423, 67039793093, 67121245395, 67202098333, 67282351912,
  67362006137, 67441061014, 67519516551, 67597372755, 67674629635, 67751287201, 67827345462, 67902804429, 67977664114, 68051924529,
  68125585686, 68198647600, 68271110285, 68342973756, 68414238029, 68484903121, 68554969048, 68624435829, 68693303482, 68761572026,
  68829241481, 68896311867, 68962783206, 69028655519, 69093928828, 69158603156, 69222678526, 69286154962, 69349032488, 69411311130,
  69472990913, 69534071862, 69594554004, 69654437366, 69713721975, 69772407859, 69830495046, 69887983564, 69944873441, 70001164706,
  70056857389, 70111951518, 70166447123, 70220344233, 70273642878, 70326343088, 70378444893, 70429948322, 70480853405, 70531160171,
  70580868650, 70629978871, 70678490863, 70726404655, 70773720275, 70820437752, 70866557113, 70912078386, 70957001597, 71001326773,
  71045053940, 71088183122, 71130714344, 71172647630, 71213983002, 71254720483, 71294860093, 71334401853, 71373345781, 71411691895,
  71449440212, 71486590747, 71523143514, 71559098526, 71594455794, 71629215328, 71663377136, 71696941224, 71729907596, 71762276256,
  71794047204, 71825220438, 71855795955, 71885773749, 71915153812, 71943936133, 71972120700, 71999707496, 72026696503, 72053087699,
  72078881060, 72104076557, 72128674160, 72152673835, 72176075543, 72198879242, 72221084887, 72242692428, 72263701811, 72284112977,
  72303925863, 72323140401, 72341756518, 72359774135, 72377193168, 72394013528, 72410235118, 72425857835, 72440881570, 72455306207,
  72469131620, 72482357677, 72494984237, 72507011148, 72518438268, 72529265465, 72539492614, 72549119601, 72558146324, 72566572689,
  72574398610, 72581624009, 72588248816, 72594272967, 72599696406, 72604519086, 72608740964, 72612362006, 72615382185, 72617801479,
  72619619874, 72620837361, 72621453938, 72621469608, 72620884381, 72619698273, 72617911304, 72615523500, 72612534893, 72608945520,
  72604755424, 72599964653, 72594573259, 72588581299, 72581988835, 72574795932, 72567002660, 72558609094, 72549615310, 72540021391,
  72529827421, 72519033489, 72507639687, 72495646111, 72483052859, 72469860032, 72456067735, 72441676076, 72426685165, 72411095113,
  72394906035, 72378118051, 72360731280, 72342745843, 72324161863, 72304979464, 72285198773, 72264819918, 72243843028, 72222268233,
  72200095665, 72177325456, 72153957739, 72129992649, 72105430320, 72080270887, 72054514485, 72028161249, 72001211315, 71973664818,
  71945521894, 71916782677, 71887447301, 71857515900, 71826988606, 71795865551, 71764146867, 71731832683, 71698923127, 71665418327,
  71631318407, 71596623492, 71561333702, 71525449158, 71488969977, 71451896278, 71414228181, 71375965805, 71337109266, 71297658675,
  71257614140, 71216975766, 71175743654, 71133917901, 71091498602, 71048485849, 71004879728, 70960680322, 70915887707, 70870501955,
  70824523132, 70777951300, 70730786515, 70683028826, 70634678278, 70585734909, 70536198751, 70486069829, 70435348163, 70384033764,
  70332126640, 70279626790, 70226534207, 70172848875, 70118570771, 70063699862, 70008236109, 69952179463, 69895529866, 69838287251,
  69780451541, 69722022650, 69663000482, 69603384931, 69543175879, 69482373199, 69420976754, 69358986392, 69296401952, 69233223259,
  69169450126, 69105082354, 69040119729, 68974562025, 68908409001, 68841660401, 68774315955, 68706375377, 68637838365, 68568704600,
  68498973748, 68428645455, 68357719350, 68286195043, 68214072124, 68141350164, 68068028712, 67994107297, 67919585425, 67844462578,
  67768738214, 67692411765, 67615482638, 67537950210, 67459813831, 67381072821, 67301726467, 67221774024, 67141214713, 67060047716,
  66978272176, 66895887197, 66812891838, 66729285111, 66645065979, 66560233352, 66474786081, 66388722955, 66302042696, 66214743948,
  66126825274, 66038285143, 65949121914, 65859333819, 65768922253, 65677888595, 65586234205, 65493960784, 65401070184, 65307563693,
  65213442582, 65118708077, 65023361413, 64927403806, 64830836454, 64733660537, 64635877191, 64537487560, 64438492770, 64338893928,
  64238692123, 64137888400, 64036483758, 63934479233, 63831875895, 63728674689, 63624876512, 63520482355, 63415493161, 63309909883,
  63203733596, 63096965158, 62989605381, 62881655088, 62773115138, 62663986316, 62554269387, 62443965098, 62333074175, 62221597328,
  62109535276, 61996888719, 61883658307, 61769844672, 61655448457, 61540470286, 61424910824, 61308770655, 61192050249, 61074750119,
  60956870758, 60838413187, 60719377402, 60599763867, 60479573027, 60358805306, 60237461108, 60115540815, 59993044790, 59869973373,
  59746326850, 59622105520, 59497309660, 59371939525, 59245995349, 59119477344, 58992385664, 58864720477, 58736481927, 58607670137,
  58478285207, 58348327175, 58217796094, 58086691994, 57955014880, 57822764735, 57689941515, 57556545154, 57422575559, 57288032573,
  57152916053, 57017225831, 56880961713, 56744123479, 56606710881, 56468724158, 56330163947, 56191029822, 56051321414, 55911038239,
  55770179783, 55628745592, 55486735092, 55344147678, 55200983269, 55057241194, 54912920748, 54768021195, 54622541765, 54476481654,
  54329840024, 54182616102, 54034808978, 53886417705, 53737441300, 53587878846, 53437729282, 53286991508, 53135664492, 52983747052,
  52831238298, 52678137073, 52524442061, 52370151901, 52215265186, 52059780461, 51903696345, 51747011283, 51589723671, 51431831850,
  51273334110, 51114228814, 50954514138, 50794188198, 50633249050, 50471694888, 50309523746, 50146733288, 49983321428, 49819285937,
  49654624383, 49489334498, 49323413675, 49156859531, 48989669260, 48821840198, 48653369526, 48484254321, 48314491583, 48144078189,
  47973010883, 47801286318, 47628901029, 47455851426, 47282133803, 47107744285, 46932678996, 46756933760, 46580504237, 46403385917,
  46225574106, 46047063915, 45867850250, 45687927790, 45507290981, 45325934012, 45143850861, 44961035122, 44777480064, 44593178602,
  44408123260, 44222306135, 44035718849, 43848352497, 43660197605, 43471243985, 43281480681, 43090895849, 42899476599, 42707208808,
  42514076832, 42320063159, 42125147879, 41929307035, 41733080122, 41536465408, 41339461153, 41142127196, 40944490783, 40746457493,
  40548025522, 40349188783, 40149949700, 39950306414, 39750257044, 39549799691, 39348928047, 39147644563, 38945947278, 38743834211,
  38541303359, 38338348178, 38134962038, 37931151981, 37726925134, 37522260886, 37317152378, 37111616157, 36905645332, 36699242442,
  36492429176, 36285169759, 36077457047, 35869293532, 35660686641, 35451624169, 35242103686, 35032122724, 34821678805, 34610769409,
  34399397091, 34187559301, 33975248286, 33762461390, 33549201201, 33335465030, 33121260798, 32906575122, 32691389016, 32475710418,
  32259536445, 32042957789, 31825800148, 31608143804, 31389985742, 31171322907, 30952152200, 30732470480, 30512274562, 30291561217,
  30070321266, 29848557294, 29626265929, 29403443750, 29180087286, 28956193015, 28731751170, 28506764321, 28281228782, 28055140823,
  27828496633, 27601285886, 27373511136, 27145168416, 26916253665, 26686762771, 26456691555, 26226035768, 25994791090, 25762946202,
  25530503572, 25297458657, 25063806833, 24829543395, 24594663556, 24359250217, 24123371751, 23886846813, 23649685011, 23411866059,
  23173384451, 22934249968, 22694441516, 22453953295, 22212874415, 21971103677, 21728634893, 21485461780, 21241577893, 20996976669,
  20751651423, 20505612444, 20258835562, 20011313646, 19763039372, 19514023286, 19264239699, 19013680811, 18762357321, 18510242280,
  18257384872, 18003738227, 17749274078, 17493983408, 17237856928, 16980885130, 16723079111, 16464407947, 16204861343, 15944428744,
  15683099256, 15420884174, 15157749470, 14893683271, 14628673371, 14362741495, 14095858474, 13827958907, 13559083322, 13289205226,
  13018287482, 12746355927, 12473350377, 12199306231, 11924149067, 11647900059, 11370530386, 11092019194, 10812350542, 10531500122,
  10249442421, 9966158503, 9681624693, 9395816449, 9108709999, 8820272983, 8530501312, 8239339598, 7946755952, 7652716748,
  7357186182, 7060125980, 6761496278, 6461253428, 6159351902, 5855742249, 5550382896, 5243201839, 4934137122, 4623121537,
  4310081358, 3994935659, 3677595739, 3357962711, 3035930624, 2711367907, 2384132997, 2054063024, 1720967380, 1384622111,
  1044753409, 701025913, 353011995, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 983 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 853 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118331055 119248350 1000000 tailC_130_1024 853 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 790248641549 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    790248641549 * 917295 ^ 300 ≤ 5 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 5 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 983, (runPrimalTours 983 130 1024 300 (gsInitList180 983)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 983) (b := 130) (epsP := 1024) (s_sub_b := 853) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118331055) (bp := 119248350) (p := 917295) (q := 1000000)
    (D := 1000000000) (A := 790248641549) (B := 5) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 983 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 814) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 983 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 813) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 983 170 44000 1 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 813) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 983 170 44000 15 c169_out = c170_out := by
  have ha0 : runPrimalTours 983 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 983 170 44000 15 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 983 170 44000 t c169_out) (show (15 : Nat) = 14 + 1 from rfl)).trans
      ((runPrimalTours_add 983 170 44000 14 1 c169_out).trans
        ((congrArg (runPrimalTours 983 170 44000 1) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 983 171 44000 8 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 812) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 983 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 983 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 292845864 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 983 W14_D_FIN W14_EPS_172 (runCone 983 w14OuterCone c171_out) = 292845864 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 292845864 D24 (61702035 * 61702035) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 983 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 983 983 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 983 983 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 983, (gsSchedUQ24_180 983 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 983 w14OuterStages = (runPrimalTours 983 171 W14_EPS_172 8 (runPrimalTours 983 170 W14_EPS_172 15 (runPrimalTours 983 169 W14_EPS_172 3 (runPrimalTours 983 130 W14_EPS_PRE 300 (gsInitList180 983))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 983 w14OuterStages = (runPrimalTours 983 171 44000 8 (runPrimalTours 983 170 44000 15 (runPrimalTours 983 169 44000 3 (runPrimalTours 983 130 1024 300 (gsInitList180 983))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 983, (runPrimalTours 983 169 44000 3 (runPrimalTours 983 130 1024 300 (gsInitList180 983))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 983, (runPrimalTours 983 170 44000 15 (runPrimalTours 983 169 44000 3 (runPrimalTours 983 130 1024 300 (gsInitList180 983)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 15 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 983 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 983) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 983) (le_refl 983)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 983) (le_refl 983)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 292845864 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 983 W14_D_FIN W14_EPS_172
            (runCone 983 w14OuterCone (gsSchedUQ24_180 983 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 983 W14_D_FIN W14_EPS_172 (runCone 983 w14OuterCone c171_out) := hmono_n
      _ = 292845864 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((292845864 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((61702035 * 61702035 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
