import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 998` Hermite Multiplier (`gamma = 70757995 / 10000 = 7075.799500`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x16 -> 171x7` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `297440947` (`gamma_exact = 7075.766061 <= 7075.799500`).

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
def W14_GAMMA_NUM : Nat := 70757995
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 16 W14_EPS_172
  , .primal 171 7 W14_EPS_172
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
[0, 2518310336, 5031568896, 7539775680, 10042930688, 12541033920, 15034085376, 17522085056, 20005032960, 22482929088,
  24955773440, 27423566016, 29886306816, 32343995840, 34796633088, 37244218560, 39686752256, 42124234176, 44556664320, 46984042688,
  49406369280, 51823644096, 54235867136, 56643038400, 59045157888, 61442225600, 63834241536, 66221205696, 68603118080, 70979978688,
  73351787520, 75718544576, 78080249856, 80436903360, 82788505088, 85135055040, 87476553216, 89812999616, 92144394240, 94470737088,
  96792028160, 99108267456, 101419454976, 103725590720, 106026674688, 108322706880, 110613687296, 112899615936, 115180492800, 117456317888,
  119727091200, 121992812736, 124253482496, 126509100480, 128759666688, 131005181120, 133245643776, 135481054656, 137711413760, 139936721088,
  142156976640, 144372180416, 146582332416, 148787432640, 150987481088, 153182477760, 155372422656, 157557315776, 159737157120, 161911946688,
  164081684480, 166246370496, 168406004736, 170560587200, 172710117888, 174854596800, 176994023936, 179128399296, 181257722880, 183381994688,
  185501214720, 187615382976, 189724499456, 191828564160, 193927577088, 196021538240, 198110447616, 200194305216, 202273111040, 204346865088,
  206415567360, 208479217856, 210537816576, 212591363520, 214639858688, 216683302080, 218721693696, 220755033536, 222783321600, 224806557888,
  226824742400, 228837875136, 230845956096, 232848985280, 234846962688, 236839888320, 238827762176, 240810584256, 242788354560, 244761073088,
  246728739840, 248691354816, 250648918016, 252601429440, 254548889088, 256491296960, 258428653056, 260360957376, 262288209920, 264210410688,
  266127559680, 268039656896, 269946702336, 271848696000, 273745637888, 275637528000, 277524366336, 279406152896, 281282887680, 283154570688,
  285021201920, 286882781376, 288739309056, 290590784960, 292437209088, 294278581440, 296114902016, 297946170816, 299772387840, 301593553088,
  303409666560, 305220728256, 307026738176, 308827696320, 310623602688, 312414457280, 314200260096, 315981011136, 317756710400, 319527357888,
  321292953600, 323053497536, 324808989696, 326559430080, 328304818688, 330045155520, 331780440576, 333510673856, 335235855360, 336955985088,
  338671063040, 340381089216, 342086063616, 343785986240, 345480857088, 347170676160, 348855443456, 350535158976, 352209822720, 353879434688,
  355543994880, 357203503296, 358857959936, 360507364800, 362151717888, 363791019200, 365425268736, 367054466496, 368678612480, 370297706688,
  371911749120, 373520739776, 375124678656, 376723565760, 378317401088, 379906184640, 381489916416, 383068596416, 384642224640, 386210801088,
  387774325760, 389332798656, 390886219776, 392434589120, 393977906688, 395516172480, 397049386496, 398577548736, 400100659200, 401618717888,
  403131724800, 404639679936, 406142583296, 407640434880, 409133234688, 410620982720, 412103678976, 413581323456, 415053916160, 416521457088,
  417983946240, 419441383616, 420893769216, 422341103040, 423783385088, 425220615360, 426652793856, 428079920576, 429501995520, 430919018688,
  432330990080, 433737909696, 435139777536, 436536593600, 437928357888, 439315070400, 440696731136, 442073340096, 443444897280, 444811402688,
  446172856320, 447529258176, 448880608256, 450226906560, 451568153088, 452904347840, 454235490816, 455561582016, 456882621440, 458198609088,
  459509544960, 460815429056, 462116261376, 463412041920, 464702770688, 465988447680, 467269072896, 468544646336, 469815168000, 471080637888,
  472341056000, 473596422336, 474846736896, 476091999680, 477332210688, 478567369920, 479797477376, 481022533056, 482242536960, 483457489088,
  484667389440, 485872238016, 487072034816, 488266779840, 489456473088, 490641114560, 491820704256, 492995242176, 494164728320, 495329162688,
  496488545280, 497642876096, 498792155136, 499936382400, 501075557888, 502209681600, 503338753536, 504462773696, 505581742080, 506695658688,
  507804523520, 508908336576, 510007097856, 511100807360, 512189465088, 513273071040, 514351625216, 515425127616, 516493578240, 517556977088,
  518615324160, 519668619456, 520716862976, 521760054720, 522798194688, 523831282880, 524859319296, 525882303936, 526900236800, 527913117888,
  528920947200, 529923724736, 530921450496, 531914124480, 532901746688, 533884317120, 534861835776, 535834302656, 536801717760, 537764081088,
  538721392640, 539673652416, 540620860416, 541563016640, 542500121088, 543432173760, 544359174656, 545281123776, 546198021120, 547109866688,
  548016660480, 548918402496, 549815092736, 550706731200, 551593317888, 552474852800, 553351335936, 554222767296, 555089146880, 555950474688,
  556806750720, 557657974976, 558504147456, 559345268160, 560181337088, 561012354240, 561838319616, 562659233216, 563475095040, 564285905088,
  565091663360, 565892369856, 566688024576, 567478627520, 568264178688, 569044678080, 569820125696, 570590521536, 571355865600, 572116157888,
  572871398400, 573621587136, 574366724096, 575106809280, 575841842688, 576571824320, 577296754176, 578016632256, 578731458560, 579441233088,
  580145955840, 580845626816, 581540246016, 582229813440, 582914329088, 583593792960, 584268205056, 584937565376, 585601873920, 586261130688,
  586915335680, 587564488896, 588208590336, 588847640000, 589481637888, 590110584000, 590734478336, 591353320896, 591967111680, 592575850688,
  593179537920, 593778173376, 594371757056, 594960288960, 595543769088, 596122197440, 596695574016, 597263898816, 597827171840, 598385393088,
  598938562560, 599486680256, 600029746176, 600567760320, 601100722688, 601628633280, 602151492096, 602669299136, 603182054400, 603689757888,
  604192409600, 604690009536, 605182557696, 605670054080, 606152498688, 606629891520, 607102232576, 607569521856, 608031759360, 608488945088,
  608941079040, 609388161216, 609830191616, 610267170240, 610699097088, 611125972160, 611547795456, 611964566976, 612376286720, 612782954688,
  613184570880, 613581135296, 613972647936, 614359108800, 614740517888, 615116875200, 615488180736, 615854434496, 616215636480, 616571786688,
  616922885120, 617268931776, 617609926656, 617945869760, 618276761088, 618602600640, 618923388416, 619239124416, 619549808640, 619855441088,
  620156021760, 620451550656, 620742027776, 621027453120, 621307826688, 621583148480, 621853418496, 622118636736, 622378803200, 622633917888,
  622883980800, 623128991936, 623368951296, 623603858880, 623833714688, 624058518720, 624278270976, 624492971456, 624702620160, 624907217088,
  625106762240, 625301255616, 625490697216, 625675087040, 625854425088, 626028711360, 626197945856, 626362128576, 626521259520, 626675338688,
  626824366080, 626968341696, 627107265536, 627241137600, 627369957888, 627493726400, 627612443136, 627726108096, 627834721280, 627938282688,
  628036792320, 628130250176, 628218656256, 628302010560, 628380313088, 628453563840, 628521762816, 628584910016, 628643005440, 628696049088,
  628744040960, 628786981056, 628824869376, 628857705920, 628885490688, 628908223680, 628925904896, 628938534336, 628946112000, 628948637888,
  628946112000, 628938534336, 628925904896, 628908223680, 628885490688, 628857705920, 628824869376, 628786981056, 628744040960, 628696049088,
  628643005440, 628584910016, 628521762816, 628453563840, 628380313088, 628302010560, 628218656256, 628130250176, 628036792320, 627938282688,
  627834721280, 627726108096, 627612443136, 627493726400, 627369957888, 627241137600, 627107265536, 626968341696, 626824366080, 626675338688,
  626521259520, 626362128576, 626197945856, 626028711360, 625854425088, 625675087040, 625490697216, 625301255616, 625106762240, 624907217088,
  624702620160, 624492971456, 624278270976, 624058518720, 623833714688, 623603858880, 623368951296, 623128991936, 622883980800, 622633917888,
  622378803200, 622118636736, 621853418496, 621583148480, 621307826688, 621027453120, 620742027776, 620451550656, 620156021760, 619855441088,
  619549808640, 619239124416, 618923388416, 618602600640, 618276761088, 617945869760, 617609926656, 617268931776, 616922885120, 616571786688,
  616215636480, 615854434496, 615488180736, 615116875200, 614740517888, 614359108800, 613972647936, 613581135296, 613184570880, 612782954688,
  612376286720, 611964566976, 611547795456, 611125972160, 610699097088, 610267170240, 609830191616, 609388161216, 608941079040, 608488945088,
  608031759360, 607569521856, 607102232576, 606629891520, 606152498688, 605670054080, 605182557696, 604690009536, 604192409600, 603689757888,
  603182054400, 602669299136, 602151492096, 601628633280, 601100722688, 600567760320, 600029746176, 599486680256, 598938562560, 598385393088,
  597827171840, 597263898816, 596695574016, 596122197440, 595543769088, 594960288960, 594371757056, 593778173376, 593179537920, 592575850688,
  591967111680, 591353320896, 590734478336, 590110584000, 589481637888, 588847640000, 588208590336, 587564488896, 586915335680, 586261130688,
  585601873920, 584937565376, 584268205056, 583593792960, 582914329088, 582229813440, 581540246016, 580845626816, 580145955840, 579441233088,
  578731458560, 578016632256, 577296754176, 576571824320, 575841842688, 575106809280, 574366724096, 573621587136, 572871398400, 572116157888,
  571355865600, 570590521536, 569820125696, 569044678080, 568264178688, 567478627520, 566688024576, 565892369856, 565091663360, 564285905088,
  563475095040, 562659233216, 561838319616, 561012354240, 560181337088, 559345268160, 558504147456, 557657974976, 556806750720, 555950474688,
  555089146880, 554222767296, 553351335936, 552474852800, 551593317888, 550706731200, 549815092736, 548918402496, 548016660480, 547109866688,
  546198021120, 545281123776, 544359174656, 543432173760, 542500121088, 541563016640, 540620860416, 539673652416, 538721392640, 537764081088,
  536801717760, 535834302656, 534861835776, 533884317120, 532901746688, 531914124480, 530921450496, 529923724736, 528920947200, 527913117888,
  526900236800, 525882303936, 524859319296, 523831282880, 522798194688, 521760054720, 520716862976, 519668619456, 518615324160, 517556977088,
  516493578240, 515425127616, 514351625216, 513273071040, 512189465088, 511100807360, 510007097856, 508908336576, 507804523520, 506695658688,
  505581742080, 504462773696, 503338753536, 502209681600, 501075557888, 499936382400, 498792155136, 497642876096, 496488545280, 495329162688,
  494164728320, 492995242176, 491820704256, 490641114560, 489456473088, 488266779840, 487072034816, 485872238016, 484667389440, 483457489088,
  482242536960, 481022533056, 479797477376, 478567369920, 477332210688, 476091999680, 474846736896, 473596422336, 472341056000, 471080637888,
  469815168000, 468544646336, 467269072896, 465988447680, 464702770688, 463412041920, 462116261376, 460815429056, 459509544960, 458198609088,
  456882621440, 455561582016, 454235490816, 452904347840, 451568153088, 450226906560, 448880608256, 447529258176, 446172856320, 444811402688,
  443444897280, 442073340096, 440696731136, 439315070400, 437928357888, 436536593600, 435139777536, 433737909696, 432330990080, 430919018688,
  429501995520, 428079920576, 426652793856, 425220615360, 423783385088, 422341103040, 420893769216, 419441383616, 417983946240, 416521457088,
  415053916160, 413581323456, 412103678976, 410620982720, 409133234688, 407640434880, 406142583296, 404639679936, 403131724800, 401618717888,
  400100659200, 398577548736, 397049386496, 395516172480, 393977906688, 392434589120, 390886219776, 389332798656, 387774325760, 386210801088,
  384642224640, 383068596416, 381489916416, 379906184640, 378317401088, 376723565760, 375124678656, 373520739776, 371911749120, 370297706688,
  368678612480, 367054466496, 365425268736, 363791019200, 362151717888, 360507364800, 358857959936, 357203503296, 355543994880, 353879434688,
  352209822720, 350535158976, 348855443456, 347170676160, 345480857088, 343785986240, 342086063616, 340381089216, 338671063040, 336955985088,
  335235855360, 333510673856, 331780440576, 330045155520, 328304818688, 326559430080, 324808989696, 323053497536, 321292953600, 319527357888,
  317756710400, 315981011136, 314200260096, 312414457280, 310623602688, 308827696320, 307026738176, 305220728256, 303409666560, 301593553088,
  299772387840, 297946170816, 296114902016, 294278581440, 292437209088, 290590784960, 288739309056, 286882781376, 285021201920, 283154570688,
  281282887680, 279406152896, 277524366336, 275637528000, 273745637888, 271848696000, 269946702336, 268039656896, 266127559680, 264210410688,
  262288209920, 260360957376, 258428653056, 256491296960, 254548889088, 252601429440, 250648918016, 248691354816, 246728739840, 244761073088,
  242788354560, 240810584256, 238827762176, 236839888320, 234846962688, 232848985280, 230845956096, 228837875136, 226824742400, 224806557888,
  222783321600, 220755033536, 218721693696, 216683302080, 214639858688, 212591363520, 210537816576, 208479217856, 206415567360, 204346865088,
  202273111040, 200194305216, 198110447616, 196021538240, 193927577088, 191828564160, 189724499456, 187615382976, 185501214720, 183381994688,
  181257722880, 179128399296, 176994023936, 174854596800, 172710117888, 170560587200, 168406004736, 166246370496, 164081684480, 161911946688,
  159737157120, 157557315776, 155372422656, 153182477760, 150987481088, 148787432640, 146582332416, 144372180416, 142156976640, 139936721088,
  137711413760, 135481054656, 133245643776, 131005181120, 128759666688, 126509100480, 124253482496, 121992812736, 119727091200, 117456317888,
  115180492800, 112899615936, 110613687296, 108322706880, 106026674688, 103725590720, 101419454976, 99108267456, 96792028160, 94470737088,
  92144394240, 89812999616, 87476553216, 85135055040, 82788505088, 80436903360, 78080249856, 75718544576, 73351787520, 70979978688,
  68603118080, 66221205696, 63834241536, 61442225600, 59045157888, 56643038400, 54235867136, 51823644096, 49406369280, 46984042688,
  44556664320, 42124234176, 39686752256, 37244218560, 34796633088, 32343995840, 29886306816, 27423566016, 24955773440, 22482929088,
  20005032960, 17522085056, 15034085376, 12541033920, 10042930688, 7539775680, 5031568896, 2518310336, 0]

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
[0, 359244983, 717770461, 1075576434, 1432662902, 1789029865, 2144677323, 2499605276, 2853813724, 3207302667,
  3560072105, 3912122038, 4263452466, 4614063389, 4963954807, 5313126720, 5661579128, 6009312031, 6356325429, 6702619322,
  7048193710, 7393048593, 7737183971, 8080599844, 8423296212, 8765273075, 9106530433, 9447068286, 9786886635, 10125985479,
  10464364818, 10802024652, 11138964981, 11475185805, 11810687124, 12145468938, 12479531247, 12812874051, 13145497351, 13477401146,
  13808585436, 14139050221, 14468795501, 14797821276, 15126127546, 15453714311, 15780581571, 16106729326, 16432157576, 16756866321,
  17080855561, 17404125296, 17726675526, 18048506251, 18369617471, 18690009186, 19009681396, 19328634101, 19646867301, 19964380995,
  20281175184, 20597249868, 20912605047, 21227240721, 21541156890, 21854353553, 22166830711, 22478588364, 22789626512, 23099945154,
  23409544291, 23718423923, 24026584049, 24334024670, 24640745785, 24946747395, 25252029500, 25556592099, 25860435193, 26163558781,
  26465962864, 26767647441, 27068612513, 27368858079, 27668384140, 27967190695, 28265277745, 28562645289, 28859293328, 29155221861,
  29450430889, 29744920411, 30038690428, 30331740939, 30624071945, 30915683446, 31206575441, 31496747931, 31786200915, 32074934394,
  32362948367, 32650242835, 32936817798, 33222673255, 33507809207, 33792225654, 34075922596, 34358900033, 34641157964, 34922696390,
  35203515311, 35483614727, 35762994638, 36041655044, 36319595945, 36596817341, 36873319233, 37149101620, 37424164502, 37698507879,
  37972131752, 38245036120, 38517220983, 38788686342, 39059432196, 39329458546, 39598765392, 39867352733, 40135220570, 40402368903,
  40668797731, 40934507055, 41199496875, 41463767191, 41727318002, 41990149309, 42252261112, 42513653411, 42774326206, 43034279497,
  43293513284, 43552027567, 43809822346, 44066897621, 44323253392, 44578889658, 44833806420, 45088003678, 45341481432, 45594239682,
  45846278428, 46097597670, 46348197407, 46598077640, 46847238369, 47095679593, 47343401313, 47590403528, 47836686239, 48082249445,
  48327093146, 48571217342, 48814622033, 49057307220, 49299272901, 49540519077, 49781045748, 50020852914, 50259940574, 50498308729,
  50735957378, 50972886522, 51209096160, 51444586292, 51679356918, 51913408038, 52146739652, 52379351760, 52611244361, 52842417456,
  53072871044, 53302605126, 53531619701, 53759914769, 53987490330, 54214346384, 54440482931, 54665899971, 54890597504, 55114575530,
  55337834048, 55560373059, 55782192563, 56003292559, 56223673048, 56443334029, 56662275503, 56880497469, 57097999928, 57314782879,
  57530846323, 57746190259, 57960814688, 58174719609, 58387905023, 58600370930, 58812117330, 59023144222, 59233451607, 59443039486,
  59651907858, 59860056723, 60067486082, 60274195934, 60480186280, 60685457120, 60890008454, 61093840283, 61296952606, 61499345424,
  61701018737, 61901972545, 62102206849, 62301721648, 62500516943, 62698592735, 62895949023, 63092585808, 63288503090, 63483700869,
  63678179146, 63871937921, 64064977194, 64257296965, 64448897235, 64639778003, 64829939271, 65019381038, 65208103304, 65396106070,
  65583389336, 65769953102, 65955797368, 66140922135, 66325327402, 66509013170, 66691979439, 66874226208, 67055753478, 67236561249,
  67416649521, 67596018294, 67774667568, 67952597343, 68129807619, 68306298395, 68482069672, 68657121449, 68831453726, 69005066503,
  69177959780, 69350133557, 69521587833, 69692322608, 69862337882, 70031633654, 70200209924, 70368066692, 70535203957, 70701621719,
  70867319977, 71032298731, 71196557980, 71360097724, 71522917963, 71685018696, 71846399922, 72007061641, 72167003853, 72326226556,
  72484729751, 72642513436, 72799577612, 72955922277, 73111547431, 73266453074, 73420639205, 73574105823, 73726852928, 73878880519,
  74030188596, 74180777159, 74330646207, 74479795739, 74628225755, 74775936255, 74922927238, 75069198704, 75214750652, 75359583083,
  75503695995, 75647089389, 75789763265, 75931717622, 76072952460, 76213467780, 76353263581, 76492339863, 76630696626, 76768333871,
  76905251597, 77041449805, 77176928495, 77311687667, 77445727322, 77579047460, 77711648081, 77843529186, 77974690776, 78105132851,
  78234855412, 78363858460, 78492141996, 78619706020, 78746550534, 78872675538, 78998081033, 79122767021, 79246733502, 79369980478,
  79492507950, 79614315919, 79735404387, 79855773355, 79975422824, 80094352796, 80212563272, 80330054254, 80446825743, 80562877741,
  80678210250, 80792823270, 80906716804, 81019890853, 81132345418, 81244080501, 81355096104, 81465392228, 81574968874, 81683826044,
  81791963739, 81899381960, 82006080709, 82112059986, 82217319792, 82321860128, 82425680995, 82528782393, 82631164322, 82732826783,
  82833769776, 82933993301, 83033497357, 83132281944, 83230347061, 83327692708, 83424318884, 83520225587, 83615412817, 83709880571,
  83803628849, 83896657648, 83988966967, 84080556803, 84171427155, 84261578020, 84351009396, 84439721280, 84527713669, 84614986561,
  84701539953, 84787373842, 84872488225, 84956883098, 85040558459, 85123514305, 85205750632, 85287267437, 85368064716, 85448142467,
  85527500686, 85606139370, 85684058515, 85761258119, 85837738178, 85913498689, 85988539649, 86062861055, 86136462904, 86209345193,
  86281507920, 86352951082, 86423674677, 86493678702, 86562963156, 86631528036, 86699373340, 86766499067, 86832905216, 86898591785,
  86963558774, 87027806181, 87091334006, 87154142249, 87216230909, 87277599987, 87338249483, 87398179398, 87457389732, 87515880487,
  87573651664, 87630703265, 87687035292, 87742647747, 87797540633, 87851713953, 87905167709, 87957901906, 88009916546, 88061211634,
  88111787174, 88161643170, 88210779628, 88259196552, 88306893947, 88353871819, 88400130174, 88445669018, 88490488357, 88534588198,
  88577968548, 88620629413, 88662570800, 88703792717, 88744295171, 88784078170, 88823141721, 88861485832, 88899110512, 88936015768,
  88972201608, 89007668040, 89042415073, 89076442714, 89109750972, 89142339854, 89174209368, 89205359523, 89235790325, 89265501782,
  89294493901, 89322766689, 89350320153, 89377154299, 89403269133, 89428664660, 89453340885, 89477297812, 89500535445, 89523053787,
  89544852841, 89565932608, 89586293089, 89605934285, 89624856194, 89643058814, 89660542141, 89677306172, 89693350901, 89708676320,
  89723282421, 89737169193, 89750336625, 89762784703, 89774513412, 89785522735, 89795812655, 89805383153, 89814234210, 89822365805,
  89829777918, 89836470527, 89842443610, 89847697145, 89852231110, 89856045482, 89859140239, 89861515359, 89863170819, 89864106597,
  89864322672, 89863819023, 89862595629, 89860652470, 89857989526, 89854606780, 89850504213, 89845681808, 89840139550, 89833877423,
  89826895413, 89819193508, 89810771695, 89801629964, 89791768305, 89781186710, 89769885172, 89757863685, 89745122245, 89731660849,
  89717479495, 89702578183, 89686956913, 89670615689, 89653554514, 89635773394, 89617272336, 89598051349, 89578110443, 89557449630,
  89536068923, 89513968337, 89491147887, 89467607592, 89443347470, 89418367542, 89392667830, 89366248357, 89339109147, 89311250227,
  89282671623, 89253373364, 89223355479, 89192617999, 89161160956, 89128984382, 89096088310, 89062472775, 89028137812, 88993083458,
  88957309749, 88920816723, 88883604418, 88845672872, 88807022125, 88767652215, 88727563183, 88686755068, 88645227910, 88602981749,
  88560016625, 88516332578, 88471929647, 88426807871, 88380967288, 88334407936, 88287129852, 88239133073, 88190417633, 88140983567,
  88090830907, 88039959686, 87988369933, 87936061676, 87883034942, 87829289756, 87774826140, 87719644114, 87663743695, 87607124899,
  87549787738, 87491732221, 87432958355, 87373466141, 87313255579, 87252326664, 87190679387, 87128313734, 87065229688, 87001427226,
  86936906321, 86871666939, 86805709041, 86739032583, 86671637514, 86603523776, 86534691304, 86465140025, 86394869860, 86323880721,
  86252172510, 86179745122, 86106598440, 86032732338, 85958146679, 85882841314, 85806816081, 85730070806, 85652605300, 85574419360,
  85495512765, 85415885276, 85335536673, 85254466755, 85172675337, 85090162250, 85006927342, 84922970476, 84838291536, 84752890417,
  84666767028, 84579921293, 84492353150, 84404062550, 84315049458, 84225313852, 84134855722, 84043675069, 83951771908, 83859146264,
  83765798172, 83671727679, 83576934842, 83481419728, 83385182412, 83288222979, 83190541523, 83092138147, 82993012959, 82893166078,
  82792597628, 82691307741, 82589296555, 82486564215, 82383110872, 82278936681, 82174041803, 82068426404, 81962090654, 81855034727,
  81747258802, 81638763060, 81529547690, 81419612895, 81308958877, 81197585842, 81085493995, 80972683542, 80859154689, 80744907642,
  80629942607, 80514259793, 80397859408, 80280741658, 80162906746, 80044354873, 79925086237, 79805101032, 79684399450, 79562981679,
  79440847901, 79317998294, 79194433032, 79070152283, 78945156209, 78819444966, 78693018704, 78565877569, 78438021700, 78309451229,
  78180166278, 78050166960, 77919453379, 77788025631, 77655883800, 77523027961, 77389458177, 77255174499, 77120176967, 76984465609,
  76848040439, 76710901458, 76573048654, 76434482002, 76295201458, 76155206965, 76014498448, 75873075816, 75730938960, 75588087753,
  75444522050, 75300241684, 75155246469, 75009536198, 74863110642, 74715969550, 74568112646, 74419539629, 74270250175, 74120243931,
  73969520517, 73818079526, 73665920519, 73513043029, 73359446555, 73205130563, 73050094484, 72894337712, 72737859603, 72580659471,
  72422736590, 72264090188, 72104719449, 71944623507, 71783801445, 71622252292, 71459975020, 71296968539, 71133231696, 70968763268,
  70803561960, 70637626397, 70470955119, 70303546576, 70135399116, 69966510978, 69796880281, 69626505008, 69455382989, 69283511880,
  69110889126, 68937516851, 68763397222, 68588532287, 68412923932, 68236574091, 68059484659, 67881658215, 67703095977, 67523799772,
  67343771389, 67163012580, 66981525060, 66799310506, 66616370559, 66432706821, 66248320811, 66063214058, 65877388052, 65690844245,
  65503584052, 65315608850, 65126919930, 64937518593, 64747406101, 64556583678, 64365052510, 64172813694, 63979868338, 63786217512,
  63591862245, 63396803527, 63201042309, 63004579501, 62807415974, 62609552504, 62410989881, 62211728854, 62011770130, 61811114375,
  61609762213, 61407714900, 61204974210, 61001540508, 60797414229, 60592595650, 60387085002, 60180882591, 59973988558, 59766402998,
  59558126692, 59349159635, 59139501775, 58929153012, 58718113198, 58506382135, 58293959575, 58080845352, 57867039114, 57652540459,
  57437348930, 57221464156, 57004885570, 56787612550, 56569644562, 56350980867, 56131621112, 55911564586, 55690810365, 55469357463,
  55247204831, 55024351355, 54800796015, 54576537560, 54351574671, 54125905957, 53899529954, 53672445297, 53444650370, 53216143478,
  52986922844, 52756986873, 52526333759, 52294961205, 52062867245, 51830049724, 51596506218, 51362234520, 51127231978, 50891496234,
  50655024373, 50417813668, 50179861190, 49941163874, 49701718554, 49461521904, 49220570426, 48978860503, 48736388366, 48493150085,
  48249141579, 48004358548, 47758796696, 47512451333, 47265317561, 47017390261, 46768664079, 46519133409, 46268792380, 46017634833,
  45765654307, 45512844010, 45259196884, 45004705372, 44749361501, 44493156843, 44236082468, 43978128897, 43719286041, 43459543131,
  43198888670, 42937310240, 42674794435, 42411326704, 42146891150, 41881470288, 41615044675, 41347592468, 41079088757, 40809503844,
  40539443283, 40268914996, 39997905604, 39726396122, 39454394493, 39181897835, 38908996844, 38635517219, 38361539246, 38087059914,
  37812076169, 37536584917, 37260583019, 36984067294, 36707034515, 36429475508, 36151392859, 35872783201, 35593643116, 35313969138,
  35033757746, 34752999179, 34471696009, 34189844554, 33907441089, 33624481806, 33340956383, 33056867379, 32772210830, 32486982680,
  32201178821, 31914795078, 31627827208, 31340270894, 31052114822, 30763361465, 30474006286, 30184044665, 29893471902, 29602283216,
  29310561513, 29018375171, 28725542851, 28432074166, 28137948837, 27843161364, 27547721534, 27251608259, 26954815745, 26657433110,
  26359359160, 26060587715, 25761112499, 25460927075, 25160024887, 24858399257, 24556060483, 24252984403, 23949163895, 23644591643,
  23339278201, 23033197890, 22726342919, 22418723997, 22110314186, 21801162679, 21491222617, 21180465745, 20868883057, 20556465275,
  20243202903, 19929107051, 19614146807, 19298311891, 18981591761, 18663975538, 18345474533, 18026054731, 17705704277, 17384410982,
  17062196588, 16739031945, 16414851670, 16089696311, 15763539396, 15436343809, 15108135411, 14778854041, 14448535123, 14117104261,
  13784582657, 13450941519, 13116160024, 12780222263, 12443103962, 12104779644, 11765230411, 11424432629, 11082361799, 10738994195,
  10394297508, 10048267700, 9700849441, 9352010903, 9001718526, 8649936577, 8296626861, 7941749599, 7585261235, 7227116344,
  6867265587, 6505667518, 6142250273, 5776952053, 5409705831, 5040438084, 4669068123, 4295507522, 3919657721, 3541413158,
  3160642739, 2777205500, 2390939337, 2001654666, 1609128965, 1213090574, 813207714, 409059920, 0]

private def eVec130 : List Nat :=
[0, 3865005, 7726633, 11584848, 15439614, 19290896, 23138657, 26982861, 30823474, 34660460,
  38493782, 42323406, 46149295, 49971416, 53789732, 57604208, 61414810, 65221501, 69024248, 72823015,
  76617767, 80408469, 84195088, 87977587, 91755934, 95530092, 99300028, 103065708, 106827096, 110584160,
  114336864, 118085175, 121829058, 125568481, 129303408, 133033807, 136759643, 140480883, 144197493, 147909440,
  151616691, 155319212, 159016970, 162709932, 166398064, 170081335, 173759710, 177433157, 181101643, 184765136,
  188423603, 192077011, 195725328, 199368521, 203006559, 206639409, 210267039, 213889416, 217506510, 221118287,
  224724717, 228325767, 231921406, 235511602, 239096324, 242675540, 246249220, 249817331, 253379842, 256936724,
  260487944, 264033471, 267573275, 271107326, 274635592, 278158043, 281674648, 285185378, 288690201, 292189087,
  295682007, 299168931, 302649827, 306124667, 309593421, 313056059, 316512551, 319962868, 323406981, 326844859,
  330276474, 333701797, 337120798, 340533449, 343939720, 347339584, 350733010, 354119970, 357500437, 360874381,
  364241773, 367602587, 370956793, 374304364, 377645271, 380979486, 384306982, 387627732, 390941706, 394248878,
  397549221, 400842706, 404129307, 407408997, 410681748, 413947534, 417206327, 420458100, 423702828, 426940483,
  430171039, 433394469, 436610748, 439819848, 443021744, 446216410, 449403819, 452583947, 455756766, 458922252,
  462080378, 465231120, 468374452, 471510349, 474638785, 477759736, 480873176, 483979081, 487077425, 490168185,
  493251335, 496326851, 499394708, 502454883, 505507351, 508552088, 511589069, 514618272, 517639672, 520653245,
  523658969, 526656818, 529646771, 532628803, 535602892, 538569013, 541527146, 544477265, 547419349, 550353375,
  553279321, 556197162, 559106879, 562008447, 564901845, 567787051, 570664042, 573532797, 576393294, 579245512,
  582089428, 584925021, 587752270, 590571154, 593381651, 596183740, 598977400, 601762611, 604539351, 607307601,
  610067338, 612818544, 615561197, 618295277, 621020765, 623737640, 626445881, 629145470, 631836387, 634518611,
  637192124, 639856906, 642512938, 645160200, 647798673, 650428339, 653049178, 655661172, 658264302, 660858549,
  663443895, 666020322, 668587811, 671146344, 673695903, 676236470, 678768028, 681290558, 683804043, 686308465,
  688803808, 691290053, 693767183, 696235182, 698694033, 701143717, 703584220, 706015524, 708437612, 710850468,
  713254076, 715648420, 718033483, 720409249, 722775703, 725132828, 727480609, 729819031, 732148077, 734467733,
  736777983, 739078812, 741370205, 743652147, 745924624, 748187620, 750441120, 752685111, 754919578, 757144507,
  759359883, 761565692, 763761921, 765948556, 768125582, 770292986, 772450755, 774598875, 776737334, 778866116,
  780985211, 783094604, 785194282, 787284234, 789364445, 791434905, 793495600, 795546517, 797587646, 799618973,
  801640486, 803652174, 805654025, 807646027, 809628169, 811600439, 813562826, 815515318, 817457905, 819390575,
  821313317, 823226121, 825128977, 827021872, 828904797, 830777742, 832640697, 834493650, 836336592, 838169514,
  839992405, 841805255, 843608056, 845400796, 847183469, 848956062, 850718569, 852470979, 854213284, 855945475,
  857667543, 859379480, 861081276, 862772924, 864454416, 866125742, 867786896, 869437869, 871078653, 872709240,
  874329624, 875939796, 877539749, 879129476, 880708969, 882278221, 883837226, 885385977, 886924466, 888452688,
  889970635, 891478302, 892975681, 894462767, 895939554, 897406036, 898862206, 900308059, 901743590, 903168792,
  904583661, 905988191, 907382376, 908766213, 910139695, 911502817, 912855576, 914197966, 915529983, 916851622,
  918162879, 919463750, 920754230, 922034316, 923304004, 924563289, 925812168, 927050638, 928278695, 929496336,
  930703557, 931900355, 933086727, 934262671, 935428183, 936583261, 937727901, 938862102, 939985862, 941099177,
  942202045, 943294465, 944376435, 945447952, 946509015, 947559622, 948599772, 949629463, 950648694, 951657463,
  952655770, 953643613, 954620992, 955587906, 956544353, 957490334, 958425847, 959350893, 960265471, 961169582,
  962063223, 962946397, 963819103, 964681341, 965533112, 966374416, 967205253, 968025625, 968835531, 969634974,
  970423953, 971202470, 971970526, 972728123, 973475261, 974211942, 974938169, 975653941, 976359262, 977054133,
  977738557, 978412535, 979076069, 979729162, 980371816, 981004035, 981625819, 982237173, 982838099, 983428600,
  984008679, 984578338, 985137583, 985686415, 986224838, 986752856, 987270473, 987777692, 988274517, 988760952,
  989237001, 989702668, 990157958, 990602875, 991037423, 991461608, 991875433, 992278904, 992672025, 993054801,
  993427238, 993789341, 994141114, 994482564, 994813696, 995134515, 995445027, 995745239, 996035155, 996314782,
  996584126, 996843193, 997091989, 997330522, 997558796, 997776820, 997984599, 998182140, 998369451, 998546537,
  998713407, 998870068, 999016526, 999152789, 999278865, 999394761, 999500485, 999596044, 999681447, 999756700,
  999821814, 999876794, 999921650, 999956391, 999981023, 999995557, 1000000000, 999994361, 999978649, 999952874,
  999917042, 999871165, 999815251, 999749309, 999673348, 999587379, 999491410, 999385451, 999269512, 999143602,
  999007732, 998861911, 998706150, 998540458, 998364846, 998179324, 997983902, 997778591, 997563402, 997338345,
  997103430, 996858670, 996604074, 996339653, 996065419, 995781382, 995487555, 995183948, 994870573, 994547440,
  994214563, 993871952, 993519619, 993157577, 992785836, 992404410, 992013309, 991612547, 991202136, 990782088,
  990352415, 989913130, 989464247, 989005777, 988537733, 988060128, 987572976, 987076290, 986570082, 986054366,
  985529156, 984994464, 984450305, 983896692, 983333639, 982761159, 982179267, 981587977, 980987302, 980377258,
  979757857, 979129116, 978491047, 977843666, 977186987, 976521025, 975845795, 975161312, 974467590, 973764645,
  973052492, 972331146, 971600623, 970860937, 970112105, 969354142, 968587063, 967810884, 967025622, 966231292,
  965427909, 964615491, 963794053, 962963611, 962124182, 961275782, 960418428, 959552135, 958676921, 957792803,
  956899797, 955997919, 955087187, 954167618, 953239229, 952302036, 951356058, 950401311, 949437813, 948465580,
  947484631, 946494983, 945496654, 944489661, 943474022, 942449755, 941416877, 940375407, 939325362, 938266761,
  937199621, 936123962, 935039800, 933947155, 932846044, 931736486, 930618500, 929492104, 928357316, 927214155,
  926062641, 924902790, 923734624, 922558159, 921373415, 920180412, 918979167, 917769700, 916552030, 915326177,
  914092159, 912849995, 911599705, 910341308, 909074824, 907800272, 906517671, 905227040, 903928400, 902621770,
  901307169, 899984618, 898654135, 897315740, 895969454, 894615295, 893253285, 891883442, 890505786, 889120338,
  887727118, 886326144, 884917438, 883501020, 882076910, 880645129, 879205698, 877758636, 876303966, 874841708,
  873371884, 871894515, 870409622, 868917227, 867417352, 865910019, 864395249, 862873064, 861343487, 859806539,
  858262244, 856710623, 855151700, 853585496, 852012034, 850431337, 848843428, 847248330, 845646065, 844036658,
  842420130, 840796505, 839165807, 837528058, 835883283, 834231503, 832572744, 830907029, 829234380, 827554823,
  825868379, 824175074, 822474931, 820767974, 819054226, 817333712, 815606455, 813872480, 812131810, 810384470,
  808630483, 806869873, 805102665, 803328883, 801548550, 799761692, 797968332, 796168494, 794362202, 792549482,
  790730356, 788904850, 787072986, 785234791, 783390287, 781539500, 779682453, 777819170, 775949676, 774073995,
  772192152, 770304170, 768410074, 766509887, 764603635, 762691341, 760773029, 758848724, 756918449, 754982230,
  753040089, 751092052, 749138141, 747178382, 745212797, 743241412, 741264250, 739281335, 737292691, 735298342,
  733298312, 731292624, 729281302, 727264371, 725241853, 723213773, 721180154, 719141020, 717096395, 715046302,
  712990764, 710929805, 708863449, 706791719, 704714638, 702632229, 700544517, 698451523, 696353272, 694249786,
  692141089, 690027204, 687908153, 685783960, 683654648, 681520239, 679380756, 677236222, 675086660, 672932092,
  670772542, 668608031, 666438582, 664264217, 662084960, 659900832, 657711856, 655518054, 653319447, 651116059,
  648907912, 646695041, 644477483, 642255275, 640028452, 637797050, 635561103, 633320647, 631075717, 628826346,
  626572570, 624314421, 622051934, 619785142, 617514078, 615238775, 612959265, 610675581, 608387756, 606095820,
  603799805, 601499744, 599195666, 596887603, 594575586, 592259644, 589939809, 587616110, 585288576, 582957238,
  580622125, 578283265, 575940687, 573594421, 571244494, 568890934, 566533770, 564173029, 561808739, 559440927,
  557069620, 554694844, 552316628, 549934997, 547549977, 545161595, 542769876, 540374846, 537976531, 535574955,
  533170144, 530762123, 528350917, 525936549, 523519044, 521098427, 518674721, 516247951, 513818139, 511385309,
  508949484, 506510687, 504068942, 501624271, 499176695, 496726239, 494272923, 491816771, 489357803, 486896041,
  484431507, 481964222, 479494207, 477021484, 474546073, 472067995, 469587270, 467103919, 464617961, 462129418,
  459638308, 457144652, 454648469, 452149779, 449648600, 447144953, 444638855, 442130327, 439619386, 437106051,
  434590341, 432072273, 429551866, 427029139, 424504108, 421976791, 419447207, 416915372, 414381304, 411845020,
  409306537, 406765872, 404223042, 401678063, 399130952, 396581726, 394030400, 391476991, 388921515, 386363987,
  383804424, 381242841, 378679254, 376113677, 373546127, 370976619, 368405167, 365831787, 363256494, 360679301,
  358100224, 355519278, 352936476, 350351833, 347765363, 345177080, 342586998, 339995131, 337401493, 334806097,
  332210701, 329615305, 327019909, 324424513, 321829117, 319233721, 316638325, 314042929, 311447533, 308852137,
  306256741, 303661345, 301065949, 298470553, 295875157, 293279761, 290684365, 288088969, 285493573, 282898177,
  280302781, 277707385, 275111989, 272516593, 269921197, 267325801, 264730405, 262135009, 259539613, 256944217,
  254348821, 251753425, 249158029, 246562633, 243967237, 241371841, 238776445, 236181049, 233585653, 230990257,
  228394861, 225799465, 223204069, 220608673, 218013277, 215417881, 212822485, 210227089, 207631693, 205036297,
  202440901, 199845505, 197250109, 194654713, 192059317, 189463921, 186868525, 184273129, 181677733, 179082337,
  176486941, 173891545, 171296149, 168700753, 166105357, 163509961, 160914565, 158319169, 155723773, 153128377,
  150532981, 147937585, 145342189, 142746793, 140151397, 137556001, 134960605, 132365209, 129769813, 127174417,
  124579021, 121983625, 119388229, 116792833, 114197437, 111602041, 109006645, 106411249, 103815853, 101220457,
  98625061, 96029665, 93434269, 90838873, 88243477, 85648081, 83052685, 80457289, 77861893, 75266497,
  72671101, 70075705, 67480309, 64884913, 62289517, 59694121, 57098725, 54503329, 51907933, 49312537,
  46717141, 44121745, 41526349, 38930953, 36335557, 33740161, 31144764, 28549367, 25953970, 23358573,
  20763176, 18167779, 15572382, 12976985, 10381588, 7786191, 5190794, 2595397, 0]

private def u130 : List Nat :=
[0, 359244984, 717770462, 1075576435, 1432662903, 1789029866, 2144677324, 2499605277, 2853813725, 3207302668,
  3560072106, 3912122039, 4263452467, 4614063390, 4963954808, 5313126721, 5661579129, 6009312032, 6356325430, 6702619323,
  7048193711, 7393048594, 7737183972, 8080599845, 8423296214, 8765273077, 9106530435, 9447068288, 9786886637, 10125985481,
  10464364820, 10802024654, 11138964983, 11475185807, 11810687126, 12145468940, 12479531249, 12812874053, 13145497353, 13477401148,
  13808585438, 14139050223, 14468795503, 14797821278, 15126127548, 15453714313, 15780581573, 16106729328, 16432157578, 16756866324,
  17080855564, 17404125299, 17726675529, 18048506254, 18369617474, 18690009189, 19009681399, 19328634104, 19646867304, 19964380998,
  20281175187, 20597249871, 20912605050, 21227240724, 21541156893, 21854353556, 22166830714, 22478588367, 22789626515, 23099945157,
  23409544294, 23718423926, 24026584052, 24334024673, 24640745789, 24946747399, 25252029504, 25556592103, 25860435197, 26163558785,
  26465962868, 26767647445, 27068612517, 27368858083, 27668384144, 27967190699, 28265277749, 28562645293, 28859293332, 29155221865,
  29450430893, 29744920415, 30038690432, 30331740943, 30624071949, 30915683450, 31206575445, 31496747935, 31786200919, 32074934398,
  32362948372, 32650242840, 32936817803, 33222673260, 33507809212, 33792225659, 34075922601, 34358900038, 34641157969, 34922696395,
  35203515316, 35483614732, 35762994643, 36041655049, 36319595950, 36596817346, 36873319238, 37149101625, 37424164507, 37698507884,
  37972131757, 38245036125, 38517220988, 38788686347, 39059432201, 39329458551, 39598765397, 39867352738, 40135220576, 40402368909,
  40668797737, 40934507061, 41199496881, 41463767197, 41727318008, 41990149315, 42252261118, 42513653417, 42774326212, 43034279503,
  43293513290, 43552027573, 43809822352, 44066897627, 44323253398, 44578889664, 44833806426, 45088003684, 45341481438, 45594239688,
  45846278434, 46097597676, 46348197413, 46598077646, 46847238375, 47095679599, 47343401319, 47590403534, 47836686246, 48082249452,
  48327093153, 48571217349, 48814622040, 49057307227, 49299272908, 49540519084, 49781045755, 50020852921, 50259940581, 50498308736,
  50735957385, 50972886529, 51209096167, 51444586299, 51679356925, 51913408045, 52146739659, 52379351767, 52611244368, 52842417463,
  53072871051, 53302605133, 53531619708, 53759914776, 53987490337, 54214346391, 54440482938, 54665899978, 54890597511, 55114575537,
  55337834056, 55560373067, 55782192571, 56003292567, 56223673056, 56443334037, 56662275511, 56880497477, 57097999936, 57314782887,
  57530846331, 57746190267, 57960814696, 58174719617, 58387905031, 58600370938, 58812117338, 59023144230, 59233451615, 59443039494,
  59651907866, 59860056731, 60067486090, 60274195942, 60480186288, 60685457128, 60890008462, 61093840291, 61296952614, 61499345432,
  61701018745, 61901972553, 62102206857, 62301721656, 62500516951, 62698592743, 62895949032, 63092585817, 63288503099, 63483700878,
  63678179155, 63871937930, 64064977203, 64257296974, 64448897244, 64639778012, 64829939280, 65019381047, 65208103313, 65396106079,
  65583389345, 65769953111, 65955797377, 66140922144, 66325327411, 66509013179, 66691979448, 66874226217, 67055753487, 67236561258,
  67416649530, 67596018303, 67774667577, 67952597352, 68129807628, 68306298404, 68482069681, 68657121458, 68831453735, 69005066512,
  69177959789, 69350133566, 69521587842, 69692322617, 69862337891, 70031633663, 70200209933, 70368066701, 70535203966, 70701621729,
  70867319987, 71032298741, 71196557990, 71360097734, 71522917973, 71685018706, 71846399932, 72007061651, 72167003863, 72326226566,
  72484729761, 72642513446, 72799577622, 72955922287, 73111547441, 73266453084, 73420639215, 73574105833, 73726852938, 73878880529,
  74030188606, 74180777169, 74330646217, 74479795749, 74628225765, 74775936265, 74922927248, 75069198714, 75214750662, 75359583093,
  75503696005, 75647089399, 75789763275, 75931717632, 76072952470, 76213467790, 76353263591, 76492339873, 76630696636, 76768333881,
  76905251607, 77041449815, 77176928505, 77311687677, 77445727332, 77579047470, 77711648091, 77843529196, 77974690786, 78105132861,
  78234855422, 78363858470, 78492142006, 78619706030, 78746550545, 78872675549, 78998081044, 79122767032, 79246733513, 79369980489,
  79492507961, 79614315930, 79735404398, 79855773366, 79975422835, 80094352807, 80212563283, 80330054265, 80446825754, 80562877752,
  80678210261, 80792823281, 80906716815, 81019890864, 81132345429, 81244080512, 81355096115, 81465392239, 81574968885, 81683826055,
  81791963750, 81899381971, 82006080720, 82112059997, 82217319803, 82321860139, 82425681006, 82528782404, 82631164333, 82732826794,
  82833769787, 82933993312, 83033497368, 83132281955, 83230347072, 83327692719, 83424318895, 83520225598, 83615412828, 83709880582,
  83803628860, 83896657659, 83988966978, 84080556814, 84171427166, 84261578031, 84351009407, 84439721291, 84527713680, 84614986572,
  84701539964, 84787373853, 84872488236, 84956883109, 85040558470, 85123514316, 85205750643, 85287267448, 85368064727, 85448142478,
  85527500697, 85606139381, 85684058526, 85761258130, 85837738189, 85913498700, 85988539660, 86062861066, 86136462915, 86209345204,
  86281507931, 86352951093, 86423674688, 86493678713, 86562963167, 86631528047, 86699373351, 86766499078, 86832905227, 86898591796,
  86963558785, 87027806192, 87091334017, 87154142260, 87216230920, 87277599998, 87338249494, 87398179409, 87457389743, 87515880498,
  87573651675, 87630703276, 87687035303, 87742647758, 87797540644, 87851713964, 87905167720, 87957901917, 88009916557, 88061211645,
  88111787185, 88161643181, 88210779639, 88259196563, 88306893958, 88353871830, 88400130185, 88445669029, 88490488368, 88534588209,
  88577968559, 88620629424, 88662570811, 88703792728, 88744295182, 88784078181, 88823141732, 88861485843, 88899110523, 88936015779,
  88972201619, 89007668051, 89042415084, 89076442725, 89109750983, 89142339865, 89174209379, 89205359534, 89235790336, 89265501793,
  89294493912, 89322766700, 89350320164, 89377154310, 89403269144, 89428664671, 89453340896, 89477297823, 89500535456, 89523053798,
  89544852852, 89565932619, 89586293100, 89605934296, 89624856205, 89643058825, 89660542152, 89677306183, 89693350912, 89708676331,
  89723282432, 89737169204, 89750336636, 89762784714, 89774513423, 89785522746, 89795812666, 89805383164, 89814234221, 89822365816,
  89829777929, 89836470538, 89842443621, 89847697156, 89852231121, 89856045493, 89859140250, 89861515370, 89863170830, 89864106608,
  89864322683, 89863819034, 89862595640, 89860652481, 89857989537, 89854606791, 89850504224, 89845681819, 89840139561, 89833877434,
  89826895424, 89819193519, 89810771706, 89801629975, 89791768316, 89781186721, 89769885183, 89757863696, 89745122256, 89731660860,
  89717479506, 89702578194, 89686956924, 89670615700, 89653554525, 89635773405, 89617272347, 89598051360, 89578110454, 89557449641,
  89536068934, 89513968348, 89491147898, 89467607603, 89443347481, 89418367553, 89392667841, 89366248368, 89339109158, 89311250238,
  89282671634, 89253373375, 89223355490, 89192618010, 89161160967, 89128984393, 89096088321, 89062472786, 89028137823, 88993083469,
  88957309760, 88920816734, 88883604429, 88845672883, 88807022136, 88767652226, 88727563194, 88686755079, 88645227921, 88602981760,
  88560016636, 88516332589, 88471929658, 88426807882, 88380967299, 88334407947, 88287129863, 88239133084, 88190417644, 88140983578,
  88090830918, 88039959697, 87988369944, 87936061687, 87883034953, 87829289767, 87774826151, 87719644125, 87663743706, 87607124910,
  87549787749, 87491732232, 87432958366, 87373466152, 87313255590, 87252326675, 87190679398, 87128313745, 87065229699, 87001427237,
  86936906332, 86871666950, 86805709052, 86739032594, 86671637524, 86603523786, 86534691314, 86465140035, 86394869870, 86323880731,
  86252172520, 86179745132, 86106598450, 86032732348, 85958146689, 85882841324, 85806816091, 85730070816, 85652605310, 85574419370,
  85495512775, 85415885286, 85335536683, 85254466765, 85172675347, 85090162260, 85006927352, 84922970486, 84838291546, 84752890427,
  84666767038, 84579921303, 84492353160, 84404062560, 84315049468, 84225313862, 84134855732, 84043675079, 83951771918, 83859146274,
  83765798182, 83671727689, 83576934852, 83481419738, 83385182422, 83288222989, 83190541533, 83092138157, 82993012969, 82893166088,
  82792597638, 82691307751, 82589296565, 82486564225, 82383110882, 82278936691, 82174041813, 82068426414, 81962090664, 81855034737,
  81747258812, 81638763070, 81529547700, 81419612905, 81308958887, 81197585851, 81085494004, 80972683551, 80859154698, 80744907651,
  80629942616, 80514259802, 80397859417, 80280741667, 80162906755, 80044354882, 79925086246, 79805101041, 79684399459, 79562981688,
  79440847910, 79317998303, 79194433041, 79070152292, 78945156218, 78819444975, 78693018713, 78565877578, 78438021709, 78309451238,
  78180166287, 78050166969, 77919453388, 77788025640, 77655883809, 77523027970, 77389458186, 77255174508, 77120176976, 76984465618,
  76848040448, 76710901467, 76573048663, 76434482011, 76295201467, 76155206974, 76014498457, 75873075825, 75730938969, 75588087762,
  75444522059, 75300241693, 75155246478, 75009536206, 74863110650, 74715969558, 74568112654, 74419539637, 74270250183, 74120243939,
  73969520525, 73818079534, 73665920527, 73513043037, 73359446563, 73205130571, 73050094492, 72894337720, 72737859611, 72580659479,
  72422736598, 72264090196, 72104719457, 71944623515, 71783801453, 71622252300, 71459975028, 71296968547, 71133231704, 70968763276,
  70803561968, 70637626405, 70470955127, 70303546584, 70135399124, 69966510986, 69796880289, 69626505016, 69455382997, 69283511888,
  69110889134, 68937516859, 68763397230, 68588532295, 68412923940, 68236574099, 68059484666, 67881658222, 67703095984, 67523799779,
  67343771396, 67163012587, 66981525067, 66799310513, 66616370566, 66432706828, 66248320818, 66063214065, 65877388059, 65690844252,
  65503584059, 65315608857, 65126919937, 64937518600, 64747406108, 64556583685, 64365052517, 64172813701, 63979868345, 63786217519,
  63591862252, 63396803534, 63201042316, 63004579508, 62807415981, 62609552511, 62410989888, 62211728861, 62011770137, 61811114382,
  61609762220, 61407714907, 61204974217, 61001540515, 60797414236, 60592595656, 60387085008, 60180882597, 59973988564, 59766403004,
  59558126698, 59349159641, 59139501781, 58929153018, 58718113204, 58506382141, 58293959581, 58080845358, 57867039120, 57652540465,
  57437348936, 57221464162, 57004885576, 56787612556, 56569644568, 56350980873, 56131621118, 55911564592, 55690810371, 55469357469,
  55247204837, 55024351361, 54800796021, 54576537566, 54351574677, 54125905963, 53899529960, 53672445303, 53444650376, 53216143484,
  52986922850, 52756986879, 52526333765, 52294961210, 52062867250, 51830049729, 51596506223, 51362234525, 51127231983, 50891496239,
  50655024378, 50417813673, 50179861195, 49941163879, 49701718559, 49461521909, 49220570431, 48978860508, 48736388371, 48493150090,
  48249141584, 48004358553, 47758796701, 47512451338, 47265317566, 47017390266, 46768664084, 46519133414, 46268792385, 46017634838,
  45765654312, 45512844015, 45259196889, 45004705377, 44749361506, 44493156848, 44236082473, 43978128902, 43719286045, 43459543135,
  43198888674, 42937310244, 42674794439, 42411326708, 42146891154, 41881470292, 41615044679, 41347592472, 41079088761, 40809503848,
  40539443287, 40268915000, 39997905608, 39726396126, 39454394497, 39181897839, 38908996848, 38635517223, 38361539250, 38087059918,
  37812076173, 37536584921, 37260583023, 36984067298, 36707034519, 36429475512, 36151392863, 35872783205, 35593643120, 35313969142,
  35033757750, 34752999183, 34471696013, 34189844557, 33907441092, 33624481809, 33340956386, 33056867382, 32772210833, 32486982683,
  32201178824, 31914795081, 31627827211, 31340270897, 31052114825, 30763361468, 30474006289, 30184044668, 29893471905, 29602283219,
  29310561516, 29018375174, 28725542854, 28432074169, 28137948840, 27843161367, 27547721537, 27251608262, 26954815748, 26657433113,
  26359359163, 26060587718, 25761112502, 25460927078, 25160024890, 24858399260, 24556060486, 24252984406, 23949163897, 23644591645,
  23339278203, 23033197892, 22726342921, 22418723999, 22110314188, 21801162681, 21491222619, 21180465747, 20868883059, 20556465277,
  20243202905, 19929107053, 19614146809, 19298311893, 18981591763, 18663975540, 18345474535, 18026054733, 17705704279, 17384410984,
  17062196590, 16739031947, 16414851672, 16089696313, 15763539398, 15436343811, 15108135413, 14778854043, 14448535125, 14117104263,
  13784582659, 13450941521, 13116160026, 12780222264, 12443103963, 12104779645, 11765230412, 11424432630, 11082361800, 10738994196,
  10394297509, 10048267701, 9700849442, 9352010904, 9001718527, 8649936578, 8296626862, 7941749600, 7585261236, 7227116345,
  6867265588, 6505667519, 6142250274, 5776952054, 5409705832, 5040438085, 4669068124, 4295507523, 3919657722, 3541413159,
  3160642740, 2777205501, 2390939338, 2001654667, 1609128966, 1213090575, 813207715, 409059921, 0]

private def c169_out : List Nat :=
[0, 337695755, 674755575, 1011179178, 1346966283, 1682116608, 2016629874, 2350505802, 2683744112, 3016344527,
  3348306770, 3679630564, 4010315633, 4340361702, 4669768497, 4998535743, 5326663168, 5654150499, 5980997465, 6307203795,
  6632769218, 6957693465, 7281976266, 7605617354, 7928616461, 8250973320, 8572687664, 8893759229, 9214187749, 9533972961,
  9853114601, 10171612406, 10489466115, 10806675465, 11123240197, 11439160050, 11754434765, 12069064083, 12383047747, 12696385499,
  13009077082, 13321122241, 13632520721, 13943272267, 14253376625, 14562833542, 14871642765, 15179804043, 15487317125, 15794181760,
  16100397698, 16405964691, 16710882490, 17015150847, 17318769516, 17621738250, 17924056803, 18225724930, 18526742387, 18827108930,
  19126824317, 19425888305, 19724300652, 20022061118, 20319169462, 20615625444, 20911428826, 21206579369, 21501076836, 21794920990,
  22088111595, 22380648415, 22672531215, 22963759761, 23254333819, 23544253156, 23833517540, 24122126740, 24410080524, 24697378663,
  24984020927, 25270007086, 25555336913, 25840010180, 26124026660, 26407386127, 26690088355, 26972133119, 27253520195, 27534249359,
  27814320389, 28093733062, 28372487156, 28650582450, 28928018724, 29204795758, 29480913333, 29756371231, 30031169234, 30305307125,
  30578784687, 30851601704, 31123757962, 31395253246, 31666087342, 31936260036, 32205771116, 32474620370, 32742807587, 33010332556,
  33277195067, 33543394911, 33808931879, 34073805763, 34338016355, 34601563448, 34864446836, 35126666313, 35388221675, 35649112716,
  35909339233, 36168901023, 36427797884, 36686029613, 36943596009, 37200496872, 37456732001, 37712301197, 37967204260, 38221440993,
  38475011198, 38727914678, 38980151236, 39231720676, 39482622803, 39732857423, 39982424341, 40231323364, 40479554299, 40727116954,
  40974011136, 41220236655, 41465793320, 41710680941, 41954899329, 42198448295, 42441327651, 42683537209, 42925076782, 43165946184,
  43406145229, 43645673731, 43884531506, 44122718370, 44360234138, 44597078628, 44833251658, 45068753046, 45303582610, 45537740170,
  45771225545, 46004038556, 46236179024, 46467646771, 46698441618, 46928563389, 47158011906, 47386786994, 47614888477, 47842316180,
  48069069928, 48295149548, 48520554866, 48745285710, 48969341907, 49192723286, 49415429675, 49637460905, 49858816805, 50079497206,
  50299501939, 50518830836, 50737483730, 50955460453, 51172760839, 51389384721, 51605331935, 51820602315, 52035195698, 52249111919,
  52462350816, 52674912226, 52886795987, 53098001937, 53308529916, 53518379763, 53727551318, 53936044423, 54143858918, 54350994645,
  54557451447, 54763229167, 54968327649, 55172746736, 55376486273, 55579546106, 55781926080, 55983626042, 56184645838, 56384985316,
  56584644324, 56783622710, 56981920323, 57179537013, 57376472630, 57572727024, 57768300047, 57963191550, 58157401386, 58350929407,
  58543775467, 58735939419, 58927421118, 59118220419, 59308337176, 59497771246, 59686522485, 59874590750, 60061975898, 60248677787,
  60434696275, 60620031220, 60804682482, 60988649921, 61171933397, 61354532770, 61536447901, 61717678652, 61898224885, 62078086462,
  62257263245, 62435755098, 62613561884, 62790683467, 62967119712, 63142870483, 63317935645, 63492315064, 63666008606, 63839016137,
  64011337523, 64182972632, 64353921331, 64524183488, 64693758971, 64862647649, 65030849391, 65198364067, 65365191546, 65531331698,
  65696784394, 65861549505, 66025626902, 66189016457, 66351718042, 66513731530, 66675056793, 66835693706, 66995642142, 67154901975,
  67313473080, 67471355332, 67628548606, 67785052778, 67940867725, 68095993324, 68250429452, 68404175986, 68557232805, 68709599787,
  68861276812, 69012263758, 69162560506, 69312166937, 69461082931, 69609308370, 69756843135, 69903687109, 70049840175, 70195302217,
  70340073118, 70484152762, 70627541035, 70770237822, 70912243008, 71053556480, 71194178125, 71334107831, 71473345485, 71611890976,
  71749744193, 71886905026, 72023373364, 72159149098, 72294232119, 72428622319, 72562319590, 72695323825, 72827634917, 72959252759,
  73090177246, 73220408273, 73349945735, 73478789528, 73606939549, 73734395694, 73861157861, 73987225948, 74112599853, 74237279475,
  74361264714, 74484555470, 74607151643, 74729053134, 74850259845, 74970771678, 75090588535, 75209710319, 75328136933, 75445868281,
  75562904268, 75679244798, 75794889776, 75909839107, 76024092698, 76137650455, 76250512284, 76362678092, 76474147787, 76584921277,
  76694998469, 76804379272, 76913063595, 77021051346, 77128342435, 77234936771, 77340834263, 77446034821, 77550538355, 77654344776,
  77757453993, 77859865916, 77961580456, 78062597524, 78162917029, 78262538882, 78361462993, 78459689273, 78557217631, 78654047977,
  78750180221, 78845614272, 78940350039, 79034387431, 79127726356, 79220366722, 79312308436, 79403551405, 79494095535, 79583940733,
  79673086905, 79761533957, 79849281795, 79936330325, 80022679453, 80108329085, 80193279127, 80277529486, 80361080068, 80443930780,
  80526081530, 80607532224, 80688282771, 80768333079, 80847683057, 80926332614, 81004281660, 81081530105, 81158077860, 81233924837,
  81309070948, 81383516107, 81457260226, 81530303220, 81602645005, 81674285496, 81745224610, 81815462265, 81884998379, 81953832871,
  82021965661, 82089396671, 82156125822, 82222153037, 82287478240, 82352101355, 82416022309, 82479241027, 82541757438, 82603571470,
  82664683053, 82725092117, 82784798594, 82843802417, 82902103519, 82959701835, 83016597301, 83072789853, 83128279429, 83183065967,
  83237149407, 83290529689, 83343206755, 83395180546, 83446451007, 83497018081, 83546881712, 83596041847, 83644498432, 83692251414,
  83739300742, 83785646364, 83831288230, 83876226289, 83920460493, 83963990793, 84006817141, 84048939490, 84090357793, 84131072003,
  84171082074, 84210387961, 84248989618, 84286887001, 84324080064, 84360568764, 84396353056, 84431432895, 84465808238, 84499479040,
  84532445257, 84564706845, 84596263759, 84627115955, 84657263387, 84686706010, 84715443778, 84743476645, 84770804564, 84797427487,
  84823345365, 84848558149, 84873065789, 84896868234, 84919965431, 84942357327, 84964043867, 84985024995, 85005300652, 85024870780,
  85043735317, 85061894199, 85079347362, 85096094739, 85112136260, 85127471853, 85142101443, 85156024953, 85169242302, 85181753407,
  85193558181, 85204656534, 85215048372, 85224733597, 85233712107, 85241983795, 85249548549, 85256406253, 85262556786, 85268000019,
  85272735818, 85276764043, 85280084546, 85282697172, 85284601756, 85285798148, 85286286212, 85286065827, 85285136886, 85283499294,
  85281152966, 85278097831, 85274333827, 85269860906, 85264679029, 85258788169, 85252188309, 85244879443, 85236861575, 85228134719,
  85218698900, 85208554151, 85197700515, 85186138045, 85173866803, 85160886859, 85147198293, 85132801192, 85117695653, 85101881782,
  85085359693, 85068129507, 85050191354, 85031545369, 85012191697, 84992130489, 84971361903, 84949886103, 84927703260, 84904813552,
  84881217163, 84856914283, 84831905107, 84806189837, 84779768681, 84752641852, 84724809568, 84696272052, 84667029533, 84637082243,
  84606430422, 84575074312, 84543014160, 84510250216, 84476782734, 84442611973, 84407738195, 84372161665, 84335882652, 84298901428,
  84261218268, 84222833449, 84183747252, 84143959960, 84103471859, 84062283236, 84020394380, 83977805582, 83934517136, 83890529336,
  83845842478, 83800456859, 83754372777, 83707590531, 83660110421, 83611932747, 83563057810, 83513485911, 83463217350, 83412252429,
  83360591448, 83308234707, 83255182505, 83201435141, 83146992916, 83091856135, 83036025102, 82979500119, 82922281485, 82864369497,
  82805764450, 82746466636, 82686476345, 82625793866, 82564419485, 82502353485, 82439596144, 82376147736, 82312008532, 82247178799,
  82181658798, 82115448787, 82048549018, 81980959739, 81912681192, 81843713614, 81774057236, 81703712283, 81632678976, 81560957529,
  81488548151, 81415451044, 81341666403, 81267194415, 81192035259, 81116189107, 81039656124, 80962436465, 80884530276, 80805937695,
  80726658850, 80646693861, 80566042837, 80484705876, 80402683069, 80319974494, 80236580218, 80152500296, 80067734773, 79982283679,
  79896147033, 79809324841, 79721817095, 79633623774, 79544744841, 79455180246, 79364929922, 79273993788, 79182371745, 79090063678,
  78997069454, 78903388922, 78809021912, 78713968234, 78618227679, 78521800017, 78424684996, 78326882342, 78228391757, 78129212918,
  78029345476, 77928789056, 77827543255, 77725607641, 77622981751, 77519665091, 77415657132, 77310957311, 77205565027, 77099479639,
  76992700464, 76885226775, 76777057798, 76668192707, 76558630624, 76448370610, 76337411663, 76225752711, 76113392606, 76000330114,
  75886563906, 75772092543, 75656914452, 75541031510, 75424445937, 75307160100, 75189175795, 75070494796, 74951118830, 74831049628,
  74710288901, 74588838338, 74466699607, 74343874328, 74220364127, 74096170607, 73971295352, 73845739924, 73719505837, 73592594556,
  73465007580, 73336746442, 73207812542, 73078207232, 72947931954, 72816988100, 72685377071, 72553100385, 72420159342, 72286555191,
  72152289187, 72017362624, 71881776714, 71745532649, 71608631598, 71471074710, 71332863111, 71193997935, 71054480296, 70914311255,
  70773491850, 70632023128, 70489906116, 70347141879, 70203731399, 70059675539, 69914975203, 69769631273, 69623645164, 69477017249,
  69329748375, 69181839365, 69033291021, 68884104121, 68734279419, 68583817647, 68432719512, 68280985664, 68128616764, 67975613449,
  67821976332, 67667706002, 67512803024, 67357267900, 67201101147, 67044303255, 66886874690, 66728815893, 66570127240, 66410809121,
  66250861900, 66090285914, 65929081475, 65767248868, 65604788350, 65441700153, 65277984439, 65113641384, 64948671137, 64783073817,
  64616849516, 64449998297, 64282520712, 64114417716, 63945689184, 63776335048, 63606355123, 63435749190, 63264517090, 63092658540,
  62920173224, 62747061357, 62573322552, 62398956388, 62223962410, 62048340126, 61872089010, 61695208499, 61517698094, 61339557155,
  61160785005, 60981380928, 60801344273, 60620674241, 60439369993, 60257430758, 60074855609, 59891643916, 59707794775, 59523307121,
  59338179842, 59152411777, 58966001715, 58778948519, 58591250876, 58402907419, 58213916726, 58024277320, 57833987800, 57643046570,
  57451451976, 57259202299, 57066295960, 56872731217, 56678505950, 56483618293, 56288066233, 56091847549, 55894960187, 55697401749,
  55499170061, 55300262520, 55100676664, 54900409876, 54699459431, 54497822525, 54295496228, 54092477475, 53888763107, 53684349845,
  53479234284, 53273412897, 53066881987, 52859637856, 52651676498, 52442993744, 52233585250, 52023446485, 51812572720, 51600959016,
  51388600207, 51175490887, 50961625389, 50746997835, 50531601954, 50315431147, 50098478456, 49880736527, 49662197572, 49442853323,
  49222694977, 49001713155, 48779897756, 48557237900, 48333721809, 48109336645, 47884068323, 47657901220, 47430817821, 47202798184,
  46973818274, 46744448823, 46514749670, 46284748061, 46054349575, 45823552409, 45592350474, 45360746195, 45128737713, 44896323148,
  44663500599, 44430263759, 44196615079, 43962552598, 43728074335, 43493178288, 43257857911, 43022106575, 42785931322, 42549339279,
  42312309835, 42074836131, 41836934714, 41598598693, 41359830607, 41120652146, 40881027533, 40640949625, 40400420914, 40159448827,
  39918021159, 39676135481, 39433789323, 39190980208, 38947705616, 38703968102, 38459765117, 38215088907, 37969936816, 37724311431,
  37478210065, 37231640637, 36984589766, 36737038464, 36488994671, 36240455502, 35991511651, 35741988814, 35491967274, 35241444017,
  34990415986, 34738880083, 34486833168, 34234272055, 33981193514, 33727588368, 33473459200, 33218802639, 32963615264, 32707893605,
  32451634138, 32194827098, 31937475053, 31679574318, 31421121164, 31162111778, 30902535835, 30642395890, 30381687974, 30120408028,
  29858551939, 29596115527, 29333094544, 29069484670, 28805274586, 28540466760, 28275056649, 28009039629, 27742410995, 27475165960,
  27207387426, 26939143764, 26670253631, 26400726633, 26130542486, 25859695683, 25588196005, 25316022358, 25043168942, 24769724867,
  24495588933, 24220754954, 23945216645, 23668967562, 23392001142, 23114310700, 22835906525, 22556764447, 22276877336, 21996237867,
  21714856585, 21432707802, 21149783718, 20866095032, 20581614796, 20296392192, 20010380351, 19723551006, 19435895141, 19147403466,
  18858066472, 18567895257, 18276858897, 17984947097, 17692149302, 17398454618, 17103874341, 16808374441, 16511943046, 16214567951,
  15916270879, 15617022663, 15316757901, 15015517121, 14713273829, 14409990889, 14105694138, 13800323392, 13493914050, 13186391690,
  12877777486, 12568042617, 12257166230, 11945132383, 11631916768, 11317493871, 11001844758, 10684945753, 10366772313, 10047300667,
  9726498456, 9404361590, 9080834681, 8755885839, 8429481440, 8101585678, 7772160281, 7441165384, 7108557339, 6774290618,
  6438315769, 6100591220, 5761044967, 5419615054, 5076234273, 4730828898, 4383318003, 4033612887, 3681614664, 3327217382,
  2970289469, 2610689364, 2248254196, 1882793357, 1514082893, 1141848995, 765756304, 385377190, 0]

private def c170_m0 : List Nat :=
[0, 304178004, 607752607, 910723757, 1213091401, 1514855488, 1816015965, 2116572781, 2416525885, 2715875224,
  3014620748, 3312762405, 3610300144, 3907233914, 4203563664, 4499289343, 4794410901, 5088928287, 5382841451, 5676150342,
  5968854911, 6260955107, 6552450881, 6843342182, 7133628961, 7423311169, 7712388756, 8000861672, 8288729869, 8575993297,
  8862651908, 9148705653, 9434154483, 9718998350, 10003237205, 10286871000, 10569899687, 10852323218, 11134141545, 11415354620,
  11695962396, 11975964825, 12255361860, 12534153454, 12812339559, 13089920129, 13366895116, 13643264474, 13919028157, 14194186118,
  14468738311, 14742684689, 15016025207, 15288759819, 15560888479, 15832411142, 16103327762, 16373638294, 16643342692, 16912440912,
  17180932909, 17448818638, 17716098055, 17982771115, 18248837774, 18514297988, 18779151713, 19043398905, 19307039520, 19570073515,
  19832500847, 20094321472, 20355535348, 20616142431, 20876142679, 21135536050, 21394322501, 21652501990, 21910074474, 22167039912,
  22423398262, 22679149483, 22934293533, 23188830371, 23442759956, 23696082247, 23948797204, 24200904786, 24452404952, 24703297663,
  24953582878, 25203260558, 25452330663, 25700793153, 25948647989, 26195895132, 26442534544, 26688566185, 26933990017, 27178806001,
  27423014100, 27666614275, 27909606488, 28151990702, 28393766879, 28634934982, 28875494974, 29115446819, 29354790479, 29593525918,
  29831653099, 30069171987, 30306082545, 30542384738, 30778078530, 31013163886, 31247640770, 31481509148, 31714768985, 31947420246,
  32179462896, 32410896902, 32641722229, 32871938843, 33101546711, 33330545799, 33558936074, 33786717503, 34013890053, 34240453691,
  34466408384, 34691754100, 34916490806, 35140618471, 35364137063, 35587046550, 35809346900, 36031038082, 36252120065, 36472592818,
  36692456310, 36911710510, 37130355388, 37348390913, 37565817055, 37782633784, 37998841069, 38214438882, 38429427192, 38643805970,
  38857575186, 39070734811, 39283284816, 39495225172, 39706555849, 39917276819, 40127388054, 40336889524, 40545781201, 40754063057,
  40961735063, 41168797191, 41375249413, 41581091701, 41786324026, 41990946361, 42194958678, 42398360949, 42601153147, 42803335244,
  43004907212, 43205869024, 43406220653, 43605962071, 43805093252, 44003614168, 44201524792, 44398825098, 44595515058, 44791594646,
  44987063836, 45181922600, 45376170913, 45569808748, 45762836079, 45955252880, 46147059125, 46338254788, 46528839843, 46718814265,
  46908178029, 47096931109, 47285073480, 47472605117, 47659525995, 47845836089, 48031535375, 48216623828, 48401101424, 48584968138,
  48768223947, 48950868827, 49132902755, 49314325706, 49495137658, 49675338588, 49854928472, 50033907288, 50212275014, 50390031627,
  50567177105, 50743711426, 50919634569, 51094946512, 51269647234, 51443736714, 51617214931, 51790081865, 51962337495, 52133981802,
  52305014765, 52475436365, 52645246583, 52814445399, 52983032795, 53151008752, 53318373253, 53485126279, 53651267812, 53816797835,
  53981716330, 54146023281, 54309718671, 54472802484, 54635274704, 54797135315, 54958384302, 55119021649, 55279047342, 55438461366,
  55597263707, 55755454351, 55913033284, 56070000493, 56226355965, 56382099687, 56537231646, 56691751831, 56845660230, 56998956831,
  57151641623, 57303714595, 57455175737, 57606025038, 57756262489, 57905888079, 58054901800, 58203303642, 58351093597, 58498271656,
  58644837811, 58790792054, 58936134378, 59080864776, 59224983240, 59368489764, 59511384341, 59653666966, 59795337632, 59936396334,
  60076843067, 60216677825, 60355900604, 60494511399, 60632510206, 60769897021, 60906671840, 61042834660, 61178385477, 61313324288,
  61447651089, 61581365878, 61714468653, 61846959411, 61978838149, 62110104866, 62240759559, 62370802227, 62500232868, 62629051480,
  62757258062, 62884852612, 63011835129, 63138205612, 63263964059, 63389110469, 63513644841, 63637567173, 63760877464, 63883575713,
  64005661919, 64127136080, 64247998194, 64368248260, 64487886276, 64606912240, 64725326150, 64843128004, 64960317799, 65076895532,
  65192861200, 65308214799, 65422956326, 65537085777, 65650603147, 65763508431, 65875801624, 65987482719, 66098551710, 66209008590,
  66318853351, 66428085985, 66536706483, 66644714834, 66752111028, 66858895054, 66965066901, 67070626557, 67175574009, 67279909244,
  67383632250, 67486743014, 67589241522, 67691127760, 67792401716, 67893063375, 67993112724, 68092549749, 68191374437, 68289586775,
  68387186749, 68484174346, 68580549554, 68676312360, 68771462751, 68866000716, 68959926243, 69053239321, 69145939940, 69238028089,
  69329503758, 69420366938, 69510617620, 69600255796, 69689281458, 69777694599, 69865495213, 69952683294, 70039258837, 70125221838,
  70210572292, 70295310197, 70379435550, 70462948350, 70545848596, 70628136288, 70709811427, 70790874014, 70871324052, 70951161543,
  71030386492, 71108998903, 71186998783, 71264386137, 71341160973, 71417323299, 71492873124, 71567810459, 71642135314, 71715847700,
  71788947630, 71861435118, 71933310177, 72004572823, 72075223072, 72145260941, 72214686447, 72283499609, 72351700446, 72419288978,
  72486265227, 72552629214, 72618380962, 72683520495, 72748047837, 72811963012, 72875266047, 72937956968, 73000035803, 73061502580,
  73122357327, 73182600074, 73242230851, 73301249689, 73359656620, 73417451675, 73474634888, 73531206292, 73587165922, 73642513812,
  73697249997, 73751374513, 73804887396, 73857788684, 73910078413, 73961756621, 74012823347, 74063278628, 74113122504, 74162355014,
  74210976197, 74258986093, 74306384742, 74353172183, 74399348457, 74444913604, 74489867664, 74534210677, 74577942684, 74621063725,
  74663573840, 74705473068, 74746761450, 74787439025, 74827505832, 74866961909, 74905807295, 74944042029, 74981666147, 75018679686,
  75055082683, 75090875173, 75126057191, 75160628771, 75194589947, 75227940750, 75260681212, 75292811363, 75324331233, 75355240849,
  75385540238, 75415229426, 75444308436, 75472777291, 75500636012, 75527884618, 75554523126, 75580551553, 75605969912, 75630778215,
  75654976472, 75678564690, 75701542874, 75723911028, 75745669151, 75766817241, 75787355293, 75807283299, 75826601249, 75845309128,
  75863406918, 75880894599, 75897772147, 75914039533, 75929696726, 75944743689, 75959180382, 75973006761, 75986222776, 75998828373,
  76010823492, 76022208069, 76032982033, 76043145308, 76052697812, 76061639456, 76069970144, 76077689773, 76084798232, 76091295402,
  76097181155, 76102455353, 76107117868, 76111168581, 76114607384, 76117434180, 76119648883, 76121251413, 76122241700, 76122619681,
  76122385301, 76121538512, 76120079276, 76118007560, 76115323339, 76112026596, 76108117320, 76103595508, 76098461162, 76092714291,
  76086354911, 76079383043, 76071798716, 76063601963, 76054792823, 76045371341, 76035337569, 76024691563, 76013433385, 76001563102,
  75989080787, 75975986515, 75962280369, 75947962434, 75933032799, 75917491559, 75901338812, 75884574659, 75867199206, 75849212563,
  75830614842, 75811406160, 75791586636, 75771156393, 75750115557, 75728464256, 75706202621, 75683330786, 75659848890, 75635757071,
  75611055469, 75585744228, 75559823492, 75533293407, 75506154122, 75478405786, 75450048550, 75421082567, 75391507990, 75361324973,
  75330533672, 75299134242, 75267126840, 75234511623, 75201288748, 75167458372, 75133020653, 75097975748, 75062323814, 75026065008,
  74989199485, 74951727401, 74913648911, 74874964168, 74835673325, 74795776534, 74755273944, 74714165704, 74672451961, 74630132860,
  74587208544, 74543679154, 74499544831, 74454805721, 74409461966, 74363513705, 74316961074, 74269804204, 74222043225, 74173678261,
  74124709433, 74075136861, 74024960661, 73974180943, 73922797813, 73870811372, 73818221717, 73765028937, 73711233119, 73656834342,
  73601832681, 73546228204, 73490020973, 73433211045, 73375798469, 73317783288, 73259165538, 73199945251, 73140122450, 73079697152,
  73018669366, 72957039092, 72894806321, 72831971038, 72768533218, 72704492826, 72639849820, 72574604146, 72508755741, 72442304534,
  72375250441, 72307593368, 72239333211, 72170469856, 72101003175, 72030933029, 71960259267, 71888981725, 71817100225, 71744614577,
  71671524577, 71597830006, 71523530631, 71448626203, 71373116459, 71297001118, 71220279884, 71142952443, 71065018463, 70986477594,
  70907329466, 70827573691, 70747209860, 70666237543, 70584656289, 70502465624, 70419665049, 70336254042, 70252232054, 70167598510,
  70082352807, 69996494313, 69910022366, 69822936271, 69735235300, 69646918690, 69557985641, 69468435312, 69378266823, 69287479247,
  69196071612, 69104042895, 69011392020, 68918117851, 68824219189, 68729694767, 68634543242, 68538763186, 68442353076, 68345311280,
  68247636035, 68149328786, 68050390959, 67950824324, 67850630801, 67749811742, 67648368483, 67546302314, 67443614532, 67340306416,
  67236379227, 67131834206, 67026672551, 66920895466, 66814504137, 66707499732, 66599883399, 66491656242, 66382819320, 66273373725,
  66163320586, 66052660904, 65941395633, 65829525820, 65717052464, 65603976574, 65490299281, 65376021497, 65261144089, 65145667932,
  65029593940, 64912922950, 64795655779, 64677793225, 64559336068, 64440285067, 64320640992, 64200404594, 64079576573, 63958157611,
  63836148399, 63713549609, 63590361956, 63466586073, 63342222475, 63217271723, 63091734356, 62965611445, 62838903029, 62711609618,
  62583731701, 62455269748, 62326224207, 62196595505, 62066384047, 61935590218, 61804214346, 61672256772, 61539717815, 61406597773,
  61272896922, 61138615514, 61003753743, 60868311817, 60732289922, 60595688219, 60458506847, 60320745883, 60182405419, 60043485523,
  59903986238, 59763907584, 59623249555, 59482012120, 59340195223, 59197798742, 59054822571, 58911266577, 58767130600, 58622414454,
  58477117926, 58331241292, 58184785228, 58037749340, 57890133293, 57741936633, 57593158878, 57443799605, 57293858271, 57143334301,
  56992227648, 56840537670, 56688263692, 56535405006, 56381960870, 56227930509, 56073313112, 55918107933, 55762314090, 55605930663,
  55448956694, 55291391294, 55133233427, 54974482017, 54815136058, 54655194391, 54494656154, 54333520213, 54171785276, 54009450004,
  53846513011, 53682972865, 53518828207, 53354077503, 53188719169, 53022751568, 52856173007, 52688981871, 52521176354, 52352754590,
  52183714654, 52014054758, 51843772954, 51672866920, 51501334588, 51329173744, 51156381970, 50982957013, 50808896281, 50634197404,
  50458857589, 50282874183, 50106244380, 49928965267, 49751033856, 49572447032, 49393201548, 49213294066, 49032721128, 48851479152,
  48669564436, 48486973111, 48303701306, 48119744848, 47935099399, 47749760450, 47563723308, 47376983082, 47189534675, 47001372764,
  46812491789, 46622885932, 46432549165, 46241475072, 46049656909, 45857087578, 45663759587, 45469665014, 45274795461, 45079141998,
  44882695124, 44685444621, 44487379496, 44288487865, 44088756791, 43888172097, 43686718078, 43484377149, 43281129313, 43076950504,
  42872383894, 42667427743, 42462141890, 42256553581, 42050568395, 41844184529, 41637395894, 41430204915, 41222609733, 41014608468,
  40806199219, 40597375679, 40388140299, 40178491118, 39968426155, 39757943408, 39547036331, 39335698295, 39123936342, 38911757599,
  38699141455, 38486081051, 38272592934, 38058670213, 37844315427, 37629550265, 37414338952, 37198674344, 36982558933, 36766000146,
  36548985778, 36331513399, 36113580541, 35895184726, 35676323434, 35456999220, 35237209534, 35016946623, 34796207831, 34574995746,
  34353307680, 34131151552, 33908513981, 33685375979, 33461745486, 33237619617, 33013089066, 32787979529, 32562371289, 32336261331,
  32109646600, 31882523997, 31654890381, 31426742567, 31198077326, 30968885480, 30739169612, 30508926351, 30278152276, 30046843917,
  29814997750, 29582604010, 29349665265, 29116177830, 28882137976, 28647541890, 28412379247, 28176652602, 27940357986, 27703491340,
  27466048551, 27228025439, 26989417756, 26750221182, 26510424398, 26270029872, 26029033061, 25787429341, 25545214007, 25302382272,
  25059017037, 24815186675, 24570709842, 24325596144, 24079825296, 23833391793, 23586305415, 23338545068, 23090104951, 22841074176,
  22591351542, 22340930862, 22089805853, 21837970070, 21585416950, 21332139808, 21078148933, 20823420155, 20567946344, 20311720175,
  20054752193, 19797016710, 19538505926, 19279230540, 19019163604, 18758354300, 18496755759, 18234339714, 17971097149, 17707018774,
  17442095080, 17176337165, 16909714105, 16642215605, 16373831110, 16104549726, 15834382749, 15563296149, 15291278054, 15018316258,
  14744432486, 14469597570, 14193746107, 13916918627, 13639088635, 13360218995, 13080335544, 12799378098, 12517382056, 12234272996,
  11950072092, 11664750523, 11378287436, 11090666889, 10801864574, 10511854977, 10220619164, 9928133459, 9634373319, 9339314973,
  9042926062, 8745202495, 8446088886, 8145553344, 7843562245, 7540079783, 7235067686, 6928486088, 6620291343, 6310437921,
  5998876372, 5685565123, 5370432170, 5053415557, 4734448076, 4413456001, 4090358406, 3765066590, 3437481667, 3107497685,
  2774983072, 2439796266, 2101774398, 1760726858, 1416429694, 1068609096, 716929704, 360963890, 0]

private def c170_out : List Nat :=
[0, 302700264, 604798817, 906295620, 1207190634, 1507483820, 1807175140, 2106264554, 2404752024, 2702637511,
  2999920977, 3296602383, 3592681691, 3888158863, 4183033861, 4477306646, 4770977181, 5064045428, 5356511349, 5648374906,
  5939636062, 6230294779, 6520351020, 6809804747, 7098655923, 7386904511, 7674550474, 7961593775, 8248034377, 8533872244,
  8819107338, 9103739623, 9387769063, 9671195621, 9954019261, 10236239946, 10517857641, 10798872309, 11079283915, 11359092422,
  11638297795, 11916899998, 12194898996, 12472294753, 12749087234, 13025276403, 13300862226, 13575844667, 13850223691, 14123999264,
  14397171350, 14669739915, 14941704925, 15213066345, 15483824140, 15753978277, 16023528721, 16292475438, 16560818395, 16828557557,
  17095692891, 17362224363, 17628151940, 17893475589, 18158195276, 18422310968, 18685822632, 18948730235, 19211033744, 19472733127,
  19733828351, 19994319383, 20254206191, 20513488744, 20772167009, 21030240954, 21287710547, 21544575756, 21800836550, 22056492898,
  22311544768, 22565992129, 22819834950, 23073073200, 23325706848, 23577735864, 23829160217, 24079979876, 24330194812, 24579804994,
  24828810392, 25077210977, 25325006718, 25572197586, 25818783552, 26064764587, 26310140661, 26554911745, 26799077810, 27042638828,
  27285594770, 27527945608, 27769691313, 28010831857, 28251367213, 28491297352, 28730622247, 28969341870, 29207456193, 29444965190,
  29681868833, 29918167096, 30153859951, 30388947372, 30623429333, 30857305807, 31090576767, 31323242188, 31555302044, 31786756309,
  32017604958, 32247847965, 32477485304, 32706516951, 32934942880, 33162763066, 33389977485, 33616586112, 33842588923, 34067985893,
  34292776999, 34516962216, 34740541520, 34963514887, 35185882294, 35407643717, 35628799133, 35849348519, 36069291851, 36288629107,
  36507360263, 36725485297, 36943004186, 37159916908, 37376223440, 37591923760, 37807017846, 38021505676, 38235387227, 38448662478,
  38661331407, 38873393992, 39084850211, 39295700043, 39505943466, 39715580459, 39924611001, 40133035070, 40340852644, 40548063703,
  40754668225, 40960666190, 41166057576, 41370842362, 41575020527, 41778592051, 41981556912, 42183915089, 42385666562, 42586811310,
  42787349312, 42987280547, 43186604995, 43385322635, 43583433447, 43780937410, 43977834504, 44174124708, 44369808002, 44564884365,
  44759353778, 44953216220, 45146471671, 45339120111, 45531161520, 45722595878, 45913423165, 46103643361, 46293256447, 46482262403,
  46670661210, 46858452848, 47045637298, 47232214540, 47418184555, 47603547325, 47788302830, 47972451052, 48155991972, 48338925571,
  48521251831, 48702970733, 48884082259, 49064586392, 49244483113, 49423772404, 49602454248, 49780528627, 49957995524, 50134854922,
  50311106804, 50486751153, 50661787952, 50836217185, 51010038835, 51183252886, 51355859323, 51527858129, 51699249289, 51870032788,
  52040208610, 52209776741, 52378737166, 52547089870, 52714834839, 52881972059, 53048501516, 53214423196, 53379737086, 53544443172,
  53708541442, 53872031883, 54034914483, 54197189229, 54358856109, 54519915112, 54680366226, 54840209439, 54999444741, 55158072121,
  55316091569, 55473503074, 55630306627, 55786502217, 55942089836, 56097069474, 56251441122, 56405204771, 56558360414, 56710908042,
  56862847647, 57014179222, 57164902759, 57315018251, 57464525692, 57613425075, 57761716394, 57909399643, 58056474816, 58202941908,
  58348800913, 58494051827, 58638694645, 58782729362, 58926155974, 59068974478, 59211184869, 59352787144, 59493781300, 59634167334,
  59773945243, 59913115024, 60051676675, 60189630194, 60326975579, 60463712828, 60599841939, 60735362911, 60870275743, 61004580434,
  61138276983, 61271365389, 61403845652, 61535717771, 61666981745, 61797637575, 61927685260, 62057124800, 62185956195, 62314179446,
  62441794552, 62568801514, 62695200331, 62820991004, 62946173533, 63070747919, 63194714161, 63318072260, 63440822216, 63562964029,
  63684497698, 63805423224, 63925740606, 64045449843, 64164550935, 64283043881, 64400928680, 64518205330, 64634873830, 64750934178,
  64866386372, 64981230409, 65095466286, 65209093999, 65322113545, 65434524920, 65546328118, 65657523134, 65768109963, 65878088597,
  65987459029, 66096221252, 66204375256, 66311921032, 66418858570, 66525187859, 66630908888, 66736021645, 66840526117, 66944422293,
  67047710159, 67150389702, 67252460909, 67353923767, 67454778262, 67555024380, 67654662107, 67753691429, 67852112333, 67949924806,
  68047128833, 68143724401, 68239711498, 68335090110, 68429860224, 68524021828, 68617574910, 68710519458, 68802855461, 68894582908,
  68985701788, 69076212091, 69166113808, 69255406929, 69344091446, 69432167351, 69519634637, 69606493297, 69692743324, 69778384713,
  69863417460, 69947841560, 70031657009, 70114863805, 70197461945, 70279451429, 70360832255, 70441604424, 70521767936, 70601322794,
  70680268999, 70758606555, 70836335466, 70913455737, 70989967373, 71065870381, 71141164768, 71215850542, 71289927713, 71363396290,
  71436256283, 71508507704, 71580150565, 71651184880, 71721610662, 71791427925, 71860636686, 71929236960, 71997228765, 72064612119,
  72131387041, 72197553549, 72263111665, 72328061409, 72392402803, 72456135870, 72519260633, 72581777116, 72643685343, 72704985341,
  72765677135, 72825760752, 72885236219, 72944103564, 73002362817, 73060014006, 73117057161, 73173492313, 73229319494, 73284538734,
  73339150066, 73393153523, 73446549138, 73499336945, 73551516978, 73603089271, 73654053859, 73704410777, 73754160061, 73803301747,
  73851835870, 73899762467, 73947081574, 73993793227, 74039897464, 74085394320, 74130283833, 74174566039, 74218240974, 74261308676,
  74303769180, 74345622523, 74386868740, 74427507867, 74467539939, 74506964992, 74545783059, 74583994175, 74621598373, 74658595686,
  74694986146, 74730769785, 74765946634, 74800516722, 74834480079, 74867836732, 74900586709, 74932730036, 74964266737, 74995196837,
  75025520357, 75055237319, 75084347743, 75112851646, 75140749045, 75168039955, 75194724389, 75220802358, 75246273871, 75271138936,
  75295397557, 75319049738, 75342095479, 75364534778, 75386367631, 75407594031, 75428213968, 75448227429, 75467634399, 75486434859,
  75504628786, 75522216155, 75539196936, 75555571097, 75571338600, 75586499405, 75601053466, 75615000734, 75628341154, 75641074667,
  75653201208, 75664720708, 75675633091, 75685938276, 75695636176, 75704726696, 75713209736, 75721085186, 75728352931, 75735012847,
  75741064799, 75746508646, 75751344253, 75755571496, 75759190261, 75762200447, 75764601961, 75766394718, 75767578642, 75768153665,
  75768119725, 75767476770, 75766224754, 75764363640, 75761893396, 75758813999, 75755125432, 75750827685, 75745920755, 75740404645,
  75734279364, 75727544928, 75720201358, 75712248681, 75703686930, 75694516144, 75684736367, 75674347649, 75663350047, 75651743620,
  75639528434, 75626704559, 75613272069, 75599231044, 75584581566, 75569323723, 75553457605, 75536983308, 75519900931, 75502210576,
  75483912348, 75465006357, 75445492716, 75425371540, 75404642948, 75383307062, 75361364005, 75338813904, 75315656890, 75291893094,
  75267522650, 75242545693, 75216962361, 75190772793, 75163977130, 75136575514, 75108568088, 75079954998, 75050736390, 75020912410,
  74990483206, 74959448927, 74927809722, 74895565740, 74862717131, 74829264044, 74795206630, 74760545038, 74725279417, 74689409917,
  74652936686, 74615859872, 74578179621, 74539896080, 74501009394, 74461519707, 74421427161, 74380731896, 74339434052, 74297533766,
  74255031174, 74211926408, 74168219603, 74123910896, 74079000422, 74033488311, 73987374692, 73940659689, 73893343423, 73845426011,
  73796907566, 73747788200, 73698068020, 73647747130, 73596825627, 73545303605, 73493181152, 73440458351, 73387135279, 73333212009,
  73278688607, 73223565133, 73167841642, 73111518183, 73054594797, 72997071519, 72938948377, 72880225395, 72820902589, 72760979967,
  72700457531, 72639335272, 72577613175, 72515291215, 72452369360, 72388847568, 72324725788, 72260003958, 72194682009, 72128759860,
  72062237420, 71995114587, 71927391249, 71859067284, 71790142557, 71720616921, 71650490216, 71579762271, 71508432901, 71436501907,
  71363969077, 71290834185, 71217096989, 71142757233, 71067814646, 70992268940, 70916119810, 70839366934, 70762009973, 70684048569,
  70605482345, 70526310905, 70446533832, 70366150688, 70285161014, 70203564328, 70121360125, 70038547873, 69955127017, 69871096974,
  69786457133, 69701206855, 69615345468, 69528872272, 69441786530, 69354087472, 69265774289, 69176846135, 69087302120, 68997141311,
  68906362727, 68814965338, 68722948060, 68630309750, 68537049201, 68443165139, 68348656213, 68253520987, 68157757931, 68061365406,
  67964341641, 67866688068, 67768406101, 67669497496, 67569964160, 67469807434, 67369028639, 67267629054, 67165609964, 67062972635,
  66959718315, 66855848234, 66751363576, 66646265535, 66540555284, 66434233979, 66327302756, 66219762707, 66111614879, 66002860353,
  65893500246, 65783535548, 65672967201, 65561796241, 65450023656, 65337650443, 65224677722, 65111106394, 64996937314, 64882171347,
  64766809396, 64650852286, 64534300825, 64417155799, 64299417977, 64181088108, 64062166952, 63942655249, 63822553689, 63701862942,
  63580583690, 63458716595, 63336262361, 63213221610, 63089594849, 62965382628, 62840585476, 62715204454, 62589239591, 62462691387,
  62335560323, 62207846858, 62079551430, 61950674457, 61821216335, 61691177438, 61560558086, 61429358610, 61297579320, 61165220505,
  61032282431, 60898765342, 60764669422, 60629994871, 60494741865, 60358910556, 60222501075, 60085513490, 59947947884, 59809804316,
  59671082821, 59531783410, 59391906068, 59251450756, 59110417410, 58968805900, 58826616110, 58683847899, 58540501100, 58396575518,
  58252070932, 58106987610, 57961326220, 57815086360, 57668267686, 57520869737, 57372892023, 57224334114, 57075195458, 56925475473,
  56775174104, 56624290701, 56472824581, 56320775030, 56168141298, 56014922602, 55861118124, 55706727111, 55551748673, 55396181882,
  55240025774, 55083279452, 54925941873, 54768011955, 54609488684, 54450370894, 54290657716, 54130348009, 53969440474, 53807933765,
  53645826490, 53483117209, 53319804557, 53155886994, 52991362928, 52826230715, 52660488657, 52494135132, 52327168327, 52159586370,
  51991387329, 51822569410, 51653130658, 51483068746, 51312381598, 51141066995, 50969122513, 50796545892, 50623334534, 50449486063,
  50274997680, 50099866726, 49924090389, 49747665750, 49570589815, 49392859463, 49214471441, 49035422406, 48855708893, 48675327315,
  48494273965, 48312544967, 48130136445, 47947044219, 47763263947, 47578791115, 47393621023, 47207748775, 47021169269, 46833877176,
  46645866931, 46457132711, 46267668482, 46077467822, 45886523982, 45694829859, 45502377957, 45309160348, 45115168629, 44920393864,
  44724826548, 44528456457, 44331272594, 44133263069, 43934414941, 43734714027, 43534144618, 43332689123, 43130327541, 42927035801,
  42723356260, 42519287178, 42314888394, 42110187154, 41905089037, 41699592240, 41493690674, 41287386764, 41080678651, 40873564455,
  40666042275, 40458105804, 40249757493, 40040995382, 39831817488, 39622221810, 39412201802, 39201750835, 38990875952, 38779584278,
  38567855203, 38355681868, 38143080821, 37930045169, 37716577452, 37502699360, 37288375117, 37073597579, 36858369237, 36642697520,
  36426570222, 36209984913, 35992939124, 35775430378, 35557456156, 35339019011, 35120116395, 34900740554, 34680888832, 34460563817,
  34239762820, 34018493761, 33796743259, 33574492326, 33351748902, 33128510103, 32904866621, 32680644153, 32455922982, 32230700094,
  32004972432, 31778736899, 31551990353, 31324729609, 31096951437, 30868646660, 30639817861, 30410461669, 30180574663, 29950153373,
  29719194275, 29487687604, 29255635928, 29023035562, 28789882777, 28556173761, 28321898187, 28087058611, 27851651064, 27615671487,
  27379115767, 27141979724, 26904259111, 26665949606, 26427039891, 26187532434, 25947422692, 25706706041, 25465377776, 25223433111,
  24980954946, 24738011653, 24494421889, 24250195260, 24005311482, 23759765048, 23513565739, 23266692461, 23019139414, 22770995708,
  22522160143, 22272626533, 22022388593, 21771439880, 21519773829, 21267383756, 21014279950, 20760438241, 20505851499, 20250512399,
  19994431487, 19737583073, 19479959358, 19221571041, 18962391174, 18702468939, 18441757467, 18180228491, 17917872995, 17654681689,
  17390645064, 17125774218, 16860038227, 16593426796, 16325929370, 16057535055, 15788255147, 15518055616, 15246924590, 14974849864,
  14701853162, 14427905315, 14152940922, 13877000511, 13600057588, 13322075018, 13043078636, 12763008259, 12481899286, 12199677295,
  11916363460, 11631928960, 11346352942, 11059619464, 10771704218, 10482581691, 10192232947, 9900634311, 9607761240, 9313589963,
  9018088121, 8721251624, 8423025084, 8123376611, 7822272581, 7519677188, 7215552160, 6909857632, 6602549956, 6293583604,
  5982909124, 5670484944, 5356239061, 5040109517, 4722029105, 4401924099, 4079713573, 3755308826, 3428610972, 3099514059,
  2767886515, 2433586779, 2096451980, 1756291510, 1412881415, 1065947887, 715155565, 360076821, 0]

private def c171_out : List Nat :=
[0, 299123019, 597649531, 895579517, 1192912960, 1489649842, 1785790145, 2081333851, 2376280942, 2670631400,
  2964385208, 3257542347, 3550102800, 3842066550, 4133433578, 4424203867, 4714377400, 5003954158, 5292934125, 5581317282,
  5869103613, 6156293099, 6442885724, 6728881470, 7014280320, 7299082256, 7583287261, 7866895318, 8149906409, 8432320518,
  8714137627, 8995357719, 9275980777, 9556006784, 9835435723, 10114267577, 10392502330, 10670139964, 10947180462, 11223623808,
  11499469984, 11774718974, 12049370762, 12323425330, 12596882662, 12869742741, 13142005551, 13413671075, 13684739297, 13955210201,
  14225083770, 14494359987, 14763038837, 15031120303, 15298604369, 15565491018, 15831780235, 16097472004, 16362566308, 16627063132,
  16890962460, 17154264275, 17416968562, 17679075306, 17940584490, 18201496099, 18461810118, 18721526530, 18980645321, 19239166475,
  19497089976, 19754415810, 20011143961, 20267274414, 20522807153, 20777742164, 21032079432, 21285818942, 21538960679, 21791504628,
  22043450774, 22294799103, 22545549600, 22795702251, 23045257041, 23294213956, 23542572982, 23790334104, 24037497309, 24284062582,
  24530029909, 24775399276, 25020170670, 25264344076, 25507919481, 25750896871, 25993276233, 26235057553, 26476240818, 26716826015,
  26956813130, 27196202150, 27434993063, 27673185855, 27910780513, 28147777024, 28384175376, 28619975556, 28855177552, 29089781351,
  29323786940, 29557194307, 29790003440, 30022214327, 30253826956, 30484841314, 30715257390, 30945075172, 31174294648, 31402915806,
  31630938635, 31858363123, 32085189259, 32311417031, 32537046428, 32762077438, 32986510051, 33210344255, 33433580040, 33656217394,
  33878256306, 34099696766, 34320538762, 34540782284, 34760427322, 34979473864, 35197921900, 35415771420, 35633022413, 35849674868,
  36065728775, 36281184124, 36496040904, 36710299106, 36923958718, 37137019731, 37349482134, 37561345917, 37772611070, 37983277582,
  38193345444, 38402814645, 38611685174, 38819957022, 39027630178, 39234704632, 39441180374, 39647057393, 39852335679, 40057015222,
  40261096011, 40464578036, 40667461286, 40869745751, 41071431420, 41272518283, 41473006329, 41672895548, 41872185929, 42070877462,
  42268970136, 42466463940, 42663358863, 42859654895, 43055352025, 43250450243, 43444949537, 43638849897, 43832151313, 44024853773,
  44216957267, 44408461784, 44599367313, 44789673844, 44979381366, 45168489868, 45356999340, 45544909771, 45732221150, 45918933467,
  46105046711, 46290560872, 46475475939, 46659791902, 46843508750, 47026626473, 47209145061, 47391064504, 47572384791, 47753105913,
  47933227859, 48112750620, 48291674185, 48469998545, 48647723690, 48824849611, 49001376298, 49177303742, 49352631934, 49527360864,
  49701490524, 49875020904, 50047951996, 50220283791, 50392016280, 50563149455, 50733683307, 50903617829, 51072953012, 51241688849,
  51409825332, 51577362453, 51744300205, 51910638580, 52076377572, 52241517173, 52406057377, 52569998177, 52733339566, 52896081539,
  53058224089, 53219767210, 53380710897, 53541055144, 53700799946, 53859945297, 54018491193, 54176437629, 54333784600, 54490532101,
  54646680129, 54802228679, 54957177748, 55111527331, 55265277426, 55418428029, 55570979137, 55722930748, 55874282858, 56025035465,
  56175188567, 56324742162, 56473696248, 56622050823, 56769805886, 56916961436, 57063517471, 57209473990, 57354830993, 57499588479,
  57643746448, 57787304899, 57930263832, 58072623248, 58214383146, 58355543528, 58496104393, 58636065743, 58775427578, 58914189899,
  59052352708, 59189916006, 59326879794, 59463244073, 59599008845, 59734174112, 59868739876, 60002706138, 60136072901, 60268840166,
  60401007936, 60532576212, 60663544997, 60793914293, 60923684102, 61052854426, 61181425267, 61309396628, 61436768510, 61563540916,
  61689713848, 61815287307, 61940261295, 62064635814, 62188410866, 62311586452, 62434162573, 62556139231, 62677516426, 62798294159,
  62918472430, 63038051240, 63157030588, 63275410474, 63393190898, 63510371858, 63626953353, 63742935381, 63858317939, 63973101025,
  64087284635, 64200868766, 64313853413, 64426238572, 64538024236, 64649210400, 64759797056, 64869784197, 64979171814, 65087959897,
  65196148436, 65303737421, 65410726840, 65517116681, 65622906932, 65728097581, 65832688614, 65936680017, 66040071777, 66142863880,
  66245056312, 66346649058, 66447642104, 66548035436, 66647829039, 66747022898, 66845616999, 66943611328, 67041005871, 67137800613,
  67233995540, 67329590639, 67424585897, 67518981300, 67612776835, 67705972490, 67798568253, 67890564112, 67981960055, 68072756072,
  68162952153, 68252548287, 68341544465, 68429940678, 68517736917, 68604933175, 68691529445, 68777525720, 68862921994, 68947718261,
  69031914517, 69115510758, 69198506980, 69280903181, 69362699358, 69443895510, 69524491637, 69604487738, 69683883815, 69762679868,
  69840875900, 69918471915, 69995467915, 70071863906, 70147659892, 70222855880, 70297451877, 70371447889, 70444843926, 70517639996,
  70589836109, 70661432275, 70732428506, 70802824814, 70872621212, 70941817713, 71010414331, 71078411082, 71145807981, 71212605044,
  71278802288, 71344399731, 71409397392, 71473795289, 71537593442, 71600791872, 71663390600, 71725389647, 71786789035, 71847588787,
  71907788926, 71967389477, 72026390463, 72084791910, 72142593843, 72199796289, 72256399274, 72312402824, 72367806968, 72422611733,
  72476817147, 72530423239, 72583430038, 72635837573, 72687645873, 72738854968, 72789464888, 72839475663, 72888887323, 72937699899,
  72985913421, 73033527919, 73080543424, 73126959966, 73172777575, 73217996282, 73262616116, 73306637107, 73350059285, 73392882679,
  73435107318, 73476733230, 73517760443, 73558188985, 73598018883, 73637250164, 73675882853, 73713916976, 73751352556, 73788189618,
  73824428184, 73860068275, 73895109913, 73929553117, 73963397906, 73996644298, 74029292308, 74061341952, 74092793242, 74123646191,
  74153900810, 74183557107, 74212615089, 74241074761, 74268936127, 74296199189, 74322863946, 74348930395, 74374398531, 74399268347,
  74423539833, 74447212977, 74470287764, 74492764176, 74514642192, 74535921789, 74556602940, 74576685614, 74596169778, 74615055395,
  74633342424, 74651030819, 74668120532, 74684611510, 74700503695, 74715797025, 74730491433, 74744586846, 74758083187, 74770980372,
  74783278313, 74794976914, 74806076074, 74816575684, 74826475628, 74835775782, 74844476015, 74852576186, 74860076144, 74866975749,
  74873274869, 74878973380, 74884071170, 74888568137, 74892464189, 74895759240, 74898453213, 74900546039, 74902037655, 74902928007,
  74903217047, 74902904735, 74901991038, 74900475928, 74898359386, 74895641398, 74892321957, 74888401061, 74883878715, 74878754930,
  74873029722, 74866703113, 74859775130, 74852245806, 74844115180, 74835383295, 74826050200, 74816115949, 74805580599, 74794444213,
  74782706859, 74770368607, 74757429532, 74743889713, 74729749233, 74715008178, 74699666638, 74683724706, 74667182479, 74650040056,
  74632297540, 74613955036, 74595012654, 74575470505, 74555328702, 74534587360, 74513246601, 74491306545, 74468767314, 74445629032,
  74421891825, 74397555820, 74372621147, 74347087936, 74320956319, 74294226428, 74266898397, 74238972360, 74210448453, 74181326812,
  74151607573, 74121290872, 74090376846, 74058865631, 74026757364, 73994052182, 73960750220, 73926851614, 73892356498, 73857265007,
  73821577274, 73785293431, 73748413609, 73710937937, 73672866544, 73634199557, 73594937100, 73555079296, 73514626266, 73473578129,
  73431935005, 73389697016, 73346864281, 73303436918, 73259415039, 73214798754, 73169588168, 73123783385, 73077384502, 73030391616,
  72982804820, 72934624201, 72885849843, 72836481824, 72786520217, 72735965090, 72684816506, 72633074522, 72580739189, 72527810552,
  72474288651, 72420173519, 72365465182, 72310163662, 72254268971, 72197781118, 72140700104, 72083025923, 72024758560, 71965897993,
  71906444192, 71846397117, 71785756722, 71724522949, 71662695733, 71600274999, 71537260661, 71473652625, 71409450786, 71344655028,
  71279265224, 71213281239, 71146702923, 71079530115, 71011762642, 70943400318, 70874442945, 70804890311, 70734742191, 70663998345,
  70592658519, 70520722443, 70448189833, 70375060388, 70301333792, 70227009710, 70152087790, 70076567662, 70000448938, 69923731209,
  69846414047, 69768497003, 69689979607, 69610861366, 69531141763, 69450820257, 69369896282, 69288369246, 69206238528, 69123503478,
  69040163417, 68956217635, 68871665387, 68786505895, 68700738343, 68614361876, 68527375598, 68439778569, 68351569803, 68262748264,
  68173312863, 68083262452, 67992595822, 67901311695, 67809408718, 67716885454, 67623740373, 67529971837, 67435578077, 67340560491,
  67244920460, 67148659346, 67051778853, 66954280834, 66856166580, 66757437362, 66658094410, 66558138961, 66457572232, 66356395423,
  66254609716, 66152216250, 66049216170, 65945610603, 65841400659, 65736587429, 65631171960, 65525155253, 65418538345, 65311322309,
  65203508090, 65095096589, 64986088797, 64876485660, 64766288133, 64655497292, 64544113997, 64432139062, 64319573311, 64206417606,
  64092672733, 63978339459, 63863418532, 63747910681, 63631816616, 63515137058, 63397872710, 63280024223, 63161592231, 63042577378,
  62922980290, 62802801634, 62682041995, 62560701845, 62438781698, 62316282049, 62193203921, 62069547310, 61945312683, 61820500486,
  61695111145, 61569145066, 61442602632, 61315484207, 61187790133, 61059520698, 60930676201, 60801256921, 60671263116, 60540695020,
  60409552847, 60277836752, 60145546904, 60012683450, 59879246514, 59745236196, 59610652536, 59475495589, 59339765386, 59203461935,
  59066585218, 58929135194, 58791111797, 58652514937, 58513344457, 58373600216, 58233282047, 58092389757, 57950923127, 57808881911,
  57666266349, 57523077081, 57379313680, 57234975780, 57090062897, 56944574519, 56798510193, 56651869345, 56504651373, 56356856196,
  56208483145, 56059531517, 55910000576, 55759889553, 55609197646, 55457924018, 55306067897, 55153628374, 55000604503, 54846995303,
  54692799858, 54538017108, 54382645954, 54226685365, 54070134159, 53912991449, 53755256079, 53596926734, 53438002054, 53278480632,
  53118361015, 52957641823, 52796321502, 52634398449, 52471871007, 52308737465, 52144996189, 51980645355, 51815683080, 51650107421,
  51483916574, 51317108574, 51149681085, 50981632023, 50812959160, 50643660063, 50473732467, 50303173766, 50131981577, 49960153096,
  49787685658, 49614576447, 49440822540, 49266420939, 49091368521, 48915662031, 48739298123, 48562273333, 48384584072, 48206226635,
  48027197148, 47847491736, 47667106223, 47486036270, 47304277369, 47121824826, 46938673753, 46754819057, 46570255418, 46384977283,
  46198978841, 46012254072, 45824796570, 45636599605, 45447656093, 45257958559, 45067499101, 44876269342, 44684260376, 44491462731,
  44297866221, 44103459890, 43908231894, 43712169345, 43515258119, 43317482575, 43118825200, 42919266085, 42718781275, 42517910396,
  42316651716, 42115003495, 41913025572, 41710745193, 41508067936, 41304991999, 41101511294, 40897628245, 40693340993, 40488647657,
  40283546338, 40078030727, 39872103276, 39665762025, 39459004991, 39251830173, 39044231026, 38836200920, 38627746897, 38418876084,
  38209567870, 37999815396, 37789635209, 37579020418, 37367973561, 37156516329, 36944612946, 36732256268, 36519448787, 36306197930,
  36092491492, 35878327043, 35663702115, 35448614230, 35233060868, 35017044583, 34800562827, 34583607846, 34366176984, 34148272829,
  33929892692, 33711044494, 33491714852, 33271884780, 33051562216, 32830744277, 32609521655, 32387720047, 32165419737, 31942617709,
  31719310908, 31495496235, 31271170549, 31046330665, 30820973354, 30595089437, 30368681499, 30141746168, 29914280023, 29686279593,
  29457741356, 29228655545, 28999024729, 28768845224, 28538113299, 28306825143, 28074970429, 27842551713, 27609565027, 27376006310,
  27141871450, 26907156268, 26671856515, 26435967871, 26199479016, 25962392420, 25724703539, 25486407749, 25247500345, 25007976540,
  24767919235, 24527396803, 24286227899, 24044422131, 23801959213, 23558833639, 23315055190, 23070602772, 22825470585, 22579747739,
  22333333035, 22086220285, 21838403206, 21589875353, 21340630163, 21090660950, 20839978005, 20588557157, 20336391275, 20083473035,
  19829812983, 19575385430, 19320182576, 19064215119, 18807456112, 18549954738, 18291664126, 18032556011, 17772621375, 17511850929,
  17250235165, 16987785180, 16724470050, 16460279480, 16195202915, 15929229460, 15662370412, 15394591741, 15125881575, 14856227709,
  14585651867, 14314124880, 14041581347, 13768061796, 13493539734, 13217978024, 12941402503, 12663752986, 12385064873, 12105263743,
  11824370768, 11542357129, 11259201971, 10974889353, 10689394967, 10402693300, 10114765416, 9825587640, 9535135429, 9243385013,
  8950304031, 8655888394, 8360082714, 8062855102, 7764171932, 7463997400, 7162293232, 6859019564, 6554132748, 6247587256,
  5939333637, 5629330318, 5317505295, 5003796612, 4688137061, 4370452916, 4050663251, 3728679365, 3404402371, 3077726318,
  2748519635, 2416640759, 2081926820, 1744187210, 1403197975, 1058685307, 710313845, 357655961, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 998 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 868 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118638591 119558270 1000000 tailC_130_1024 868 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 812688931983 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    812688931983 * 919679 ^ 300 ≤ 11 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 11 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 998, (runPrimalTours 998 130 1024 300 (gsInitList180 998)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 998) (b := 130) (epsP := 1024) (s_sub_b := 868) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118638591) (bp := 119558270) (p := 919679) (q := 1000000)
    (D := 1000000000) (A := 812688931983) (B := 11) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 998 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 829) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 998 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 828) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 998 170 44000 2 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 828) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 998 170 44000 16 c169_out = c170_out := by
  have ha0 : runPrimalTours 998 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 998 170 44000 16 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 998 170 44000 t c169_out) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 998 170 44000 14 2 c169_out).trans
        ((congrArg (runPrimalTours 998 170 44000 2) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 998 171 44000 7 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 827) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 998 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 998 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 297440947 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 998 W14_D_FIN W14_EPS_172 (runCone 998 w14OuterCone c171_out) = 297440947 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 297440947 D24 (70757995 * 70757995) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 998 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 998 998 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 998 998 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 998, (gsSchedUQ24_180 998 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 998 w14OuterStages = (runPrimalTours 998 171 W14_EPS_172 7 (runPrimalTours 998 170 W14_EPS_172 16 (runPrimalTours 998 169 W14_EPS_172 3 (runPrimalTours 998 130 W14_EPS_PRE 300 (gsInitList180 998))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 998 w14OuterStages = (runPrimalTours 998 171 44000 7 (runPrimalTours 998 170 44000 16 (runPrimalTours 998 169 44000 3 (runPrimalTours 998 130 1024 300 (gsInitList180 998))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 998, (runPrimalTours 998 169 44000 3 (runPrimalTours 998 130 1024 300 (gsInitList180 998))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 998, (runPrimalTours 998 170 44000 16 (runPrimalTours 998 169 44000 3 (runPrimalTours 998 130 1024 300 (gsInitList180 998)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 998 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 998) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 998) (le_refl 998)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 998) (le_refl 998)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 297440947 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 998 W14_D_FIN W14_EPS_172
            (runCone 998 w14OuterCone (gsSchedUQ24_180 998 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 998 W14_D_FIN W14_EPS_172 (runCone 998 w14OuterCone c171_out) := hmono_n
      _ = 297440947 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((297440947 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((70757995 * 70757995 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
