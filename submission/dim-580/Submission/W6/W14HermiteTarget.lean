import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 580` Hermite Multiplier (`gamma = 1723558 / 10000 = 172.355800`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x3 -> 170x4 -> 171x2 -> 172x21` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `172790580` (`gamma_exact = 172.355736 <= 172.355800`).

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
def W14_GAMMA_NUM : Nat := 1723558
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 4 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 21 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨343, 172, W14_EPS_172⟩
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
[0, 1462489152, 2919926528, 4372312128, 5819645952, 7261928000, 8699158272, 10131336768, 11558463488, 12980538432,
  14397561600, 15809532992, 17216452608, 18618320448, 20015136512, 21406900800, 22793613312, 24175274048, 25551883008, 26923440192,
  28289945600, 29651399232, 31007801088, 32359151168, 33705449472, 35046696000, 36382890752, 37714033728, 39040124928, 40361164352,
  41677152000, 42988087872, 44293971968, 45594804288, 46890584832, 48181313600, 49466990592, 50747615808, 52023189248, 53293710912,
  54559180800, 55819598912, 57074965248, 58325279808, 59570542592, 60810753600, 62045912832, 63276020288, 64501075968, 65721079872,
  66936032000, 68145932352, 69350780928, 70550577728, 71745322752, 72935016000, 74119657472, 75299247168, 76473785088, 77643271232,
  78807705600, 79967088192, 81121419008, 82270698048, 83414925312, 84554100800, 85688224512, 86817296448, 87941316608, 89060284992,
  90174201600, 91283066432, 92386879488, 93485640768, 94579350272, 95668008000, 96751613952, 97830168128, 98903670528, 99972121152,
  101035520000, 102093867072, 103147162368, 104195405888, 105238597632, 106276737600, 107309825792, 108337862208, 109360846848, 110378779712,
  111391660800, 112399490112, 113402267648, 114399993408, 115392667392, 116380289600, 117362860032, 118340378688, 119312845568, 120280260672,
  121242624000, 122199935552, 123152195328, 124099403328, 125041559552, 125978664000, 126910716672, 127837717568, 128759666688, 129676564032,
  130588409600, 131495203392, 132396945408, 133293635648, 134185274112, 135071860800, 135953395712, 136829878848, 137701310208, 138567689792,
  139429017600, 140285293632, 141136517888, 141982690368, 142823811072, 143659880000, 144490897152, 145316862528, 146137776128, 146953637952,
  147764448000, 148570206272, 149370912768, 150166567488, 150957170432, 151742721600, 152523220992, 153298668608, 154069064448, 154834408512,
  155594700800, 156349941312, 157100130048, 157845267008, 158585352192, 159320385600, 160050367232, 160775297088, 161495175168, 162210001472,
  162919776000, 163624498752, 164324169728, 165018788928, 165708356352, 166392872000, 167072335872, 167746747968, 168416108288, 169080416832,
  169739673600, 170393878592, 171043031808, 171687133248, 172326182912, 172960180800, 173589126912, 174213021248, 174831863808, 175445654592,
  176054393600, 176658080832, 177256716288, 177850299968, 178438831872, 179022312000, 179600740352, 180174116928, 180742441728, 181305714752,
  181863936000, 182417105472, 182965223168, 183508289088, 184046303232, 184579265600, 185107176192, 185630035008, 186147842048, 186660597312,
  187168300800, 187670952512, 188168552448, 188661100608, 189148596992, 189631041600, 190108434432, 190580775488, 191048064768, 191510302272,
  191967488000, 192419621952, 192866704128, 193308734528, 193745713152, 194177640000, 194604515072, 195026338368, 195443109888, 195854829632,
  196261497600, 196663113792, 197059678208, 197451190848, 197837651712, 198219060800, 198595418112, 198966723648, 199332977408, 199694179392,
  200050329600, 200401428032, 200747474688, 201088469568, 201424412672, 201755304000, 202081143552, 202401931328, 202717667328, 203028351552,
  203333984000, 203634564672, 203930093568, 204220570688, 204505996032, 204786369600, 205061691392, 205331961408, 205597179648, 205857346112,
  206112460800, 206362523712, 206607534848, 206847494208, 207082401792, 207312257600, 207537061632, 207756813888, 207971514368, 208181163072,
  208385760000, 208585305152, 208779798528, 208969240128, 209153629952, 209332968000, 209507254272, 209676488768, 209840671488, 209999802432,
  210153881600, 210302908992, 210446884608, 210585808448, 210719680512, 210848500800, 210972269312, 211090986048, 211204651008, 211313264192,
  211416825600, 211515335232, 211608793088, 211697199168, 211780553472, 211858856000, 211932106752, 212000305728, 212063452928, 212121548352,
  212174592000, 212222583872, 212265523968, 212303412288, 212336248832, 212364033600, 212386766592, 212404447808, 212417077248, 212424654912,
  212427180800, 212424654912, 212417077248, 212404447808, 212386766592, 212364033600, 212336248832, 212303412288, 212265523968, 212222583872,
  212174592000, 212121548352, 212063452928, 212000305728, 211932106752, 211858856000, 211780553472, 211697199168, 211608793088, 211515335232,
  211416825600, 211313264192, 211204651008, 211090986048, 210972269312, 210848500800, 210719680512, 210585808448, 210446884608, 210302908992,
  210153881600, 209999802432, 209840671488, 209676488768, 209507254272, 209332968000, 209153629952, 208969240128, 208779798528, 208585305152,
  208385760000, 208181163072, 207971514368, 207756813888, 207537061632, 207312257600, 207082401792, 206847494208, 206607534848, 206362523712,
  206112460800, 205857346112, 205597179648, 205331961408, 205061691392, 204786369600, 204505996032, 204220570688, 203930093568, 203634564672,
  203333984000, 203028351552, 202717667328, 202401931328, 202081143552, 201755304000, 201424412672, 201088469568, 200747474688, 200401428032,
  200050329600, 199694179392, 199332977408, 198966723648, 198595418112, 198219060800, 197837651712, 197451190848, 197059678208, 196663113792,
  196261497600, 195854829632, 195443109888, 195026338368, 194604515072, 194177640000, 193745713152, 193308734528, 192866704128, 192419621952,
  191967488000, 191510302272, 191048064768, 190580775488, 190108434432, 189631041600, 189148596992, 188661100608, 188168552448, 187670952512,
  187168300800, 186660597312, 186147842048, 185630035008, 185107176192, 184579265600, 184046303232, 183508289088, 182965223168, 182417105472,
  181863936000, 181305714752, 180742441728, 180174116928, 179600740352, 179022312000, 178438831872, 177850299968, 177256716288, 176658080832,
  176054393600, 175445654592, 174831863808, 174213021248, 173589126912, 172960180800, 172326182912, 171687133248, 171043031808, 170393878592,
  169739673600, 169080416832, 168416108288, 167746747968, 167072335872, 166392872000, 165708356352, 165018788928, 164324169728, 163624498752,
  162919776000, 162210001472, 161495175168, 160775297088, 160050367232, 159320385600, 158585352192, 157845267008, 157100130048, 156349941312,
  155594700800, 154834408512, 154069064448, 153298668608, 152523220992, 151742721600, 150957170432, 150166567488, 149370912768, 148570206272,
  147764448000, 146953637952, 146137776128, 145316862528, 144490897152, 143659880000, 142823811072, 141982690368, 141136517888, 140285293632,
  139429017600, 138567689792, 137701310208, 136829878848, 135953395712, 135071860800, 134185274112, 133293635648, 132396945408, 131495203392,
  130588409600, 129676564032, 128759666688, 127837717568, 126910716672, 125978664000, 125041559552, 124099403328, 123152195328, 122199935552,
  121242624000, 120280260672, 119312845568, 118340378688, 117362860032, 116380289600, 115392667392, 114399993408, 113402267648, 112399490112,
  111391660800, 110378779712, 109360846848, 108337862208, 107309825792, 106276737600, 105238597632, 104195405888, 103147162368, 102093867072,
  101035520000, 99972121152, 98903670528, 97830168128, 96751613952, 95668008000, 94579350272, 93485640768, 92386879488, 91283066432,
  90174201600, 89060284992, 87941316608, 86817296448, 85688224512, 84554100800, 83414925312, 82270698048, 81121419008, 79967088192,
  78807705600, 77643271232, 76473785088, 75299247168, 74119657472, 72935016000, 71745322752, 70550577728, 69350780928, 68145932352,
  66936032000, 65721079872, 64501075968, 63276020288, 62045912832, 60810753600, 59570542592, 58325279808, 57074965248, 55819598912,
  54559180800, 53293710912, 52023189248, 50747615808, 49466990592, 48181313600, 46890584832, 45594804288, 44293971968, 42988087872,
  41677152000, 40361164352, 39040124928, 37714033728, 36382890752, 35046696000, 33705449472, 32359151168, 31007801088, 29651399232,
  28289945600, 26923440192, 25551883008, 24175274048, 22793613312, 21406900800, 20015136512, 18618320448, 17216452608, 15809532992,
  14397561600, 12980538432, 11558463488, 10131336768, 8699158272, 7261928000, 5819645952, 4372312128, 2919926528, 1462489152,
  0]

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
[0, 209279358, 417839138, 625679342, 832799972, 1039201030, 1244882519, 1449844442, 1654086801, 1857609601,
  2060412844, 2262496535, 2463860678, 2664505277, 2864430338, 3063635865, 3262121863, 3459888338, 3656935296, 3853262743,
  4048870685, 4243759129, 4437928082, 4631377550, 4824107540, 5016118060, 5207409117, 5397980719, 5587832873, 5776965587,
  5965378870, 6153072729, 6340047172, 6526302207, 6711837843, 6896654087, 7080750948, 7264128433, 7446786550, 7628725308,
  7809944713, 7990444773, 8170225495, 8349286886, 8527628953, 8705251702, 8882155139, 9058339269, 9233804097, 9408549627,
  9582575863, 9755882808, 9928470465, 10100338835, 10271487919, 10441917718, 10611628230, 10780619453, 10948891383, 11116444017,
  11283277349, 11449391371, 11614786075, 11779461450, 11943417485, 12106654166, 12269171478, 12430969404, 12592047927, 12752407028,
  12912046688, 13070966886, 13229167602, 13386648814, 13543410500, 13699452638, 13854775206, 14009378181, 14163261541, 14316425264,
  14468869327, 14620593708, 14771598386, 14921883340, 15071448549, 15220293993, 15368419652, 15515825509, 15662511545, 15808477743,
  15953724088, 16098250564, 16242057157, 16385143855, 16527510645, 16669157517, 16810084461, 16950291469, 17089778534, 17228545650,
  17366592813, 17503920020, 17640527269, 17776414560, 17911581893, 18046029272, 18179756700, 18312764183, 18445051728, 18576619344,
  18707467041, 18837594831, 18967002727, 19095690744, 19223658897, 19350907205, 19477435686, 19603244361, 19728333252, 19852702382,
  19976351775, 20099281458, 20221491457, 20342981801, 20463752519, 20583803642, 20703135202, 20821747231, 20939639762, 21056812830,
  21173266470, 21289000719, 21404015613, 21518311190, 21631887488, 21744744545, 21856882401, 21968301094, 22079000665, 22188981153,
  22298242598, 22406785040, 22514608519, 22621713075, 22728098747, 22833765574, 22938713594, 23042942845, 23146453364, 23249245188,
  23351318351, 23452672888, 23553308831, 23653226213, 23752425063, 23850905409, 23948667278, 24045710695, 24142035682, 24237642259,
  24332530443, 24426700250, 24520151692, 24612884778, 24704899515, 24796195904, 24886773945, 24976633633, 25065774959, 25154197909,
  25241902466, 25328888607, 25415156305, 25500705526, 25585536231, 25669648376, 25753041910, 25835716775, 25917672906, 25998910230,
  26079428668, 26159228132, 26238308524, 26316669739, 26394311660, 26471234161, 26547437105, 26622920343, 26697683713, 26771727041,
  26845050138, 26917652801, 26989534809, 27060695923, 27131135923, 27200854608, 27269851793, 27338127309, 27405681004, 27472512741,
  27538622404, 27604009888, 27668675102, 27732617970, 27795838430, 27858336433, 27920111944, 27981164941, 28041495414, 28101103364,
  28159988806, 28218151765, 28275592276, 28332310386, 28388306152, 28443579641, 28498130928, 28551960098, 28605067245, 28657452472,
  28709115887, 28760057609, 28810277762, 28859776478, 28908553895, 28956610158, 29003945418, 29050559830, 29096453555, 29141626759,
  29186079612, 29229812288, 29272824966, 29315117827, 29356691060, 29397544868, 29437679453, 29477095021, 29515791777, 29553769927,
  29591029677, 29627571233, 29663394801, 29698500590, 29732888808, 29766559661, 29799513352, 29831750082, 29863270049, 29894073447,
  29924160468, 29953531300, 29982186125, 30010125121, 30037348462, 30063856316, 30089648845, 30114726205, 30139088546, 30162736014,
  30185668748, 30207886880, 30229390532, 30250179817, 30270254839, 30289615694, 30308262466, 30326195230, 30343414049, 30359918974,
  30375710045, 30390787290, 30405150723, 30418800345, 30431736144, 30443958095, 30455466154, 30466260264, 30476340350, 30485706321,
  30494358068, 30502295464, 30509518364, 30516026601, 30521819989, 30526898321, 30531261368, 30534908879, 30537840578, 30540056164,
  30541555313, 30542337672, 30542402861, 30541750473, 30540380069, 30538291182, 30535483311, 30531955922, 30527708446, 30522740277,
  30517050771, 30510639242, 30503504964, 30495647165, 30487065029, 30477757690, 30467724231, 30456963681, 30445475012, 30433257134,
  30420308894, 30406629069, 30392216364, 30377069404, 30361186729, 30344566789, 30327207932, 30309108397, 30290266303, 30270679633,
  30250346217, 30229263711, 30207429560, 30184845888, 30161514862, 30137438530, 30112618778, 30087057540, 30060756711, 30033718870,
  30005945235, 29977437633, 29948197853, 29918227647, 29887528730, 29856102779, 29823951435, 29791076300, 29757478893, 29723160743,
  29688123340, 29652368136, 29615896546, 29578709947, 29540809630, 29502196896, 29462873007, 29422839187, 29382096622, 29340646409,
  29298489656, 29255627433, 29212060769, 29167790654, 29122818039, 29077143834, 29030768910, 28983694043, 28935920023, 28887447599,
  28838277478, 28788410326, 28737846767, 28686588057, 28634635970, 28581990871, 28528653195, 28474623219, 28419901174, 28364487366,
  28308381936, 28251584979, 28194097276, 28135918822, 28077049565, 28017489405, 27957238194, 27896295734, 27834661777, 27772336157,
  27709318522, 27645608470, 27581205544, 27516109373, 27450319390, 27383834973, 27316655588, 27248780496, 27180209344, 27110941421,
  27040975803, 26970311504, 26898947475, 26826882602, 26754115865, 26680646013, 26606471727, 26531591616, 26456004216, 26379708162,
  26302701838, 26224983548, 26146551517, 26067404149, 25987539638, 25906955687, 25825650330, 25743621412, 25660866508, 25577383413,
  25493169474, 25408222332, 25322539074, 25236116972, 25148953097, 25061044384, 24972387667, 24882979620, 24792816745, 24701895425,
  24610211891, 24517762213, 24424542310, 24330547882, 24235774633, 24140217873, 24043872704, 23946734007, 23848796428, 23750054361,
  23650501935, 23550132991, 23448941068, 23346919374, 23244060851, 23140357942, 23035802674, 22930386619, 22824100847, 22716935879,
  22608881626, 22499927319, 22390061461, 22279271634, 22167544432, 22054865304, 21941218353, 21826586094, 21710949084, 21594285480,
  21476570372, 21357774062, 21238502103, 21118762419, 20998541630, 20877820751, 20756607724, 20634899669, 20512787281, 20390096259,
  20266906889, 20143216160, 20019021018, 19894318369, 19769105074, 19643377952, 19517133776, 19390363372, 19263069326, 19135248271,
  19006896789, 18878011414, 18748588625, 18618618661, 18488104094, 18357041242, 18225426380, 18093255700, 17960518880, 17827218479,
  17693350533, 17558910986, 17423895730, 17288300590, 17152121322, 17015353611, 16877986142, 16740021388, 16601454812, 16462281794,
  16322497634, 16182097551, 16041164451, 15899766712, 15757722995, 15615042913, 15471706187, 15327707317, 15183056090, 15037731418,
  14891727507, 14745133475, 14597848128, 14449865286, 14301178673, 14151781852, 14001668267, 13850831240, 13699281069, 13546993592,
  13393961687, 13240178038, 13085653199, 12930361491, 12774295123, 12617464804, 12459843596, 12301480692, 12142329233, 11982360964,
  11821566879, 11659937700, 11497463931, 11334156682, 11169985041, 11004938728, 10839007201, 10672179581, 10504467179, 10335835980,
  10166274129, 9995769437, 9824343646, 9651967606, 9478575934, 9304209178, 9128840866, 8952433882, 8775014087, 8596521320,
  8416991005, 8236348746, 8054615745, 7871763210, 7687770318, 7502621160, 7316291462, 7128755746, 6939995116, 6749985937,
  6558703710, 6366124709, 6172216625, 5976975420, 5780345764, 5582295829, 5382792055, 5181798709, 4979277596, 4775188937,
  4569489176, 4362132888, 4153070734, 3942261268, 3729632626, 3515123009, 3298665389, 3080186245, 2859604887, 2636832889,
  2411771691, 2184315731, 1954333915, 1721685279, 1486207719, 1247711651, 1005974553, 760724765, 511630508, 258271317,
  0]

private def eVec130 : List Nat :=
[0, 7649812, 15279504, 22888896, 30477805, 38046051, 45593454, 53119837, 60625023, 68108835,
  75571100, 83011642, 90430291, 97826875, 105201222, 112553165, 119882536, 127189167, 134472892, 141733548,
  148970971, 156184999, 163375470, 170542225, 177685104, 184803951, 191898608, 198968921, 206014735, 213035896,
  220032254, 227003657, 233949957, 240871003, 247766649, 254636750, 261481159, 268299734, 275092331, 281858809,
  288599028, 295312849, 302000132, 308660743, 315294544, 321901402, 328481183, 335033755, 341558986, 348056747,
  354526909, 360969345, 367383927, 373770531, 380129032, 386459308, 392761237, 399034697, 405279570, 411495737,
  417683081, 423841485, 429970835, 436071017, 442141918, 448183426, 454195432, 460177827, 466130501, 472053348,
  477946263, 483809141, 489641878, 495444373, 501216525, 506958234, 512669401, 518349930, 523999723, 529618687,
  535206728, 540763753, 546289670, 551784391, 557247826, 562679888, 568080491, 573449549, 578786979, 584092698,
  589366625, 594608680, 599818783, 604996858, 610142828, 615256618, 620338154, 625387363, 630404174, 635388517,
  640340322, 645259523, 650146051, 654999844, 659820835, 664608963, 669364166, 674086383, 678775556, 683431626,
  688054537, 692644233, 697200660, 701723765, 706213496, 710669802, 715092634, 719481944, 723837684, 728159808,
  732448273, 736703034, 740924048, 745111275, 749264675, 753384209, 757469839, 761521528, 765539241, 769522944,
  773472604, 777388188, 781269666, 785117008, 788930185, 792709170, 796453937, 800164460, 803840715, 807482679,
  811090329, 814663646, 818202608, 821707198, 825177397, 828613190, 832014559, 835381492, 838713973, 842011992,
  845275536, 848504594, 851699159, 854859220, 857984772, 861075806, 864132319, 867154306, 870141762, 873094687,
  876013078, 878896935, 881746259, 884561050, 887341312, 890087047, 892798260, 895474956, 898117141, 900724822,
  903298007, 905836705, 908340925, 910810679, 913245977, 915646832, 918013257, 920345267, 922642875, 924906099,
  927134954, 929329459, 931489631, 933615489, 935707054, 937764346, 939787387, 941776199, 943730805, 945651229,
  947537496, 949389631, 951207661, 952991613, 954741514, 956457396, 958139289, 959787228, 961401247, 962981382,
  964527671, 966040152, 967518867, 968963858, 970375166, 971752838, 973096919, 974407455, 975684496, 976928091,
  978138291, 979315148, 980458715, 981569047, 982646199, 983690228, 984701191, 985679148, 986624157, 987536281,
  988415581, 989262119, 990075960, 990857169, 991605811, 992321952, 993005662, 993657007, 994276058, 994862884,
  995417556, 995940147, 996430729, 996889375, 997316159, 997711157, 998074444, 998406096, 998706191, 998974806,
  999212020, 999417912, 999592560, 999736047, 999848453, 999929858, 999980347, 1000000000, 999988902, 999947136,
  999874787, 999771939, 999638678, 999475089, 999281260, 999057276, 998803226, 998519196, 998205275, 997861552,
  997488115, 997085053, 996652457, 996190417, 995699023, 995178365, 994628536, 994049626, 993441727, 992804932,
  992139333, 991445022, 990722092, 989970638, 989190751, 988382526, 987546058, 986681439, 985788766, 984868131,
  983919631, 982943360, 981939413, 980907886, 979848875, 978762475, 977648781, 976507892, 975339901, 974144906,
  972923003, 971674289, 970398861, 969096814, 967768246, 966413254, 965031935, 963624386, 962190704, 960730987,
  959245331, 957733833, 956196593, 954633705, 953045269, 951431381, 949792139, 948127640, 946437982, 944723262,
  942983577, 941219026, 939429704, 937615711, 935777143, 933914096, 932026670, 930114960, 928179064, 926219079,
  924235103, 922227231, 920195561, 918140276, 916061557, 913959586, 911834540, 909686597, 907515934, 905322724,
  903107143, 900869361, 898609549, 896327877, 894024513, 891699624, 889353376, 886985932, 884597456, 882188110,
  879758054, 877307447, 874836448, 872345213, 869833899, 867302658, 864751646, 862181013, 859590912, 856981490,
  854352898, 851705283, 849038790, 846353566, 843649754, 840927497, 838186938, 835428216, 832651472, 829856844,
  827044470, 824214487, 821367029, 818502232, 815620228, 812721150, 809805129, 806872296, 803922780, 800956709,
  797974211, 794975411, 791960437, 788929411, 785882457, 782819698, 779741256, 776647250, 773537801, 770413028,
  767273048, 764117979, 760947936, 757763035, 754563389, 751349113, 748120319, 744877119, 741619623, 738347941,
  735062183, 731762456, 728448869, 725121527, 721780537, 718426004, 715058032, 711676724, 708282182, 704874509,
  701453806, 698020172, 694573708, 691114512, 687642681, 684158314, 680661506, 677152354, 673630951, 670097393,
  666551773, 662994184, 659424717, 655843465, 652250517, 648645964, 645029896, 641402399, 637763564, 634113476,
  630452222, 626779888, 623096560, 619402322, 615697258, 611981451, 608254984, 604517939, 600770397, 597012438,
  593244144, 589465594, 585676866, 581878039, 578069190, 574250397, 570421735, 566583282, 562735112, 558877300,
  555009920, 551133046, 547246751, 543351107, 539446186, 535532060, 531608799, 527676473, 523735154, 519784908,
  515825806, 511857916, 507890026, 503922136, 499954246, 495986356, 492018466, 488050576, 484082686, 480114796,
  476146906, 472179016, 468211126, 464243236, 460275346, 456307456, 452339566, 448371676, 444403786, 440435896,
  436468006, 432500116, 428532226, 424564336, 420596446, 416628555, 412660664, 408692773, 404724882, 400756991,
  396789100, 392821209, 388853318, 384885427, 380917536, 376949645, 372981754, 369013863, 365045972, 361078081,
  357110190, 353142299, 349174408, 345206517, 341238626, 337270735, 333302844, 329334953, 325367062, 321399171,
  317431280, 313463389, 309495498, 305527607, 301559716, 297591825, 293623934, 289656043, 285688152, 281720261,
  277752370, 273784479, 269816588, 265848697, 261880806, 257912915, 253945024, 249977133, 246009242, 242041351,
  238073460, 234105569, 230137678, 226169787, 222201896, 218234005, 214266114, 210298223, 206330332, 202362441,
  198394550, 194426659, 190458768, 186490877, 182522986, 178555095, 174587204, 170619313, 166651422, 162683531,
  158715640, 154747749, 150779858, 146811967, 142844076, 138876185, 134908294, 130940403, 126972512, 123004621,
  119036730, 115068839, 111100948, 107133057, 103165166, 99197275, 95229384, 91261493, 87293602, 83325711,
  79357820, 75389929, 71422038, 67454147, 63486256, 59518365, 55550474, 51582583, 47614692, 43646801,
  39678910, 35711019, 31743128, 27775237, 23807346, 19839455, 15871564, 11903673, 7935782, 3967891,
  0]

private def u130 : List Nat :=
[0, 209279359, 417839139, 625679343, 832799973, 1039201031, 1244882520, 1449844443, 1654086802, 1857609602,
  2060412845, 2262496536, 2463860679, 2664505278, 2864430339, 3063635866, 3262121864, 3459888339, 3656935297, 3853262744,
  4048870686, 4243759130, 4437928083, 4631377551, 4824107541, 5016118061, 5207409118, 5397980720, 5587832874, 5776965588,
  5965378871, 6153072730, 6340047173, 6526302208, 6711837844, 6896654089, 7080750950, 7264128435, 7446786552, 7628725310,
  7809944715, 7990444775, 8170225497, 8349286888, 8527628955, 8705251704, 8882155141, 9058339271, 9233804099, 9408549629,
  9582575865, 9755882810, 9928470467, 10100338837, 10271487921, 10441917720, 10611628232, 10780619455, 10948891385, 11116444019,
  11283277351, 11449391373, 11614786077, 11779461452, 11943417487, 12106654168, 12269171480, 12430969406, 12592047929, 12752407030,
  12912046690, 13070966888, 13229167604, 13386648816, 13543410503, 13699452641, 13854775209, 14009378184, 14163261544, 14316425267,
  14468869330, 14620593711, 14771598389, 14921883343, 15071448552, 15220293996, 15368419655, 15515825512, 15662511548, 15808477746,
  15953724091, 16098250567, 16242057160, 16385143858, 16527510648, 16669157520, 16810084464, 16950291472, 17089778537, 17228545653,
  17366592816, 17503920023, 17640527272, 17776414563, 17911581896, 18046029275, 18179756703, 18312764186, 18445051731, 18576619347,
  18707467044, 18837594834, 18967002730, 19095690747, 19223658900, 19350907208, 19477435689, 19603244364, 19728333255, 19852702385,
  19976351778, 20099281461, 20221491460, 20342981804, 20463752522, 20583803646, 20703135206, 20821747235, 20939639766, 21056812834,
  21173266474, 21289000723, 21404015617, 21518311194, 21631887492, 21744744549, 21856882405, 21968301098, 22079000669, 22188981157,
  22298242602, 22406785044, 22514608523, 22621713079, 22728098751, 22833765578, 22938713598, 23042942849, 23146453368, 23249245192,
  23351318355, 23452672892, 23553308835, 23653226217, 23752425067, 23850905413, 23948667282, 24045710699, 24142035686, 24237642263,
  24332530447, 24426700254, 24520151696, 24612884782, 24704899519, 24796195908, 24886773949, 24976633637, 25065774963, 25154197913,
  25241902470, 25328888611, 25415156309, 25500705530, 25585536235, 25669648380, 25753041914, 25835716779, 25917672910, 25998910234,
  26079428672, 26159228136, 26238308528, 26316669743, 26394311664, 26471234165, 26547437109, 26622920347, 26697683717, 26771727045,
  26845050142, 26917652805, 26989534813, 27060695927, 27131135927, 27200854612, 27269851797, 27338127313, 27405681008, 27472512745,
  27538622408, 27604009892, 27668675106, 27732617974, 27795838434, 27858336437, 27920111948, 27981164945, 28041495418, 28101103368,
  28159988810, 28218151769, 28275592280, 28332310390, 28388306156, 28443579645, 28498130932, 28551960102, 28605067249, 28657452476,
  28709115891, 28760057613, 28810277766, 28859776482, 28908553899, 28956610162, 29003945422, 29050559834, 29096453559, 29141626763,
  29186079616, 29229812292, 29272824970, 29315117831, 29356691064, 29397544872, 29437679457, 29477095025, 29515791781, 29553769931,
  29591029681, 29627571237, 29663394805, 29698500594, 29732888812, 29766559665, 29799513356, 29831750086, 29863270053, 29894073451,
  29924160472, 29953531304, 29982186129, 30010125125, 30037348466, 30063856320, 30089648849, 30114726209, 30139088550, 30162736018,
  30185668752, 30207886884, 30229390536, 30250179821, 30270254843, 30289615698, 30308262470, 30326195234, 30343414053, 30359918978,
  30375710049, 30390787294, 30405150727, 30418800349, 30431736148, 30443958099, 30455466158, 30466260268, 30476340354, 30485706325,
  30494358072, 30502295468, 30509518368, 30516026605, 30521819993, 30526898325, 30531261372, 30534908883, 30537840582, 30540056168,
  30541555317, 30542337676, 30542402865, 30541750477, 30540380073, 30538291186, 30535483315, 30531955926, 30527708450, 30522740281,
  30517050775, 30510639246, 30503504968, 30495647169, 30487065033, 30477757694, 30467724235, 30456963685, 30445475016, 30433257138,
  30420308898, 30406629073, 30392216368, 30377069408, 30361186733, 30344566793, 30327207936, 30309108401, 30290266307, 30270679637,
  30250346221, 30229263715, 30207429564, 30184845892, 30161514866, 30137438534, 30112618782, 30087057544, 30060756715, 30033718874,
  30005945239, 29977437637, 29948197857, 29918227651, 29887528734, 29856102783, 29823951439, 29791076304, 29757478897, 29723160747,
  29688123344, 29652368140, 29615896550, 29578709951, 29540809634, 29502196900, 29462873011, 29422839191, 29382096626, 29340646413,
  29298489660, 29255627437, 29212060773, 29167790658, 29122818043, 29077143838, 29030768914, 28983694047, 28935920027, 28887447603,
  28838277482, 28788410330, 28737846771, 28686588061, 28634635974, 28581990875, 28528653199, 28474623223, 28419901178, 28364487370,
  28308381940, 28251584983, 28194097280, 28135918826, 28077049569, 28017489409, 27957238198, 27896295738, 27834661781, 27772336161,
  27709318526, 27645608474, 27581205548, 27516109377, 27450319394, 27383834977, 27316655591, 27248780499, 27180209347, 27110941424,
  27040975806, 26970311507, 26898947478, 26826882605, 26754115868, 26680646016, 26606471730, 26531591619, 26456004219, 26379708165,
  26302701841, 26224983551, 26146551520, 26067404152, 25987539641, 25906955690, 25825650333, 25743621415, 25660866511, 25577383416,
  25493169477, 25408222335, 25322539077, 25236116975, 25148953100, 25061044387, 24972387670, 24882979623, 24792816748, 24701895428,
  24610211894, 24517762216, 24424542313, 24330547885, 24235774636, 24140217876, 24043872707, 23946734010, 23848796431, 23750054364,
  23650501938, 23550132994, 23448941071, 23346919377, 23244060854, 23140357945, 23035802677, 22930386622, 22824100850, 22716935882,
  22608881629, 22499927322, 22390061464, 22279271637, 22167544435, 22054865307, 21941218356, 21826586097, 21710949087, 21594285483,
  21476570375, 21357774065, 21238502106, 21118762422, 20998541632, 20877820753, 20756607726, 20634899671, 20512787283, 20390096261,
  20266906891, 20143216162, 20019021020, 19894318371, 19769105076, 19643377954, 19517133778, 19390363374, 19263069328, 19135248273,
  19006896791, 18878011416, 18748588627, 18618618663, 18488104096, 18357041244, 18225426382, 18093255702, 17960518882, 17827218481,
  17693350535, 17558910988, 17423895732, 17288300592, 17152121324, 17015353613, 16877986144, 16740021390, 16601454814, 16462281796,
  16322497636, 16182097553, 16041164453, 15899766714, 15757722997, 15615042915, 15471706189, 15327707319, 15183056092, 15037731420,
  14891727509, 14745133477, 14597848130, 14449865288, 14301178675, 14151781854, 14001668269, 13850831242, 13699281071, 13546993594,
  13393961689, 13240178040, 13085653201, 12930361493, 12774295125, 12617464806, 12459843598, 12301480693, 12142329234, 11982360965,
  11821566880, 11659937701, 11497463932, 11334156683, 11169985042, 11004938729, 10839007202, 10672179582, 10504467180, 10335835981,
  10166274130, 9995769438, 9824343647, 9651967607, 9478575935, 9304209179, 9128840867, 8952433883, 8775014088, 8596521321,
  8416991006, 8236348747, 8054615746, 7871763211, 7687770319, 7502621161, 7316291463, 7128755747, 6939995117, 6749985938,
  6558703711, 6366124710, 6172216626, 5976975421, 5780345765, 5582295830, 5382792056, 5181798710, 4979277597, 4775188938,
  4569489177, 4362132889, 4153070735, 3942261269, 3729632627, 3515123010, 3298665390, 3080186246, 2859604888, 2636832890,
  2411771692, 2184315732, 1954333916, 1721685280, 1486207720, 1247711652, 1005974554, 760724766, 511630509, 258271318,
  0]

private def c169_out : List Nat :=
[0, 187726860, 374817646, 561272086, 747089911, 932270852, 1116814641, 1300721012, 1483989700, 1666620441,
  1848612973, 2029967034, 2210682365, 2390758707, 2570195801, 2748993392, 2927151223, 3104669040, 3281546590, 3457783620,
  3633379878, 3808335114, 3982649078, 4156321521, 4329352195, 4501740852, 4673487246, 4844591130, 5015052259, 5184870388,
  5354045272, 5522576668, 5690464331, 5857708019, 6024307488, 6190262496, 6355572799, 6520238155, 6684258322, 6847633056,
  7010362115, 7172445255, 7333882233, 7494672806, 7654816728, 7814313755, 7973163642, 8131366142, 8288921007, 8445827990,
  8602086841, 8757697310, 8912659145, 9066972093, 9220635899, 9373650306, 9526015056, 9677729889, 9828794542, 9979208750,
  10128972246, 10278084760, 10426546020, 10574355749, 10721513668, 10868019495, 11013872943, 11159073721, 11303621534, 11447516084,
  11590757065, 11733344168, 11875277078, 12016555472, 12157179023, 12297147394, 12436460242, 12575117236, 12713118061, 12850462419,
  12987150022, 13123180597, 13258553882, 13393269627, 13527327594, 13660727557, 13793469301, 13925552621, 14056977325, 14187743231,
  14317850167, 14447297973, 14576086497, 14704215599, 14831685147, 14958495021, 15084645108, 15210135306, 15334965520, 15459135667,
  15582645670, 15705495464, 15827684990, 15949214199, 16070083049, 16190291506, 16309839544, 16428727144, 16546954295, 16664520992,
  16781427237, 16897673039, 17013258414, 17128183385, 17242447980, 17356052234, 17468996187, 17581279887, 17692903386, 17803866741,
  17914170016, 18023813279, 18132796605, 18241120073, 18348783765, 18455787768, 18562132174, 18667817079, 18772842583, 18877208789,
  18980915806, 19083963744, 19186352717, 19288082844, 19389154244, 19489567042, 19589321364, 19688417339, 19786855098, 19884634774,
  19981756504, 20078220425, 20174026676, 20269175398, 20363666733, 20457500825, 20550677818, 20643197859, 20735061094, 20826267670,
  20916817735, 21006711436, 21095948921, 21184530339, 21272455837, 21359725562, 21446339664, 21532298298, 21617601617, 21702249774,
  21786242918, 21869581198, 21952264761, 22034293750, 22115668307, 22196388574, 22276454691, 22355866793, 22434625013, 22512729480,
  22590180319, 22666977651, 22743121595, 22818612263, 22893449765, 22967634205, 23041165682, 23114044291, 23186270122, 23257843258,
  23328763778, 23399031757, 23468647263, 23537610358, 23605921097, 23673579528, 23740585692, 23806939624, 23872641349, 23937690885,
  24002088242, 24065833421, 24128926415, 24191367207, 24253155771, 24314292071, 24374776062, 24434607689, 24493786884, 24552313571,
  24610187660, 24667409050, 24723977628, 24779893267, 24835155830, 24889765163, 24943721100, 24997023461, 25049672049, 25101666654,
  25153007049, 25203692990, 25253724216, 25303100448, 25351821390, 25399886725, 25447296118, 25494049212, 25540145631, 25585584975,
  25630366821, 25674490723, 25717956208, 25760762777, 25802909905, 25844397036, 25885223586, 25925388938, 25964892442, 26003733414,
  26041911132, 26079424835, 26116273721, 26152456943, 26187973608, 26222822772, 26257003438, 26290514549, 26323354986, 26355523560,
  26387019006, 26417839975, 26447985021, 26477452590, 26506240993, 26534351945, 26561787503, 26588549874, 26614640693, 26640061575,
  26664814089, 26688899808, 26712320287, 26735077059, 26757171637, 26778605488, 26799380085, 26819496880, 26838957305, 26857762772,
  26875914646, 26893414244, 26910262917, 26926462051, 26942012901, 26956916674, 26971174668, 26984788133, 26997758326, 27010086625,
  27021774188, 27032822124, 27043231551, 27053003623, 27062139416, 27070639985, 27078506363, 27085739564, 27092340580, 27098310413,
  27103650044, 27108360401, 27112442392, 27115896934, 27118724924, 27120927299, 27122504913, 27123458501, 27123788842, 27123496692,
  27122583340, 27121049036, 27118894503, 27116120442, 27112727533, 27108716432, 27104087773, 27098842168, 27092980206, 27086502418,
  27079409347, 27071701513, 27063379413, 27054443520, 27044894284, 27034732093, 27023957350, 27012570433, 27000571696, 26987961467,
  26974740012, 26960907611, 26946464518, 26931410962, 26915747146, 26899473247, 26882589416, 26865095777, 26846992387, 26828279318,
  26808956613, 26789024288, 26768482331, 26747330703, 26725569854, 26703200636, 26680222824, 26656636251, 26632440631, 26607635646,
  26582221039, 26556196430, 26529561405, 26502316081, 26474459976, 26445992573, 26416913322, 26387221637, 26356916898, 26325998448,
  26294465696, 26262317910, 26229554320, 26196174119, 26162176566, 26127560772, 26092325808, 26056470814, 26019994774, 25982896971,
  25945176414, 25906831950, 25867862380, 25828266458, 25788042888, 25747190448, 25705707739, 25663593311, 25620845660, 25577463225,
  25533444522, 25488787874, 25443491545, 25397553735, 25350972785, 25303746872, 25255873798, 25207351617, 25158178237, 25108351360,
  25057868854, 25006728243, 24954927276, 24902463275, 24849333702, 24795535864, 24741066961, 24685924115, 24630104321, 24573604441,
  24516421244, 24458551377, 24399991362, 24340737601, 24280786326, 24220133767, 24158775848, 24096708329, 24033926796, 23970426650,
  23906203092, 23841251115, 23775565484, 23709140726, 23641971107, 23574050681, 23505373111, 23435931732, 23365719519, 23294729054,
  23222952484, 23150381476, 23077007162, 23002820100, 22927810125, 22851966295, 22775276768, 22697728645, 22619307778, 22539998482,
  22459783181, 22378641873, 22296550462, 22214069510, 22131258856, 22048145746, 21964635759, 21880727092, 21796413656, 21711697876,
  21626577893, 21541051827, 21455117777, 21368769436, 21282009255, 21194835273, 21107245509, 21019237961, 20930806083, 20841943246,
  20752656492, 20662952948, 20572812003, 20482226798, 20391213880, 20299766358, 20207886771, 20115596808, 20022860694, 19929671285,
  19836031073, 19741947485, 19647408316, 19552411136, 19456953477, 19361032861, 19264646768, 19167797753, 19070483266, 18972695554,
  18874431961, 18775695075, 18676482208, 18576801279, 18476638907, 18375976104, 18274820810, 18173170140, 18071114788, 17968480450,
  17865347409, 17761712650, 17657573118, 17552925714, 17447767297, 17342094682, 17235904640, 17129187993, 17021947324, 16914179262,
  16805880386, 16697047226, 16587676258, 16477757717, 16367294171, 16256281935, 16144717280, 16032596393, 15919908949, 15806657503,
  15692838086, 15578446639, 15463479049, 15347931136, 15231798652, 15115077277, 14997755692, 14879836365, 14761314753, 14642186232,
  14522446097, 14402089561, 14281199525, 14159844362, 14037842728, 13915204229, 13791908580, 13667950276, 13543339097, 13418053949,
  13292089031, 13165533455, 13038286020, 12910340539, 12781690729, 12652330145, 12522252224, 12391450281, 12259934605, 12127681026,
  11994682414, 11860931444, 11726438661, 11591178377, 11455142792, 11318342605, 11180750868, 11042416763, 10903293421, 10763352575,
  10622585209, 10480982033, 10338533538, 10195250822, 10051102961, 9906079660, 9760170364, 9613364179, 9465672401, 9317061000,
  9167518104, 9017031507, 8865622934, 8713263217, 8559886953, 8405534672, 8250179879, 8093785438, 7936377186, 7777894939,
  7618374096, 7457740235, 7296014530, 7133168160, 6969180272, 6804034924, 6637707808, 6470173410, 6301412796, 6131402290,
  5960117349, 5787534202, 5613620490, 5438372122, 5261733712, 5083673369, 4904157469, 4723150206, 4540613308, 4356506909,
  4170787363, 3983409140, 3794322790, 3603486740, 3410828986, 3216287572, 3019795290, 2821278414, 2620656018, 2417839401,
  2212729677, 2005220894, 1795181480, 1582469873, 1366923204, 1148350863, 926528898, 701183499, 471979306, 238488691,
  0]

private def c170_out : List Nat :=
[0, 176714021, 352822940, 528326732, 703225375, 877518846, 1051207123, 1224290184, 1396768007, 1568640572,
  1739907857, 1910569842, 2080626507, 2250077831, 2418923794, 2587164376, 2754799557, 2921829317, 3088253635, 3254072492,
  3419285866, 3583893737, 3747896084, 3911292885, 4074084118, 4236269761, 4397849791, 4558824184, 4719192916, 4878955962,
  5038113296, 5196664892, 5354610721, 5511950755, 5668684965, 5824813319, 5980335785, 6135252330, 6289562918, 6443267513,
  6596366076, 6748858568, 6900744947, 7052025170, 7202699190, 7352766960, 7502228430, 7651083548, 7799332259, 7946974506,
  8094010229, 8240439364, 8386261846, 8531477606, 8676086572, 8820088667, 8963483813, 9106271926, 9248452919, 9390026701,
  9530993177, 9671352246, 9811103803, 9950247738, 10088783935, 10226712274, 10364032627, 10500744862, 10636848838, 10772344409,
  10907231420, 11041509708, 11175179103, 11308239424, 11440690501, 11572532173, 11703764291, 11834386717, 11964399324, 12093801992,
  12222594611, 12350777078, 12478349299, 12605311189, 12731662670, 12857403672, 12982534132, 13107053996, 13230963216, 13354261752,
  13476949571, 13599026646, 13720492958, 13841348493, 13961593244, 14081227211, 14200250399, 14318662819, 14436464489, 14553655433,
  14670235681, 14786205267, 14901564232, 15016312620, 15130450482, 15243977872, 15356894849, 15469201477, 15580897824, 15691983962,
  15802459967, 15912325920, 16021581905, 16130228009, 16238264323, 16345690943, 16452507967, 16558715496, 16664313634, 16769302488,
  16873682170, 16977452792, 17080614469, 17183167318, 17285111458, 17386447011, 17487174100, 17587292850, 17686803388, 17785705842,
  17884000342, 17981687018, 18078766002, 18175237428, 18271101429, 18366358140, 18461007695, 18555050230, 18648485880, 18741314781,
  18833537069, 18925152879, 19016162346, 19106565605, 19196362791, 19285554037, 19374139476, 19462119239, 19549493457, 19636262260,
  19722425774, 19807984127, 19892937442, 19977285843, 20061029453, 20144168399, 20226702805, 20308632793, 20389958481, 20470679984,
  20550797414, 20630310879, 20709220483, 20787526330, 20865228519, 20942327144, 21018822296, 21094714061, 21170002519, 21244687745,
  21318769809, 21392248777, 21465124709, 21537397658, 21609067672, 21680134793, 21750599057, 21820460493, 21889719124, 21958374967,
  22026428033, 22093878325, 22160725838, 22226970561, 22292612472, 22357651543, 22422087736, 22485921006, 22549151297, 22611778543,
  22673802671, 22735223597, 22796041226, 22856255453, 22915866163, 22974873230, 23033276516, 23091075871, 23148271133, 23204862127,
  23260848667, 23316230551, 23371007566, 23425179482, 23478746057, 23531707033, 23584062136, 23635811077, 23686953550, 23737489232,
  23787417782, 23836738841, 23885452031, 23933556955, 23981053196, 24027940315, 24074217853, 24119885328, 24164942233, 24209388038,
  24253222186, 24296444095, 24339053154, 24381048724, 24422430134, 24463196684, 24503347638, 24542882226, 24581799641, 24620099036,
  24657779523, 24694840170, 24731279998, 24767097978, 24802293026, 24836864001, 24870809699, 24904128846, 24936820093, 24968882006,
  25000313056, 25031111607, 25061275890, 25090807354, 25119707430, 25147977894, 25175620669, 25202637113, 25229028566, 25254796322,
  25279941684, 25304465936, 25328370342, 25351656148, 25374324557, 25396376777, 25417813999, 25438637395, 25458848118, 25478447276,
  25497435931, 25515815181, 25533586159, 25550749870, 25567307272, 25583259417, 25598607308, 25613351958, 25627494502, 25641035857,
  25653976893, 25666318490, 25678061565, 25689206959, 25699755494, 25709707972, 25719065177, 25727827871, 25735996829, 25743572805,
  25750556504, 25756948610, 25762749819, 25767960807, 25772582293, 25776614912, 25780059185, 25782915675, 25785184926, 25786868012,
  25787964975, 25788476330, 25788402570, 25787744167, 25786501573, 25784675219, 25782265513, 25779272844, 25775697543, 25771539954,
  25766800401, 25761479185, 25755576584, 25749092854, 25742028193, 25734382813, 25726156901, 25717350623, 25707964121, 25697997476,
  25687450782, 25676324110, 25664617508, 25652330997, 25639464575, 25626018215, 25611991864, 25597385403, 25582198728, 25566431709,
  25550084191, 25533155990, 25515646896, 25497557188, 25478887545, 25459637575, 25439806947, 25419395210, 25398401884, 25376826551,
  25354668669, 25331927666, 25308603498, 25284695526, 25260203078, 25235125448, 25209461898, 25183211655, 25156373911, 25128947924,
  25100932813, 25072327661, 25043131513, 25013343482, 24982962535, 24951987599, 24920417671, 24888251594, 24855488508, 24822127283,
  24788166628, 24753605207, 24718441638, 24682674490, 24646302406, 24609323856, 24571737258, 24533540977, 24494733323, 24455312683,
  24415277253, 24374625171, 24333354512, 24291463492, 24248950166, 24205812214, 24162047569, 24117654020, 24072629151, 24026970713,
  23980676114, 23933742987, 23886168542, 23837950128, 23789084941, 23739570070, 23689402529, 23638579205, 23587096855, 23534952142,
  23482141609, 23428661677, 23374508647, 23319678651, 23264167821, 23207971985, 23151086808, 23093507783, 23035230218, 22976249225,
  22916559709, 22856156349, 22795033587, 22733185607, 22670606383, 22607289500, 22543228217, 22478415437, 22412843672, 22346505000,
  22279391026, 22211492821, 22142800886, 22073305005, 22002994187, 21931856550, 21859879159, 21787047838, 21713346884, 21638758714,
  21563263333, 21486836677, 21410022220, 21332818222, 21255284522, 21177448366, 21099215333, 21020583619, 20941547137, 20862108311,
  20782265282, 20702016169, 20621359073, 20540287686, 20458804459, 20376907431, 20294594621, 20211864027, 20128709103, 20045123220,
  19961113420, 19876686830, 19791822839, 19706514588, 19620778624, 19534608056, 19448005423, 19360992414, 19273533254, 19185620799,
  19097257541, 19008450907, 18919188692, 18829468466, 18739287761, 18648644099, 18557534960, 18465962899, 18373925366, 18281414608,
  18188427969, 18094968037, 18001032123, 17906628148, 17811742729, 17716356880, 17620478539, 17524104823, 17427326425, 17329969041,
  17232112954, 17133755149, 17034892571, 16935522121, 16835640658, 16735244997, 16634331909, 16532892215, 16430928500, 16328437392,
  16225415470, 16121859263, 16017765249, 15913123661, 15807937069, 15702201787, 15595914086, 15489070153, 15381659663, 15273685171,
  15165142708, 15056028214, 14946337577, 14836066618, 14725211088, 14613766667, 14501722036, 14389079663, 14275835005, 14161983438,
  14047520257, 13932440675, 13816827593, 13700749384, 13584024704, 13466663159, 13348644464, 13229963113, 13110628888, 12990620693,
  12869932729, 12748654106, 12626683625, 12504015098, 12380642242, 12256558612, 12131757645, 12006232656, 11879993934, 11753017309,
  11625295650, 11496821633, 11367605804, 11237622474, 11106863843, 10975340610, 10843025826, 10709968675, 10576122287, 10441458395,
  10305967982, 10169641759, 10032470218, 9894464456, 9755593549, 9615847202, 9475214860, 9333685629, 9191270804, 9047936357,
  8903670415, 8758460772, 8612329153, 8465246389, 8317147079, 8168071751, 8017993912, 7866876425, 7714745127, 7561539834,
  7407295945, 7251939038, 7095490287, 6937920871, 6779209937, 6619341542, 6458291379, 6296033935, 6132550274, 5967816721,
  5801808734, 5634502541, 5465865782, 5295894368, 5124532912, 4951749523, 4777510577, 4601780268, 4424520324, 4245690879,
  4065248286, 3883147017, 3699337621, 3513778525, 3326397725, 3137133265, 2945917937, 2752678015, 2557332573, 2359792910,
  2159960139, 1957728310, 1752965850, 1545531197, 1335261481, 1121966094, 905421083, 685352638, 461425399, 233211738,
  0]

private def c171_out : List Nat :=
[0, 174892670, 349186953, 522882848, 695980354, 868479470, 1040380196, 1211682531, 1382386474, 1552492026,
  1721999185, 1890907951, 2059218324, 2226930302, 2394043885, 2560559071, 2726475858, 2891794244, 3056514227, 3220635804,
  3384158972, 3547083727, 3709410064, 3871137977, 4032267461, 4192798508, 4352731111, 4512065261, 4670800948, 4828938161,
  4986476888, 5143417116, 5299758830, 5455502015, 5610646652, 5765192723, 5919140208, 6072489084, 6225239327, 6377390910,
  6528943806, 6679897985, 6830253414, 6980010059, 7129167883, 7277726846, 7425686906, 7573048018, 7719810135, 7865973206,
  8011537176, 8156501989, 8300867583, 8444633895, 8587800856, 8730368394, 8872336434, 9013704894, 9154473690, 9294642732,
  9434211926, 9573181172, 9711550364, 9849319392, 9986488138, 10123056479, 10259024284, 10394391417, 10529157732, 10663323076,
  10796887288, 10929850196, 11062211639, 11193971464, 11325129529, 11455685704, 11585639868, 11714991909, 11843741721, 11971889208,
  12099434281, 12226376859, 12352716868, 12478454242, 12603588922, 12728120857, 12852050002, 12975376319, 13098099776, 13220220349,
  13341738018, 13462652772, 13582964604, 13702673514, 13821779506, 13940282592, 14058182788, 14175480117, 14292174607, 14408266291,
  14523755207, 14638641398, 14752924910, 14866605796, 14979684111, 15092159915, 15204033272, 15315304250, 15425972922, 15536039362,
  15645503650, 15754365868, 15862626101, 15970284439, 16077340975, 16183795803, 16289649021, 16394900729, 16499551032, 16603600035,
  16707047845, 16809894572, 16912140328, 17013785226, 17114829381, 17215272909, 17315115929, 17414358561, 17513000924, 17611043141,
  17708485334, 17805327627, 17901570144, 17997213009, 18092256347, 18186700283, 18280544943, 18373790452, 18466436935, 18558484516,
  18649933320, 18740783471, 18831035092, 18920688305, 19009743231, 19098199991, 19186058704, 19273319487, 19359982455, 19446047724,
  19531515405, 19616385609, 19700658447, 19784334034, 19867412482, 19949893899, 20031778391, 20113066060, 20193757005, 20273851321,
  20353349100, 20432250432, 20510555403, 20588264094, 20665376583, 20741892941, 20817813236, 20893137530, 20967865880, 21041998337,
  21115534948, 21188475753, 21260820786, 21332570076, 21403723644, 21474281507, 21544243674, 21613610148, 21682380927, 21750556000,
  21818135349, 21885118948, 21951506763, 22017298751, 22082494862, 22147095036, 22211099204, 22274507288, 22337319200, 22399534842,
  22461154107, 22522176876, 22582603021, 22642432403, 22701664870, 22760300260, 22818338398, 22875779096, 22932622154, 22988867359,
  23044514484, 23099563287, 23154013513, 23207864892, 23261117138, 23313769950, 23365823009, 23417275981, 23468128513, 23518380234,
  23568030756, 23617079669, 23665526545, 23713370935, 23760612369, 23807250354, 23853284373, 23898713885, 23943538325, 23987757099,
  24031369588, 24074375143, 24116773086, 24158562706, 24199743260, 24240313970, 24280274021, 24319622559, 24358358689, 24396481473,
  24433989926, 24470883013, 24507159646, 24542818679, 24577858904, 24612279045, 24646077750, 24679253585, 24711805020, 24743730420,
  24775028018, 24805699227, 24835745443, 24865168042, 24893968744, 24922149416, 24949711364, 24976655874, 25002984190, 25028697562,
  25053797223, 25078284387, 25102160251, 25125425966, 25148082692, 25170131570, 25191573724, 25212410258, 25232642233, 25252270664,
  25271296601, 25289721130, 25307545210, 25324769755, 25341395770, 25357424213, 25372856052, 25387692376, 25401934059, 25415581927,
  25428636817, 25441099603, 25452971084, 25464252039, 25474943229, 25485045395, 25494559260, 25503485557, 25511825000, 25519578254,
  25526745963, 25533328785, 25539327355, 25544742354, 25549574379, 25553823912, 25557491480, 25560577589, 25563083273, 25565008540,
  25566353868, 25567119715, 25567306517, 25566914691, 25565944632, 25564396714, 25562271291, 25559568661, 25556289135, 25552433002,
  25548000530, 25542991964, 25537407529, 25531247390, 25524511727, 25517200697, 25509314434, 25500853049, 25491816592, 25482205128,
  25472018698, 25461257319, 25449920984, 25438009662, 25425523296, 25412461806, 25398825045, 25384612882, 25369825159, 25354461693,
  25338522275, 25322006668, 25304915121, 25287248282, 25269005736, 25250187124, 25230791973, 25210819778, 25190270097, 25169142365,
  25147435987, 25125150893, 25102286421, 25078841878, 25054816536, 25030209636, 25005020384, 24979247951, 24952891573, 24925950351,
  24898423347, 24870309588, 24841608166, 24812318030, 24782438089, 24751967321, 24720904552, 24689248902, 24656999223, 24624154209,
  24590712507, 24556672719, 24522033399, 24486793175, 24450950501, 24414503781, 24377451366, 24339791554, 24301522717, 24262643039,
  24223150645, 24183043599, 24142320104, 24100978203, 24059015568, 24016430120, 23973219640, 23929381702, 23884914048, 23839814079,
  23794079419, 23747707271, 23700694978, 23653039730, 23604738612, 23555788631, 23506186671, 23455929485, 23405013734, 23353435960,
  23301192581, 23248279898, 23194694044, 23140431150, 23085487047, 23029857403, 22973537715, 22916523297, 22858809267, 22800390538,
  22741261797, 22681417496, 22620851831, 22559558788, 22497531967, 22434764644, 22371249741, 22306979790, 22241946894, 22176142682,
  22109558255, 22042184146, 21974010175, 21905025391, 21835217958, 21764574992, 21693082375, 21620724471, 21547483775, 21473340382,
  21398270343, 21322814234, 21246970324, 21170736873, 21094173720, 21017308111, 20940045625, 20862384458, 20784318523, 20705850244,
  20626977762, 20547699196, 20468012647, 20387911807, 20307399127, 20226472646, 20145130383, 20063370336, 19981185959, 19898570623,
  19815531370, 19732075327, 19648181883, 19563844179, 19479078762, 19393878741, 19308246655, 19222204193, 19135715580, 19048773672,
  18961380961, 18873544874, 18785253206, 18696503527, 18607293369, 18517620254, 18427481662, 18336880148, 18245813162, 18154272951,
  18062256859, 17969767474, 17876802107, 17783368679, 17689453807, 17595038505, 17500130711, 17404727542, 17308919691, 17212532854,
  17115647314, 17018260056, 16920368025, 16821968122, 16723057206, 16623632092, 16523689551, 16423220404, 16322227236, 16220706675,
  16118655300, 16016069640, 15912946173, 15809275132, 15705059087, 15600294352, 15494977198, 15389103812, 15282663869, 15175659924,
  15068088008, 14959944061, 14851223971, 14741923559, 14632038576, 14521564702, 14410490618, 14298818792, 14186544681, 14073663661,
  13960171027, 13846061992, 13731419457, 13616311795, 13500557662, 13384166664, 13267118516, 13149407712, 13031044034, 12912006386,
  12792288969, 12671980893, 12550980959, 12429282979, 12306880670, 12183767587, 12059937167, 11935382725, 11810114550, 11684108472,
  11557357360, 11429853890, 11301608608, 11172595825, 11042807741, 10912255055, 10780910818, 10648824214, 10515948373, 10382255028,
  10247735162, 10112379486, 9976178492, 9839143277, 9701242917, 9562467117, 9422805322, 9282246638, 9140802360, 8998438460,
  8855143065, 8710903969, 8565742897, 8419630680, 8272501917, 8124397136, 7975289844, 7825142904, 7673982153, 7521747407,
  7368474065, 7214087705, 7058609501, 6902010632, 6744270245, 6585372397, 6425292781, 6264005884, 6101492770, 5937729764,
  5772692324, 5606356678, 5438690466, 5269689599, 5099298690, 4927485848, 4754217449, 4579457687, 4403168290, 4225309392,
  4045837346, 3864706624, 3681867775, 3497279226, 3310868973, 3122575060, 2932330279, 2740060904, 2545686009, 2349116893,
  2150254669, 1948993387, 1745201474, 1538737368, 1329438199, 1117113359, 901538895, 682440997, 459484305, 232241191,
  0]

private def c172_m0 : List Nat :=
[0, 172795258, 344999266, 516612050, 687633634, 858064043, 1027903301, 1197151432, 1365808460, 1533874409,
  1701349301, 1868233159, 2034526005, 2200227860, 2365338744, 2529858678, 2693787681, 2857125771, 3019872966, 3182029283,
  3343594737, 3504569343, 3664953115, 3824746065, 3983948205, 4142559544, 4300580091, 4458009853, 4614848835, 4771097042,
  4926754476, 5081821138, 5236297027, 5390182139, 5543476470, 5696180012, 5848292756, 5999814691, 6150745803, 6301086075,
  6450835488, 6599994021, 6748561649, 6896538345, 7043924079, 7190718817, 7336922522, 7482535154, 7627556669, 7771987019,
  7915826153, 8059074015, 8201730546, 8343795681, 8485269351, 8626151483, 8766441997, 8906140810, 9045247832, 9183762967,
  9321686114, 9459017165, 9595756005, 9731902511, 9867456554, 10002417997, 10136786692, 10270562484, 10403745225, 10536334777,
  10668331010, 10799733803, 10930543044, 11060758634, 11190380480, 11319408498, 11447842610, 11575682747, 11702928846, 11829580851,
  11955638714, 12081102393, 12205971853, 12330247064, 12453928005, 12577014659, 12699507016, 12821405071, 12942708826, 13063418288,
  13183533469, 13303054386, 13421981062, 13540313526, 13658051810, 13775195953, 13891745998, 14007701993, 14123063990, 14237832046,
  14352006221, 14465586579, 14578573189, 14690966122, 14802765453, 14913971262, 15024583630, 15134602643, 15244028389, 15352860960,
  15461100450, 15568746956, 15675800578, 15782261419, 15888129582, 15993405174, 16098088306, 16202179088, 16305677633, 16408584056,
  16510898472, 16612620998, 16713751753, 16814290858, 16914238433, 17013594600, 17112359482, 17210533202, 17308115884, 17405107653,
  17501508634, 17597318951, 17692538730, 17787168096, 17881207173, 17974656086, 18067514959, 18159783915, 18251463077, 18342552566,
  18433052504, 18522963010, 18612284202, 18701016198, 18789159114, 18876713063, 18963678157, 19050054506, 19135842219, 19221041401,
  19305652159, 19389674602, 19473108836, 19555954965, 19638213089, 19719883303, 19800965701, 19881460371, 19961367398, 20040686866,
  20119418854, 20197563436, 20275120682, 20352090657, 20428473420, 20504269025, 20579477522, 20654098954, 20728133359, 20801580769,
  20874441210, 20946714701, 21018401256, 21089500882, 21160013579, 21229939341, 21299278157, 21368030007, 21436194863, 21503772690,
  21570763443, 21637167071, 21702983513, 21768212700, 21832854553, 21896908983, 21960375892, 22023255173, 22085546708, 22147250369,
  22208366016, 22268893501, 22328832662, 22388183326, 22446945307, 22505118408, 22562702418, 22619697112, 22676102254, 22731917593,
  22787142862, 22841777781, 22895822054, 22949275369, 23002137398, 23054407795, 23106086198, 23157172227, 23207665482, 23257565545,
  23306871977, 23355584320, 23403702093, 23451224794, 23498151898, 23544482854, 23590217087, 23635353996, 23679892952, 23723833298,
  23767174347, 23809915380, 23852055647, 23893594362, 23934530702, 23974863807, 24014592776, 24053716663, 24092234478, 24130145180,
  24167447677, 24204140818, 24240223392, 24275694118, 24310551643, 24344794531, 24378421251, 24411430168, 24443819517, 24475590665,
  24506744962, 24537283739, 24567208310, 24596520330, 24625221601, 24653313367, 24680796853, 24707673243, 24733943727, 24759609477,
  24784671649, 24809131380, 24832989764, 24856247902, 24878906879, 24900967760, 24922431594, 24943299386, 24963572095, 24983250716,
  25002336280, 25020829691, 25038731810, 25056043588, 25072765930, 25088899751, 25104446087, 25119405760, 25133779545, 25147568227,
  25160772630, 25173393503, 25185431575, 25196887558, 25207762144, 25218056007, 25227769832, 25236904285, 25245459984, 25253437526,
  25260837521, 25267660559, 25273907274, 25279578217, 25284673827, 25289194585, 25293140952, 25296513916, 25299313444, 25301539971,
  25303193911, 25304275659, 25304785588, 25304724052, 25304091384, 25302887896, 25301113845, 25298769502, 25295855116, 25292370915,
  25288317106, 25283693873, 25278501344, 25272739660, 25266408940, 25259509280, 25252040755, 25244003378, 25235397177, 25226222157,
  25216478299, 25206165561, 25195283876, 25183833153, 25171813278, 25159224069, 25146065361, 25132336964, 25118038661, 25103170210,
  25087731342, 25071722272, 25055143610, 25037994909, 25020275781, 25001985722, 24983124199, 24963690738, 24943684746, 24923105599,
  24901953196, 24880226847, 24857925831, 24835049393, 24811596747, 24787567073, 24762959515, 24737773284, 24712007454, 24685661064,
  24658733114, 24631222673, 24603128665, 24574449975, 24545185558, 24515334217, 24484895048, 24453866880, 24422248384, 24390038187,
  24357234870, 24323836967, 24289843085, 24255251658, 24220061071, 24184269656, 24147875692, 24110877534, 24073273347, 24035061240,
  23996239260, 23956805592, 23916758263, 23876094931, 23834813502, 23792911742, 23750387212, 23707237639, 23663460413, 23619053145,
  23574013027, 23528337390, 23482023413, 23435068171, 23387468663, 23339221764, 23290324219, 23240772682, 23190563687, 23139693648,
  23088158861, 23035955454, 22983079555, 22929526992, 22875293433, 22820374374, 22764765129, 22708460819, 22651456359, 22593746441,
  22535325523, 22476187808, 22416327291, 22355737583, 22294411971, 22232343392, 22169524395, 22105947101, 22041603162, 21976483703,
  21910579285, 21843879758, 21776374210, 21708050843, 21638896821, 21568898081, 21498039048, 21426302290, 21353667988, 21280112302,
  21206172251, 21131846131, 21057132210, 20982028748, 20906595584, 20830859964, 20754727466, 20678196288, 20601260342, 20523922052,
  20446179559, 20368030982, 20289474422, 20210503570, 20131120878, 20051324386, 19971112111, 19890482052, 19809427664, 19727942316,
  19646033052, 19563706998, 19480943543, 19397735828, 19314100400, 19230030368, 19145528270, 19060615797, 18975257173, 18889445254,
  18803182532, 18716476434, 18629314755, 18541695065, 18453614896, 18365071770, 18276063167, 18186591641, 18096654644, 18006244422,
  17915358319, 17823998923, 17732163545, 17639860106, 17547075223, 17453789910, 17360012105, 17265738925, 17171061062, 17075804213,
  16980048662, 16883791393, 16787029351, 16689759437, 16591978510, 16493683385, 16394870833, 16295531675, 16195668496, 16095277923,
  15994356537, 15892900866, 15790907388, 15688366336, 15585280279, 15481645532, 15377458366, 15272714969, 15167405014, 15061531057,
  14955089130, 14848075172, 14740485071, 14632314648, 14523559654, 14414215769, 14304271673, 14193729836, 14082585714, 13970834683,
  13858472038, 13745492992, 13631980446, 13518002773, 13403378628, 13288117619, 13172199460, 13055618645, 12938384955, 12820477296,
  12701889868, 12582711781, 12462841836, 12342273845, 12221001525, 12099018431, 11976318000, 11852893546, 11728755360, 11603879270,
  11478258147, 11351884666, 11224769373, 11096886579, 10968228484, 10838805786, 10708591538, 10577634923, 10445889070, 10313325714,
  10179935837, 10045710150, 9910639145, 9774733919, 9637963548, 9500317737, 9361785931, 9222357235, 9082042946, 8940809034,
  8798643627, 8655534520, 8511503437, 8366521209, 8220522435, 8073547643, 7925570340, 7776553389, 7626522627, 7475417869,
  7323274515, 7170018144, 7015669928, 6860201048, 6703590649, 6545822790, 6386873163, 6226716255, 6065333130, 5902700113,
  5738792661, 5573587004, 5407050781, 5239179903, 5069918982, 4899236129, 4727097718, 4553467945, 4378308536, 4201579627,
  4023237570, 3843236837, 3661527976, 3478069416, 3292789152, 3105625227, 2916510435, 2725371049, 2532126143, 2336687016,
  2138954781, 1938823487, 1736161563, 1530827446, 1322658266, 1111463415, 897018939, 679051030, 457224327, 231111202,
  0]

private def c172_out : List Nat :=
[0, 172790734, 344990234, 516598525, 687615632, 858041580, 1027876394, 1197120098, 1365772715, 1533834269,
  1701304783, 1868184280, 2034472781, 2200170308, 2365276882, 2529792522, 2693717248, 2857051079, 3019794032, 3181946124,
  3343507371, 3504477788, 3664857388, 3824646184, 3983844187, 4142451407, 4300467852, 4457893530, 4614728447, 4770972607,
  4926626012, 5081688663, 5236160559, 5390041697, 5543332071, 5696031675, 5848140500, 5999658534, 6150585763, 6300922171,
  6450667740, 6599822447, 6748386268, 6896359176, 7043741141, 7190532129, 7336732103, 7482341023, 7627358845, 7771785521,
  7915621001, 8058865228, 8201518143, 8343579681, 8485049774, 8625928348, 8766215325, 8905910620, 9045014143, 9183525800,
  9321445488, 9458773100, 9595508521, 9731651628, 9867202292, 10002160375, 10136525731, 10270298204, 10403477646, 10536063919,
  10668056894, 10799456448, 10930262471, 11060474863, 11190093531, 11319118391, 11447549366, 11575386386, 11702629389, 11829278319,
  11955333127, 12080793771, 12205660217, 12329932435, 12453610403, 12576694105, 12699183531, 12821078676, 12942379541, 13063086133,
  13183198465, 13302716554, 13421640423, 13539970100, 13657705618, 13774847016, 13891394337, 14007347629, 14122706944, 14237472338,
  14351643872, 14465221610, 14578205621, 14690595976, 14802392750, 14913596022, 15024205875, 15134222394, 15243645667, 15352475785,
  15460712843, 15568356938, 15675408170, 15781866641, 15887732456, 15993005720, 16097686545, 16201775042, 16305271323, 16408175502,
  16510487695, 16612208019, 16713336593, 16813873537, 16913818972, 17013173020, 17111935804, 17210107447, 17307688073, 17404677807,
  17501076773, 17596885096, 17692102902, 17786730315, 17880767460, 17974214462, 18067071445, 18159338531, 18251015844, 18342103505,
  18432601635, 18522510354, 18611829780, 18700560031, 18788701221, 18876253465, 18963216875, 19049591561, 19135377630, 19220575189,
  19305184344, 19389205205, 19472637878, 19555482466, 19637739069, 19719407783, 19800488701, 19880981912, 19960887500, 20040205549,
  20118936138, 20197079341, 20274635228, 20351603864, 20427985308, 20503779615, 20578986833, 20653607007, 20727640174, 20801086365,
  20873945607, 20946217920, 21017903316, 21089001803, 21159513381, 21229438044, 21298775780, 21367526570, 21435690386, 21503267192,
  21570256944, 21636659591, 21702475071, 21767703315, 21832344245, 21896397771, 21959863796, 22022742212, 22085032902, 22146735736,
  22207850577, 22268377274, 22328315666, 22387665580, 22446426831, 22504599220, 22562182537, 22619176558, 22675581046, 22731395750,
  22786620403, 22841254725, 22895298419, 22948751174, 23001612662, 23053882537, 23105560437, 23156645981, 23207138770, 23257038385,
  23306344388, 23355056320, 23403173701, 23450696028, 23497622776, 23543953394, 23589687308, 23634823916, 23679362589, 23723302670,
  23766643472, 23809384277, 23851524333, 23893062855, 23933999021, 23974331970, 24014060800, 24053184566, 24091702278, 24129612895,
  24166915324, 24203608415, 24239690956, 24275161668, 24310019196, 24344262104, 24377888862, 24410897834, 24443287255, 24475058493,
  24506212896, 24536751797, 24566676509, 24595988686, 24624690131, 24652782088, 24680265782, 24707142396, 24733413120, 24759079127,
  24784141572, 24808601592, 24832460281, 24855718740, 24878378054, 24900439288, 24921903491, 24942771666, 24963044774, 24982723809,
  25001809802, 25020303658, 25038206237, 25055518490, 25072241322, 25088375648, 25103922504, 25118882711, 25133257044, 25147046289,
  25160251270, 25172872735, 25184911414, 25196368017, 25207243238, 25217537750, 25227252238, 25236387367, 25244943755, 25252922000,
  25260322712, 25267146481, 25273393940, 25279065641, 25284162021, 25288683562, 25292630726, 25296004500, 25298804851, 25301032214,
  25302687003, 25303769612, 25304280415, 25304219765, 25303587996, 25302385419, 25300612292, 25298268885, 25295355447, 25291872207,
  25287819370, 25283197122, 25278005590, 25272244915, 25265915215, 25259016588, 25251549107, 25243512785, 25234907651, 25225733709,
  25215990941, 25205679304, 25194798732, 25183349133, 25171330392, 25158742329, 25145584778, 25131857549, 25117560425, 25102693164,
  25087255496, 25071247637, 25054670197, 25037522729, 25019804844, 25001516038, 24982655778, 24963223591, 24943218883, 24922641031,
  24901489932, 24879764898, 24857465206, 24834590103, 24811138802, 24787110482, 24762504289, 24737319432, 24711554986, 24685209989,
  24658283442, 24630774413, 24602681827, 24574004569, 24544741593, 24514891702, 24484453992, 24453427292, 24421810274, 24389601564,
  24356799743, 24323403345, 24289410976, 24254821072, 24219632016, 24183842141, 24147449726, 24110453125, 24072850504, 24034639971,
  23995819574, 23956387498, 23916341769, 23875680045, 23834400233, 23792500098, 23749977202, 23706829271, 23663053695, 23618648085,
  23573609632, 23527935669, 23481623374, 23434669822, 23387072012, 23338826819, 23289930987, 23240381170, 23190173904, 23139305601,
  23087772557, 23035570901, 22982696761, 22929145964, 22874914178, 22819996899, 22764389442, 22708086927, 22651084269, 22593376161,
  22534957060, 22475821169, 22415962483, 22355374613, 22294050847, 22231984121, 22169166983, 22105591555, 22041249489, 21976131910,
  21910229378, 21843531744, 21776028095, 21707706635, 21638554526, 21568557705, 21497700598, 21425965772, 21353333409, 21279779668,
  21205841563, 21131517388, 21056805412, 20981703895, 20906272676, 20830539001, 20754408449, 20677879216, 20600945215, 20523608870,
  20445868322, 20367721690, 20289167075, 20210198169, 20130817423, 20051022876, 19970812547, 19890184434, 19809131991, 19727648589,
  19645741270, 19563417161, 19480655651, 19397449881, 19313816398, 19229748311, 19145248159, 19060337631, 18974980952, 18889170978,
  18802910201, 18716206048, 18629046314, 18541428569, 18453350345, 18364809164, 18275802506, 18186332926, 18096397874, 18005989597,
  17915105439, 17823747988, 17731914555, 17639613061, 17546830123, 17453546755, 17359770895, 17265499660, 17170823743, 17075568840,
  16979815234, 16883559910, 16786799813, 16689531844, 16591752862, 16493459682, 16394649075, 16295311862, 16195450628, 16095062001,
  15994142560, 15892688834, 15790697301, 15688158194, 15585074083, 15481441282, 15377256062, 15272514610, 15167206601, 15061334590,
  14954894608, 14847882595, 14740294439, 14632125961, 14523372912, 14414030972, 14304088822, 14193548930, 14082406753, 13970657667,
  13858296967, 13745319866, 13631809265, 13517833537, 13403211338, 13287952274, 13172036060, 13055457190, 12938225446, 12820319732,
  12701734249, 12582558107, 12462690107, 12342124061, 12220853686, 12098872537, 11976174051, 11852751543, 11728615302, 11603741158,
  11478121980, 11351750444, 11224637096, 11096756247, 10968100097, 10838679345, 10708467042, 10577512372, 10445768465, 10313207054,
  10179819122, 10045595380, 9910526320, 9774623039, 9637854613, 9500210747, 9361680886, 9222254136, 9081941792, 8940709826,
  8798546365, 8655439203, 8511410065, 8366429782, 8220432953, 8073460106, 7925484748, 7776469742, 7626440925, 7475338113,
  7323196705, 7169942279, 7015596009, 6860129074, 6703520621, 6545754707, 6386807025, 6226652062, 6065270882, 5902639810,
  5738734304, 5573530592, 5406996314, 5239127381, 5069868406, 4899187498, 4727051033, 4553423205, 4378265742, 4201538778,
  4023198666, 3843199878, 3661492963, 3478036348, 3292758029, 3105596050, 2916483203, 2725345762, 2532102801, 2336665619,
  2138935329, 1938805981, 1736146002, 1530813830, 1322646595, 1111453689, 897011159, 679045195, 457220437, 231109257,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 580 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 450 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 100335555 101113350 1000000 tailC_130_1024 450 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 303490654104 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    303490654104 * 777795 ^ 100 ≤ 4 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 4 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 580, (runPrimalTours 580 130 1024 100 (gsInitList180 580)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 580) (b := 130) (epsP := 1024) (s_sub_b := 450) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 100335555) (bp := 101113350) (p := 777795) (q := 1000000)
    (D := 1000000000) (A := 303490654104) (B := 4) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 580 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 411) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 580 170 44000 4 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 410) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 580 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 409) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 580 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 408) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 580 172 44000 7 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 408) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 580 172 44000 21 c171_out = c172_out := by
  have ha0 : runPrimalTours 580 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 580 172 44000 21 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 580 172 44000 t c171_out) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 580 172 44000 14 7 c171_out).trans
        ((congrArg (runPrimalTours 580 172 44000 7) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 580 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 580 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 172790580 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 580 W14_D_FIN W14_EPS_172 (runCone 580 w14OuterCone c172_out) = 172790580 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 172790580 D24 (1723558 * 1723558) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 580 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 580 580 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 580 580 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 580, (gsSchedUQ24_180 580 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 580 w14OuterStages = (runPrimalTours 580 172 W14_EPS_172 21 (runPrimalTours 580 171 W14_EPS_172 2 (runPrimalTours 580 170 W14_EPS_172 4 (runPrimalTours 580 169 W14_EPS_172 3 (runPrimalTours 580 130 W14_EPS_PRE 100 (gsInitList180 580)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 580 w14OuterStages = (runPrimalTours 580 172 44000 21 (runPrimalTours 580 171 44000 2 (runPrimalTours 580 170 44000 4 (runPrimalTours 580 169 44000 3 (runPrimalTours 580 130 1024 100 (gsInitList180 580)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 580, (runPrimalTours 580 169 44000 3 (runPrimalTours 580 130 1024 100 (gsInitList180 580))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 580, (runPrimalTours 580 170 44000 4 (runPrimalTours 580 169 44000 3 (runPrimalTours 580 130 1024 100 (gsInitList180 580)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h1 r hr
  have h3 : ∀ r ≤ 580, (runPrimalTours 580 171 44000 2 (runPrimalTours 580 170 44000 4 (runPrimalTours 580 169 44000 3 (runPrimalTours 580 130 1024 100 (gsInitList180 580))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 580 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 580) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 580) (le_refl 580)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 580) (le_refl 580)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 172790580 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 580 W14_D_FIN W14_EPS_172
            (runCone 580 w14OuterCone (gsSchedUQ24_180 580 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 580 W14_D_FIN W14_EPS_172 (runCone 580 w14OuterCone c172_out) := hmono_n
      _ = 172790580 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((172790580 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1723558 * 1723558 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
