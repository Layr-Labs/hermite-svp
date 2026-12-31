import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 579` Hermite Multiplier (`gamma = 1708583 / 10000 = 170.858300`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x2 -> 170x5 -> 171x2 -> 172x21` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `172497773` (`gamma_exact = 170.858246 <= 170.858300`).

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
def W14_GAMMA_NUM : Nat := 1708583
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 2 W14_EPS_172
  , .primal 170 5 W14_EPS_172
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
[0, 1459963264, 2914874752, 4364734464, 5809542400, 7249298560, 8684002944, 10113655552, 11538256384, 12957805440,
  14372302720, 15781748224, 17186141952, 18585483904, 19979774080, 21369012480, 22753199104, 24132333952, 25506417024, 26875448320,
  28239427840, 29598355584, 30952231552, 32301055744, 33644828160, 34983548800, 36317217664, 37645834752, 38969400064, 40287913600,
  41601375360, 42909785344, 44213143552, 45511449984, 46804704640, 48092907520, 49376058624, 50654157952, 51927205504, 53195201280,
  54458145280, 55716037504, 56968877952, 58216666624, 59459403520, 60697088640, 61929721984, 63157303552, 64379833344, 65597311360,
  66809737600, 68017112064, 69219434752, 70416705664, 71608924800, 72796092160, 73978207744, 75155271552, 76327283584, 77494243840,
  78656152320, 79813009024, 80964813952, 82111567104, 83253268480, 84389918080, 85521515904, 86648061952, 87769556224, 88885998720,
  89997389440, 91103728384, 92205015552, 93301250944, 94392434560, 95478566400, 96559646464, 97635674752, 98706651264, 99772576000,
  100833448960, 101889270144, 102940039552, 103985757184, 105026423040, 106062037120, 107092599424, 108118109952, 109138568704, 110153975680,
  111164330880, 112169634304, 113169885952, 114165085824, 115155233920, 116140330240, 117120374784, 118095367552, 119065308544, 120030197760,
  120990035200, 121944820864, 122894554752, 123839236864, 124778867200, 125713445760, 126642972544, 127567447552, 128486870784, 129401242240,
  130310561920, 131214829824, 132114045952, 133008210304, 133897322880, 134781383680, 135660392704, 136534349952, 137403255424, 138267109120,
  139125911040, 139979661184, 140828359552, 141672006144, 142510600960, 143344144000, 144172635264, 144996074752, 145814462464, 146627798400,
  147436082560, 148239314944, 149037495552, 149830624384, 150618701440, 151401726720, 152179700224, 152952621952, 153720491904, 154483310080,
  155241076480, 155993791104, 156741453952, 157484065024, 158221624320, 158954131840, 159681587584, 160403991552, 161121343744, 161833644160,
  162540892800, 163243089664, 163940234752, 164632328064, 165319369600, 166001359360, 166678297344, 167350183552, 168017017984, 168678800640,
  169335531520, 169987210624, 170633837952, 171275413504, 171911937280, 172543409280, 173169829504, 173791197952, 174407514624, 175018779520,
  175624992640, 176226153984, 176822263552, 177413321344, 177999327360, 178580281600, 179156184064, 179727034752, 180292833664, 180853580800,
  181409276160, 181959919744, 182505511552, 183046051584, 183581539840, 184111976320, 184637361024, 185157693952, 185672975104, 186183204480,
  186688382080, 187188507904, 187683581952, 188173604224, 188658574720, 189138493440, 189613360384, 190083175552, 190547938944, 191007650560,
  191462310400, 191911918464, 192356474752, 192795979264, 193230432000, 193659832960, 194084182144, 194503479552, 194917725184, 195326919040,
  195731061120, 196130151424, 196524189952, 196913176704, 197297111680, 197675994880, 198049826304, 198418605952, 198782333824, 199141009920,
  199494634240, 199843206784, 200186727552, 200525196544, 200858613760, 201186979200, 201510292864, 201828554752, 202141764864, 202449923200,
  202753029760, 203051084544, 203344087552, 203632038784, 203914938240, 204192785920, 204465581824, 204733325952, 204996018304, 205253658880,
  205506247680, 205753784704, 205996269952, 206233703424, 206466085120, 206693415040, 206915693184, 207132919552, 207345094144, 207552216960,
  207754288000, 207951307264, 208143274752, 208330190464, 208512054400, 208688866560, 208860626944, 209027335552, 209188992384, 209345597440,
  209497150720, 209643652224, 209785101952, 209921499904, 210052846080, 210179140480, 210300383104, 210416573952, 210527713024, 210633800320,
  210734835840, 210830819584, 210921751552, 211007631744, 211088460160, 211164236800, 211234961664, 211300634752, 211361256064, 211416825600,
  211467343360, 211512809344, 211553223552, 211588585984, 211618896640, 211644155520, 211664362624, 211679517952, 211689621504, 211694673280,
  211694673280, 211689621504, 211679517952, 211664362624, 211644155520, 211618896640, 211588585984, 211553223552, 211512809344, 211467343360,
  211416825600, 211361256064, 211300634752, 211234961664, 211164236800, 211088460160, 211007631744, 210921751552, 210830819584, 210734835840,
  210633800320, 210527713024, 210416573952, 210300383104, 210179140480, 210052846080, 209921499904, 209785101952, 209643652224, 209497150720,
  209345597440, 209188992384, 209027335552, 208860626944, 208688866560, 208512054400, 208330190464, 208143274752, 207951307264, 207754288000,
  207552216960, 207345094144, 207132919552, 206915693184, 206693415040, 206466085120, 206233703424, 205996269952, 205753784704, 205506247680,
  205253658880, 204996018304, 204733325952, 204465581824, 204192785920, 203914938240, 203632038784, 203344087552, 203051084544, 202753029760,
  202449923200, 202141764864, 201828554752, 201510292864, 201186979200, 200858613760, 200525196544, 200186727552, 199843206784, 199494634240,
  199141009920, 198782333824, 198418605952, 198049826304, 197675994880, 197297111680, 196913176704, 196524189952, 196130151424, 195731061120,
  195326919040, 194917725184, 194503479552, 194084182144, 193659832960, 193230432000, 192795979264, 192356474752, 191911918464, 191462310400,
  191007650560, 190547938944, 190083175552, 189613360384, 189138493440, 188658574720, 188173604224, 187683581952, 187188507904, 186688382080,
  186183204480, 185672975104, 185157693952, 184637361024, 184111976320, 183581539840, 183046051584, 182505511552, 181959919744, 181409276160,
  180853580800, 180292833664, 179727034752, 179156184064, 178580281600, 177999327360, 177413321344, 176822263552, 176226153984, 175624992640,
  175018779520, 174407514624, 173791197952, 173169829504, 172543409280, 171911937280, 171275413504, 170633837952, 169987210624, 169335531520,
  168678800640, 168017017984, 167350183552, 166678297344, 166001359360, 165319369600, 164632328064, 163940234752, 163243089664, 162540892800,
  161833644160, 161121343744, 160403991552, 159681587584, 158954131840, 158221624320, 157484065024, 156741453952, 155993791104, 155241076480,
  154483310080, 153720491904, 152952621952, 152179700224, 151401726720, 150618701440, 149830624384, 149037495552, 148239314944, 147436082560,
  146627798400, 145814462464, 144996074752, 144172635264, 143344144000, 142510600960, 141672006144, 140828359552, 139979661184, 139125911040,
  138267109120, 137403255424, 136534349952, 135660392704, 134781383680, 133897322880, 133008210304, 132114045952, 131214829824, 130310561920,
  129401242240, 128486870784, 127567447552, 126642972544, 125713445760, 124778867200, 123839236864, 122894554752, 121944820864, 120990035200,
  120030197760, 119065308544, 118095367552, 117120374784, 116140330240, 115155233920, 114165085824, 113169885952, 112169634304, 111164330880,
  110153975680, 109138568704, 108118109952, 107092599424, 106062037120, 105026423040, 103985757184, 102940039552, 101889270144, 100833448960,
  99772576000, 98706651264, 97635674752, 96559646464, 95478566400, 94392434560, 93301250944, 92205015552, 91103728384, 89997389440,
  88885998720, 87769556224, 86648061952, 85521515904, 84389918080, 83253268480, 82111567104, 80964813952, 79813009024, 78656152320,
  77494243840, 76327283584, 75155271552, 73978207744, 72796092160, 71608924800, 70416705664, 69219434752, 68017112064, 66809737600,
  65597311360, 64379833344, 63157303552, 61929721984, 60697088640, 59459403520, 58216666624, 56968877952, 55716037504, 54458145280,
  53195201280, 51927205504, 50654157952, 49376058624, 48092907520, 46804704640, 45511449984, 44213143552, 42909785344, 41601375360,
  40287913600, 38969400064, 37645834752, 36317217664, 34983548800, 33644828160, 32301055744, 30952231552, 29598355584, 28239427840,
  26875448320, 25506417024, 24132333952, 22753199104, 21369012480, 19979774080, 18585483904, 17186141952, 15781748224, 14372302720,
  12957805440, 11538256384, 10113655552, 8684002944, 7249298560, 5809542400, 4364734464, 2914874752, 1459963264, 0]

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
[0, 208921230, 417122884, 624604964, 831367472, 1037410411, 1242733783, 1447337592, 1651221841, 1854386534,
  2056831675, 2258557268, 2459563317, 2659849827, 2859416804, 3058264252, 3256392177, 3453800585, 3650489482, 3846458874,
  4041708768, 4236239170, 4430050088, 4623141528, 4815513498, 5007166005, 5198099057, 5388312661, 5577806825, 5766581557,
  5954636866, 6141972759, 6328589244, 6514486329, 6699664023, 6884122333, 7067861268, 7250880835, 7433181042, 7614761897,
  7795623407, 7975765579, 8155188420, 8333891937, 8511876136, 8689141022, 8865686601, 9041512878, 9216619858, 9391007544,
  9564675939, 9737625046, 9909854866, 10081365400, 10252156648, 10422228609, 10591581281, 10760214661, 10928128745, 11095323526,
  11261798998, 11427555152, 11592591977, 11756909462, 11920507593, 12083386354, 12245545730, 12406985703, 12567706254, 12727707364,
  12886989012, 13045551178, 13203393840, 13360516976, 13516920564, 13672604582, 13827569007, 13981813817, 14135338989, 14288144502,
  14440230333, 14591596461, 14742242864, 14892169522, 15041376415, 15189863524, 15337630830, 15484678316, 15631005964, 15776613758,
  15921501684, 16065669727, 16209117874, 16351846114, 16493854435, 16635142829, 16775711287, 16915559802, 17054688368, 17193096981,
  17330785637, 17467754335, 17604003075, 17739531858, 17874340686, 18008429564, 18141798497, 18274447492, 18406376558, 18537585705,
  18668074945, 18797844291, 18926893757, 19055223360, 19182833117, 19309723048, 19435893173, 19561343513, 19686074092, 19810084935,
  19933376067, 20055947516, 20177799310, 20298931478, 20419344051, 20539037060, 20658010538, 20776264519, 20893799037, 21010614127,
  21126709826, 21242086170, 21356743197, 21470680944, 21583899451, 21696398756, 21808178899, 21919239919, 22029581857, 22139204752,
  22248108644, 22356293573, 22463759579, 22570506701, 22676534977, 22781844447, 22886435148, 22990307117, 23093460390, 23195895003,
  23297610990, 23398608383, 23498887214, 23598447513, 23697289309, 23795412628, 23892817494, 23989503930, 24085471956, 24180721590,
  24275252847, 24369065739, 24462160275, 24554536461, 24646194300, 24737133791, 24827354929, 24916857705, 25005642105, 25093708112,
  25181055703, 25267684850, 25353595521, 25438787676, 25523261271, 25607016254, 25690052568, 25772370148, 25853968922, 25934848810,
  26015009723, 26094451565, 26173174229, 26251177600, 26328461551, 26405025944, 26480870631, 26555995451, 26630400229, 26704084776,
  26777048888, 26849292345, 26920814909, 26991616359, 27061696493, 27131055127, 27199692093, 27267607237, 27334800423, 27401271536,
  27467020470, 27532047134, 27596351452, 27659933361, 27722792814, 27784929775, 27846344221, 27907036143, 27967005543, 28026252435,
  28084776843, 28142578804, 28199658364, 28256015580, 28311650519, 28366563256, 28420753876, 28474222473, 28526969149, 28578994014,
  28630297186, 28680878789, 28730738955, 28779877822, 28828295535, 28875992244, 28922968106, 28969223281, 29014757935, 29059572238,
  29103666364, 29147040491, 29189694801, 29231629484, 29272844741, 29313340776, 29353117793, 29392175999, 29430515598, 29468136798,
  29505039804, 29541224821, 29576692059, 29611441726, 29645474028, 29678789169, 29711387349, 29743268766, 29774433614, 29804882085,
  29834614366, 29863630641, 29891931087, 29919515878, 29946385181, 29972539159, 29997977969, 30022701760, 30046710678, 30070004862,
  30092584443, 30114449544, 30135600278, 30156036750, 30175759054, 30194767276, 30213061490, 30230641759, 30247508134, 30263660655,
  30279099350, 30293824233, 30307835305, 30321132554, 30333715954, 30345585463, 30356741022, 30367182558, 30376909979, 30385923176,
  30394222022, 30401806371, 30408676057, 30414830895, 30420270677, 30424995174, 30429004134, 30432297282, 30434874318, 30436734916,
  30437878725, 30438305364, 30438014425, 30437005471, 30435278033, 30432831612, 30429665673, 30425779647, 30421172928, 30415844871,
  30409794792, 30403021963, 30395525614, 30387304927, 30378359037, 30368687028, 30358287928, 30347160708, 30335304280, 30322717490,
  30309399115, 30295347859, 30280562348, 30265041123, 30248782632, 30231785225, 30214047140, 30195566496, 30176341275, 30156369309,
  30135648253, 30114175552, 30091953329, 30068983753, 30045268871, 30020810569, 29995610780, 29969671400, 29942995008, 29915582823,
  29887436671, 29858558341, 29828949585, 29798612118, 29767547617, 29735757722, 29703244036, 29670008079, 29636051379, 29601375426,
  29565981672, 29529871532, 29493046383, 29455507516, 29417256231, 29378293792, 29338621422, 29298240307, 29257151544, 29215356241,
  29172855467, 29129650252, 29085741586, 29041130420, 28995817665, 28949804190, 28903090773, 28855678203, 28807567228, 28758758557,
  28709252855, 28659050745, 28608153485, 28556562848, 28504279198, 28451302972, 28397634445, 28343273850, 28288221492, 28232477512,
  28176042005, 28118915751, 28061098746, 28002590938, 27943392228, 27883502466, 27822921455, 27761648948, 27699684777, 27637028592,
  27573679990, 27509638514, 27444903792, 27379475259, 27313352292, 27246534356, 27179020714, 27110811012, 27041904538, 26972300369,
  26901997520, 26830994941, 26759291518, 26686886230, 26613777828, 26539964991, 26465446329, 26390220379, 26314285775, 26237640901,
  26160284061, 26082213480, 26003427562, 25923924500, 25843701999, 25762758091, 25681090622, 25598697168, 25515575523, 25431723034,
  25347137342, 25261815534, 25175754882, 25088952457, 25001405193, 24913109926, 24824063328, 24734261902, 24643702032, 24552379948,
  24460291720, 24367433266, 24273800288, 24179388488, 24084193178, 23988209459, 23891432212, 23793856083, 23695475465, 23596284489,
  23496276995, 23395446521, 23293786276, 23191289202, 23087947743, 22983753924, 22878699318, 22772774996, 22665971477, 22558278673,
  22449685816, 22340181408, 22229753031, 22118387278, 22006069600, 21892784099, 21778513289, 21663237729, 21546935575, 21429581916,
  21311147056, 21192236547, 21072858312, 20952998972, 20832639543, 20711787966, 20590441360, 20468690421, 20346360848, 20223532928,
  20100203648, 19976369956, 19852028757, 19727176912, 19601811240, 19475928514, 19349519559, 19222586963, 19095127358, 18967137326,
  18838613400, 18709552061, 18579943546, 18449790428, 18319089026, 18187835614, 18056026384, 17923651013, 17790712062, 17657205566,
  17523127469, 17388473663, 17253239973, 17117422155, 16981015894, 16844009875, 16706406571, 16568201444, 16429389875, 16289967165,
  16149928531, 16009356880, 15868320590, 15726638323, 15584319691, 15441344415, 15297706995, 15153417218, 15008453996, 14862811535,
  14716578952, 14569655055, 14422033663, 14273708500, 14124673129, 13974920993, 13824445416, 13673256695, 13521330667, 13368660211,
  13215238011, 13061074622, 12906144364, 12750439446, 12593970577, 12436710819, 12278709365, 12119919356, 11960312536, 11799879900,
  11638612170, 11476499850, 11313554050, 11149743859, 10985058996, 10819488919, 10653022749, 10485671796, 10317402047, 10148201646,
  9978058404, 9806994062, 9634979471, 9461949248, 9287943942, 9112937079, 8936891545, 8759833199, 8581701881, 8402533015,
  8222252206, 8040880655, 7858389570, 7674758128, 7489970420, 7304002172, 7116827906, 6928428726, 6738780997, 6547860219,
  6355642668, 6162096033, 5967216278, 5770948072, 5573259586, 5374117262, 5173485366, 4971325703, 4767598493, 4562260182,
  4355265343, 4146564639, 3936116622, 3723849430, 3509701263, 3293605093, 3075487399, 2855267491, 2632856943, 2408157194,
  2181062684, 1951442318, 1719155132, 1484039022, 1245904403, 1004528755, 759640416, 510907609, 257909867, 0]

private def eVec130 : List Nat :=
[0, 7667376, 15314516, 22941237, 30547356, 38132691, 45697064, 53240294, 60762204, 68262618,
  75741359, 83198254, 90633129, 98045812, 105436131, 112803918, 120149004, 127471220, 134770400, 142046380,
  149298994, 156528081, 163733478, 170915025, 178072561, 185205930, 192314973, 199399535, 206459460, 213494596,
  220504789, 227489888, 234449743, 241384205, 248293126, 255176360, 262033760, 268865183, 275670485, 282449524,
  289202159, 295928251, 302627661, 309300251, 315945886, 322564431, 329155750, 335719713, 342256187, 348765042,
  355246148, 361699378, 368124605, 374521702, 380890546, 387231013, 393542981, 399826328, 406080935, 412306683,
  418503454, 424671132, 430809602, 436918748, 442998459, 449048623, 455069128, 461059866, 467020727, 472951605,
  478852395, 484722990, 490563288, 496373187, 502152585, 507901382, 513619480, 519306781, 524963190, 530588610,
  536182949, 541746114, 547278013, 552778557, 558247656, 563685224, 569091174, 574465421, 579807880, 585118471,
  590397110, 595643718, 600858217, 606040529, 611190577, 616308286, 621393583, 626446395, 631466651, 636454280,
  641409214, 646331384, 651220726, 656077173, 660900662, 665691130, 670448515, 675172758, 679863800, 684521582,
  689146049, 693737144, 698294814, 702819006, 707309669, 711766751, 716190204, 720579980, 724936031, 729258312,
  733546779, 737801388, 742022098, 746208866, 750361654, 754480424, 758565136, 762615756, 766632248, 770614577,
  774562713, 778476622, 782356274, 786201639, 790012690, 793789399, 797531741, 801239689, 804913221, 808552314,
  812156945, 815727095, 819262743, 822763873, 826230465, 829662504, 833059975, 836422863, 839751156, 843044841,
  846303907, 849528345, 852718145, 855873299, 858993801, 862079644, 865130823, 868147335, 871129176, 874076345,
  876988841, 879866663, 882709812, 885518291, 888292101, 891031248, 893735735, 896405568, 899040754, 901641299,
  904207214, 906738506, 909235186, 911697265, 914124754, 916517668, 918876019, 921199822, 923489092, 925743846,
  927964101, 930149874, 932301185, 934418052, 936500497, 938548541, 940562205, 942541513, 944486488, 946397154,
  948273537, 950115663, 951923558, 953697250, 955436770, 957142149, 958813420, 960450617, 962053777, 963622937,
  965158136, 966659413, 968126812, 969560375, 970960146, 972326172, 973658499, 974957175, 976222250, 977453775,
  978651802, 979816384, 980947575, 982045431, 983110009, 984141365, 985139560, 986104653, 987036704, 987935776,
  988801931, 989635234, 990435749, 991203542, 991938680, 992641231, 993311262, 993948844, 994554047, 995126941,
  995667600, 996176095, 996652500, 997096889, 997509337, 997889921, 998238716, 998555801, 998841252, 999095149,
  999317570, 999508596, 999668307, 999796784, 999894109, 999960365, 999995634, 1000000000, 999973547, 999916359,
  999828522, 999710120, 999561242, 999381971, 999172397, 998932606, 998662687, 998362727, 998032816, 997673043,
  997283498, 996864269, 996415449, 995937127, 995429395, 994892345, 994326067, 993730654, 993106199, 992452795,
  991770533, 991059509, 990319814, 989551544, 988754791, 987929651, 987076219, 986194588, 985284853, 984347111,
  983381457, 982387985, 981366793, 980317975, 979241628, 978137848, 977006733, 975848377, 974662878, 973450333,
  972210839, 970944492, 969651390, 968331630, 966985310, 965612527, 964213378, 962787961, 961336373, 959858713,
  958355077, 956825564, 955270271, 953689297, 952082738, 950450694, 948793261, 947110538, 945402622, 943669611,
  941911604, 940128697, 938320989, 936488578, 934631561, 932750035, 930844099, 928913850, 926959385, 924980803,
  922978199, 920951673, 918901407, 916827585, 914730387, 912609993, 910466582, 908300331, 906111416, 903900010,
  901666287, 899410419, 897132576, 894832926, 892511638, 890168879, 887804812, 885419603, 883013413, 880586405,
  878138738, 875670572, 873182063, 870673369, 868144644, 865596043, 863027719, 860439824, 857832507, 855205918,
  852560206, 849895518, 847212000, 844509796, 841789050, 839049905, 836292502, 833516982, 830723485, 827912148,
  825083109, 822236503, 819372467, 816491133, 813592636, 810677107, 807744677, 804795477, 801829634, 798847278,
  795848535, 792833532, 789802392, 786755242, 783692203, 780613397, 777518947, 774408973, 771283593, 768142927,
  764987092, 761816205, 758630381, 755429735, 752214382, 748984434, 745740005, 742481204, 739208143, 735920932,
  732619679, 729304492, 725975478, 722632745, 719276397, 715906539, 712523275, 709126708, 705716941, 702294074,
  698858210, 695409447, 691947885, 688473623, 684986758, 681487387, 677975606, 674451511, 670915196, 667366756,
  663806284, 660233872, 656649612, 653053595, 649445912, 645826653, 642195906, 638553760, 634900302, 631235620,
  627559800, 623872928, 620175088, 616466365, 612746843, 609016604, 605275732, 601524308, 597762412, 593990127,
  590207531, 586414704, 582611725, 578798672, 574975621, 571142651, 567299838, 563447256, 559584982, 555713090,
  551831653, 547940746, 544040440, 540130810, 536211925, 532283858, 528346678, 524400457, 520445263, 516481166,
  512508234, 508535302, 504562370, 500589438, 496616506, 492643574, 488670642, 484697710, 480724778, 476751846,
  472778914, 468805982, 464833050, 460860118, 456887186, 452914254, 448941322, 444968390, 440995458, 437022526,
  433049594, 429076662, 425103730, 421130798, 417157866, 413184934, 409212002, 405239070, 401266138, 397293206,
  393320274, 389347342, 385374410, 381401478, 377428546, 373455614, 369482682, 365509750, 361536818, 357563886,
  353590954, 349618022, 345645090, 341672158, 337699226, 333726294, 329753362, 325780430, 321807498, 317834566,
  313861634, 309888702, 305915770, 301942838, 297969906, 293996974, 290024042, 286051110, 282078178, 278105246,
  274132314, 270159382, 266186450, 262213518, 258240586, 254267654, 250294722, 246321790, 242348858, 238375926,
  234402994, 230430062, 226457130, 222484198, 218511266, 214538334, 210565402, 206592470, 202619538, 198646606,
  194673674, 190700742, 186727810, 182754878, 178781946, 174809014, 170836082, 166863150, 162890218, 158917286,
  154944354, 150971422, 146998490, 143025558, 139052626, 135079694, 131106762, 127133830, 123160898, 119187966,
  115215034, 111242102, 107269170, 103296238, 99323306, 95350374, 91377442, 87404510, 83431578, 79458646,
  75485714, 71512782, 67539850, 63566918, 59593986, 55621054, 51648122, 47675190, 43702258, 39729326,
  35756394, 31783462, 27810530, 23837598, 19864665, 15891732, 11918799, 7945866, 3972933, 0]

private def u130 : List Nat :=
[0, 208921231, 417122885, 624604965, 831367473, 1037410412, 1242733784, 1447337593, 1651221842, 1854386535,
  2056831676, 2258557269, 2459563318, 2659849828, 2859416805, 3058264253, 3256392178, 3453800586, 3650489483, 3846458875,
  4041708769, 4236239171, 4430050089, 4623141529, 4815513499, 5007166006, 5198099058, 5388312662, 5577806826, 5766581558,
  5954636867, 6141972760, 6328589245, 6514486330, 6699664024, 6884122335, 7067861270, 7250880837, 7433181044, 7614761899,
  7795623409, 7975765581, 8155188422, 8333891939, 8511876138, 8689141024, 8865686603, 9041512880, 9216619860, 9391007546,
  9564675941, 9737625048, 9909854868, 10081365402, 10252156650, 10422228611, 10591581283, 10760214663, 10928128747, 11095323528,
  11261799000, 11427555154, 11592591979, 11756909464, 11920507595, 12083386356, 12245545732, 12406985705, 12567706256, 12727707366,
  12886989014, 13045551180, 13203393842, 13360516978, 13516920567, 13672604585, 13827569010, 13981813820, 14135338992, 14288144505,
  14440230336, 14591596464, 14742242867, 14892169525, 15041376418, 15189863527, 15337630833, 15484678319, 15631005967, 15776613761,
  15921501687, 16065669730, 16209117877, 16351846117, 16493854438, 16635142832, 16775711290, 16915559805, 17054688371, 17193096984,
  17330785640, 17467754338, 17604003078, 17739531861, 17874340689, 18008429567, 18141798500, 18274447495, 18406376561, 18537585708,
  18668074948, 18797844294, 18926893760, 19055223363, 19182833120, 19309723051, 19435893176, 19561343516, 19686074095, 19810084938,
  19933376070, 20055947519, 20177799313, 20298931481, 20419344055, 20539037064, 20658010542, 20776264523, 20893799041, 21010614131,
  21126709830, 21242086174, 21356743201, 21470680948, 21583899455, 21696398760, 21808178903, 21919239923, 22029581861, 22139204756,
  22248108648, 22356293577, 22463759583, 22570506705, 22676534981, 22781844451, 22886435152, 22990307121, 23093460394, 23195895007,
  23297610994, 23398608387, 23498887218, 23598447517, 23697289313, 23795412632, 23892817498, 23989503934, 24085471960, 24180721594,
  24275252851, 24369065743, 24462160279, 24554536465, 24646194304, 24737133795, 24827354933, 24916857709, 25005642109, 25093708116,
  25181055707, 25267684854, 25353595525, 25438787680, 25523261275, 25607016258, 25690052572, 25772370152, 25853968926, 25934848814,
  26015009727, 26094451569, 26173174233, 26251177604, 26328461555, 26405025948, 26480870635, 26555995455, 26630400233, 26704084780,
  26777048892, 26849292349, 26920814913, 26991616363, 27061696497, 27131055131, 27199692097, 27267607241, 27334800427, 27401271540,
  27467020474, 27532047138, 27596351456, 27659933365, 27722792818, 27784929779, 27846344225, 27907036147, 27967005547, 28026252439,
  28084776847, 28142578808, 28199658368, 28256015584, 28311650523, 28366563260, 28420753880, 28474222477, 28526969153, 28578994018,
  28630297190, 28680878793, 28730738959, 28779877826, 28828295539, 28875992248, 28922968110, 28969223285, 29014757939, 29059572242,
  29103666368, 29147040495, 29189694805, 29231629488, 29272844745, 29313340780, 29353117797, 29392176003, 29430515602, 29468136802,
  29505039808, 29541224825, 29576692063, 29611441730, 29645474032, 29678789173, 29711387353, 29743268770, 29774433618, 29804882089,
  29834614370, 29863630645, 29891931091, 29919515882, 29946385185, 29972539163, 29997977973, 30022701764, 30046710682, 30070004866,
  30092584447, 30114449548, 30135600282, 30156036754, 30175759058, 30194767280, 30213061494, 30230641763, 30247508138, 30263660659,
  30279099354, 30293824237, 30307835309, 30321132558, 30333715958, 30345585467, 30356741026, 30367182562, 30376909983, 30385923180,
  30394222026, 30401806375, 30408676061, 30414830899, 30420270681, 30424995178, 30429004138, 30432297286, 30434874322, 30436734920,
  30437878729, 30438305368, 30438014429, 30437005475, 30435278037, 30432831616, 30429665677, 30425779651, 30421172932, 30415844875,
  30409794796, 30403021967, 30395525618, 30387304931, 30378359041, 30368687032, 30358287932, 30347160712, 30335304284, 30322717494,
  30309399119, 30295347863, 30280562352, 30265041127, 30248782636, 30231785229, 30214047144, 30195566500, 30176341279, 30156369313,
  30135648257, 30114175556, 30091953333, 30068983757, 30045268875, 30020810573, 29995610784, 29969671404, 29942995012, 29915582827,
  29887436675, 29858558345, 29828949589, 29798612122, 29767547621, 29735757726, 29703244040, 29670008083, 29636051383, 29601375430,
  29565981676, 29529871536, 29493046387, 29455507520, 29417256235, 29378293796, 29338621426, 29298240311, 29257151548, 29215356245,
  29172855471, 29129650256, 29085741590, 29041130424, 28995817669, 28949804194, 28903090777, 28855678207, 28807567232, 28758758561,
  28709252859, 28659050749, 28608153489, 28556562852, 28504279202, 28451302976, 28397634449, 28343273854, 28288221496, 28232477516,
  28176042009, 28118915755, 28061098750, 28002590942, 27943392232, 27883502470, 27822921459, 27761648952, 27699684781, 27637028596,
  27573679994, 27509638518, 27444903796, 27379475263, 27313352296, 27246534359, 27179020717, 27110811015, 27041904541, 26972300372,
  26901997523, 26830994944, 26759291521, 26686886233, 26613777831, 26539964994, 26465446332, 26390220382, 26314285778, 26237640904,
  26160284064, 26082213483, 26003427565, 25923924503, 25843702002, 25762758094, 25681090625, 25598697171, 25515575526, 25431723037,
  25347137345, 25261815537, 25175754885, 25088952460, 25001405196, 24913109929, 24824063331, 24734261905, 24643702035, 24552379951,
  24460291723, 24367433269, 24273800291, 24179388491, 24084193181, 23988209462, 23891432215, 23793856086, 23695475468, 23596284492,
  23496276998, 23395446524, 23293786279, 23191289205, 23087947746, 22983753927, 22878699321, 22772774999, 22665971480, 22558278676,
  22449685819, 22340181411, 22229753034, 22118387281, 22006069603, 21892784102, 21778513292, 21663237732, 21546935578, 21429581919,
  21311147059, 21192236550, 21072858315, 20952998975, 20832639545, 20711787968, 20590441362, 20468690423, 20346360850, 20223532930,
  20100203650, 19976369958, 19852028759, 19727176914, 19601811242, 19475928516, 19349519561, 19222586965, 19095127360, 18967137328,
  18838613402, 18709552063, 18579943548, 18449790430, 18319089028, 18187835616, 18056026386, 17923651015, 17790712064, 17657205568,
  17523127471, 17388473665, 17253239975, 17117422157, 16981015896, 16844009877, 16706406573, 16568201446, 16429389877, 16289967167,
  16149928533, 16009356882, 15868320592, 15726638325, 15584319693, 15441344417, 15297706997, 15153417220, 15008453998, 14862811537,
  14716578954, 14569655057, 14422033665, 14273708502, 14124673131, 13974920995, 13824445418, 13673256697, 13521330669, 13368660213,
  13215238013, 13061074624, 12906144366, 12750439448, 12593970579, 12436710821, 12278709367, 12119919357, 11960312537, 11799879901,
  11638612171, 11476499851, 11313554051, 11149743860, 10985058997, 10819488920, 10653022750, 10485671797, 10317402048, 10148201647,
  9978058405, 9806994063, 9634979472, 9461949249, 9287943943, 9112937080, 8936891546, 8759833200, 8581701882, 8402533016,
  8222252207, 8040880656, 7858389571, 7674758129, 7489970421, 7304002173, 7116827907, 6928428727, 6738780998, 6547860220,
  6355642669, 6162096034, 5967216279, 5770948073, 5573259587, 5374117263, 5173485367, 4971325704, 4767598494, 4562260183,
  4355265344, 4146564640, 3936116623, 3723849431, 3509701264, 3293605094, 3075487400, 2855267492, 2632856944, 2408157195,
  2181062685, 1951442319, 1719155133, 1484039023, 1245904404, 1004528756, 759640417, 510907610, 257909868, 0]

private def c169_out : List Nat :=
[0, 192410764, 384177699, 575300473, 765778756, 955612219, 1144800535, 1333343377, 1521240421, 1708491344,
  1895095825, 2081053543, 2266364181, 2451027422, 2635042951, 2818410455, 3001129623, 3183200145, 3364621713, 3545394022,
  3725516767, 3904989647, 4083812361, 4261984610, 4439506098, 4616376530, 4792595613, 4968163056, 5143078571, 5317341871,
  5490952671, 5663910688, 5836215641, 6007867252, 6178865243, 6349209339, 6518899267, 6687934757, 6856315539, 7024041345,
  7191111911, 7357526972, 7523286267, 7688389537, 7852836523, 8016626969, 8179760620, 8342237223, 8504056527, 8665218283,
  8825722242, 8985568159, 9144755788, 9303284886, 9461155212, 9618366524, 9774918584, 9930811154, 10086043998, 10240616881,
  10394529568, 10547781827, 10700373425, 10852304132, 11003573718, 11154181954, 11304128611, 11453413462, 11602036280, 11749996839,
  11897294914, 12043930278, 12189902708, 12335211978, 12479857864, 12623840141, 12767158586, 12909812974, 13051803080, 13193128679,
  13333789547, 13473785457, 13613116183, 13751781498, 13889781174, 14027114982, 14163782692, 14299784073, 14435118893, 14569786917,
  14703787909, 14837121632, 14969787846, 15101786309, 15233116777, 15363779003, 15493772738, 15623097730, 15751753722, 15879740456,
  16007057669, 16133705095, 16259682463, 16384989498, 16509625919, 16633591442, 16756885776, 16879508624, 17001459683, 17122738644,
  17243345190, 17363278996, 17482539729, 17601127046, 17719040594, 17836280031, 17952845026, 18068735260, 18183950422, 18298490213,
  18412354342, 18525542532, 18638054513, 18749890023, 18861048811, 18971530634, 19081335258, 19190462457, 19298912014, 19406683720,
  19513777374, 19620192783, 19725929761, 19830988129, 19935367716, 20039068358, 20142089898, 20244432184, 20346095071, 20447078421,
  20547382101, 20647005984, 20745949948, 20844213877, 20941797660, 21038701192, 21134924370, 21230467099, 21325329286, 21419510842,
  21513011683, 21605831728, 21697970900, 21789429126, 21880206334, 21970302460, 22059717448, 22148451243, 22236503794, 22323875049,
  22410564959, 22496573476, 22581900553, 22666546144, 22750510206, 22833792697, 22916393574, 22998312795, 23079550316, 23160106093,
  23239980081, 23319172235, 23397682508, 23475510851, 23552657214, 23629121544, 23704903788, 23780003889, 23854421787, 23928157421,
  24001210727, 24073581639, 24145270086, 24216275993, 24286599282, 24356239868, 24425197664, 24493472576, 24561064505, 24627973347,
  24694198990, 24759741317, 24824600204, 24888775521, 24952267129, 25015074883, 25077198630, 25138638207, 25199393444, 25259464161,
  25318850167, 25377551263, 25435567239, 25492897873, 25549542933, 25605502175, 25660775342, 25715362164, 25769262359, 25822475630,
  25875001665, 25926840138, 25977990707, 26028453012, 26078226678, 26127311311, 26175706500, 26223411813, 26270426798, 26316750982,
  26362383869, 26407324940, 26451573651, 26495129433, 26537991690, 26580159797, 26621633100, 26662410912, 26702492515, 26741877153,
  26780564035, 26818552328, 26855841158, 26892429605, 26928316701, 26963501425, 26997982700, 27031759387, 27064830279, 27097194095,
  27128849470, 27159794946, 27190028958, 27219549812, 27248359423, 27276460049, 27303854095, 27330543394, 27356529756, 27381814946,
  27406400733, 27430288863, 27453481061, 27475979031, 27497784429, 27518898917, 27539324134, 27559061699, 27578113208, 27596480211,
  27614164207, 27631166730, 27647489345, 27663133488, 27678100544, 27692391989, 27706009250, 27718953758, 27731227067, 27742830508,
  27753765362, 27764032918, 27773634502, 27782571358, 27790844709, 27798455756, 27805405680, 27811695637, 27817326794, 27822300295,
  27826617231, 27830278671, 27833285693, 27835639353, 27837340748, 27838390888, 27838790666, 27838541016, 27837642849, 27836097609,
  27833905698, 27831067992, 27827585343, 27823458581, 27818688511, 27813275917, 27807221558, 27800526170, 27793190429, 27785215025,
  27776600621, 27767347858, 27757457351, 27746929692, 27735765411, 27723965049, 27711529124, 27698458128, 27684752528, 27670412726,
  27655439138, 27639832153, 27623592134, 27606719417, 27589214313, 27571077105, 27552308048, 27532907329, 27512875149, 27492211681,
  27470917069, 27448991429, 27426434847, 27403247900, 27379431565, 27354985742, 27329910387, 27304205336, 27277870394, 27250905426,
  27223310171, 27195084336, 27166228158, 27136741273, 27106623282, 27075873752, 27044492214, 27012478164, 26979831059, 26946550423,
  26912635638, 26878086047, 26842900955, 26807079733, 26770621604, 26733525749, 26695791417, 26657417702, 26618403995, 26578749413,
  26538452911, 26497513396, 26455929728, 26413700716, 26370825243, 26327302014, 26283129683, 26238306847, 26192832049, 26146703906,
  26099920843, 26052481223, 26004383347, 25955625655, 25906206423, 25856123550, 25805375188, 25753959342, 25701873811, 25649116558,
  25595685203, 25541577589, 25486791131, 25431323386, 25375171754, 25318333527, 25260805919, 25202586017, 25143670773, 25084057046,
  25023741573, 24962720966, 24900991715, 24838550140, 24775392559, 24711514983, 24646913259, 24581583059, 24515519869, 24448718975,
  24381175455, 24312884158, 24243839694, 24174036412, 24103468450, 24032129552, 23960013135, 23887112256, 23813419576, 23738927322,
  23663627242, 23587510547, 23510567874, 23432789136, 23354163468, 23274679106, 23194323228, 23113081762, 23030939099, 22947877739,
  22863877755, 22778915126, 22693562956, 22607881084, 22521896756, 22435515551, 22348735665, 22261551011, 22173964013, 22085972812,
  21997575527, 21908770259, 21819550700, 21729919301, 21639874101, 21549413119, 21458534352, 21367231256, 21275497201, 21183339229,
  21090764467, 20997752304, 20904295881, 20810411745, 20716093005, 20621342200, 20526181019, 20430573687, 20334513060, 20238001630,
  20141046824, 20043636437, 19945768039, 19847439162, 19748647328, 19649390017, 19549669784, 19449484079, 19348825149, 19247690338,
  19146082234, 19043998148, 18941446001, 18838412410, 18734878389, 18630851876, 18526329988, 18421403417, 18315897861, 18209893602,
  18103387625, 17996376875, 17888858253, 17780828618, 17672284785, 17563223525, 17453635659, 17343523772, 17232884492, 17121714398,
  17010010019, 16897767833, 16784978073, 16671643309, 16557759855, 16443323981, 16328331876, 16212773214, 16096650549, 15979959914,
  15862697248, 15744858439, 15626439308, 15507435606, 15387843013, 15267650210, 15146859665, 15025466835, 14903467096, 14780855743,
  14657627989, 14533866735, 14409640354, 14284767501, 14159257784, 14033090917, 13906261394, 13778778996, 13650622629, 13521786493,
  13392359698, 13262241045, 13131424346, 12999903318, 12867671516, 12734722377, 12601049216, 12466662322, 12331537525, 12195667694,
  12059045505, 11921681504, 11783550002, 11644643199, 11504971794, 11364508838, 11223303515, 11081308955, 10938496891, 10794858306,
  10650383911, 10505064198, 10358910264, 10211891185, 10063996666, 9915216152, 9765538749, 9614975752, 9463493133, 9311079019,
  9157721204, 9003441413, 8848210477, 8691962995, 8534739495, 8376513484, 8217247825, 8056968355, 7895614890, 7733222829,
  7569717750, 7405120827, 7239403239, 7072544132, 6904527565, 6735329230, 6564923614, 6393291781, 6220410056, 6046253897,
  5870799532, 5694014601, 5515895015, 5336385387, 5155453826, 4973066707, 4789188226, 4603780109, 4416802492, 4228211727,
  4037962286, 3846004718, 3652297450, 3456768478, 3259355846, 3059992346, 2858604252, 2655110638, 2449422803, 2241441860,
  2031061858, 1818151226, 1602568401, 1384150513, 1162706954, 938013771, 709797154, 477721743, 241359910, 0]

private def c170_out : List Nat :=
[0, 176318121, 352031468, 527140019, 701643754, 875542652, 1048836692, 1221525855, 1393610121, 1565089471,
  1735963885, 1906233345, 2075897832, 2244957327, 2413411811, 2581261266, 2748505673, 2915145013, 3081179267, 3246608416,
  3411432441, 3575651321, 3739265037, 3902273568, 4064676892, 4226474988, 4387667834, 4548255407, 4708237683, 4867614637,
  5026386244, 5184552477, 5342113309, 5499068711, 5655418654, 5811163106, 5966302035, 6120835407, 6274763186, 6428085336,
  6580801817, 6732912589, 6884417610, 7035316834, 7185610216, 7335297706, 7484379253, 7632854803, 7780724300, 7927987684,
  8074644894, 8220695865, 8366140529, 8510978814, 8655210646, 8798835946, 8941854632, 9084266617, 9226071811, 9367270120,
  9507861444, 9647845679, 9787222716, 9925992439, 10064154729, 10201709460, 10338656499, 10474995707, 10610726938, 10745850038,
  10880364845, 11014271189, 11147568891, 11280257781, 11412337698, 11543808494, 11674670032, 11804922185, 11934564834, 12063597869,
  12192021188, 12319834698, 12447038313, 12573631957, 12699615559, 12824989058, 12949752399, 13073905536, 13197448428, 13320381043,
  13442703354, 13564415341, 13685516992, 13806008301, 13925889266, 14045159894, 14163820196, 14281870189, 14399309898, 14516139353,
  14632358589, 14747967645, 14862966567, 14977355405, 15091134214, 15204303053, 15316861985, 15428811079, 15540150407, 15650880045,
  15761000073, 15870510576, 15979411641, 16087703359, 16195385825, 16302459137, 16408923396, 16514778706, 16620025174, 16724662912,
  16828692032, 16932112648, 17034924878, 17137128840, 17238724656, 17339712448, 17440092342, 17539864464, 17639028942, 17737585905,
  17835535484, 17932877810, 18029613016, 18125741236, 18221262603, 18316177253, 18410485320, 18504186939, 18597282246, 18689771375,
  18781654462, 18872931642, 18963603049, 19053668817, 19143129079, 19231983968, 19320233615, 19407878149, 19494917700, 19581352394,
  19667182358, 19752407715, 19837028588, 19921045100, 20004457377, 20087265543, 20169469718, 20251070021, 20332066566, 20412459464,
  20492248823, 20571434746, 20650017337, 20727996693, 20805372909, 20882146075, 20958316275, 21033883590, 21108848094, 21183209857,
  21256968943, 21330125411, 21402679314, 21474630700, 21545979610, 21616726079, 21686870135, 21756411801, 21825351093, 21893688021,
  21961422588, 22028554788, 22095084608, 22161012027, 22226337015, 22291059535, 22355179539, 22418696971, 22481611766, 22543923848,
  22605633133, 22666739525, 22727242919, 22787143198, 22846440236, 22905133894, 22963224021, 23020710455, 23077593020, 23133871528,
  23189545778, 23244615554, 23299080627, 23352940754, 23406195675, 23458845116, 23510888787, 23562326381, 23613157574, 23663382025,
  23712999374, 23762009242, 23810411231, 23858204922, 23905389877, 23951965635, 23997931712, 24043287602, 24088032773, 24132166669,
  24175688705, 24218598270, 24260894724, 24302577396, 24343645583, 24384098550, 24423935525, 24463155701, 24501758230, 24539742222,
  24577106745, 24613850819, 24649973413, 24685473444, 24720349769, 24754601182, 24788226410, 24821224102, 24853592824, 24885331046,
  24916437130, 24946909306, 24976749022, 25005957707, 25034537133, 25062489223, 25089815332, 25116516797, 25142594912, 25168050977,
  25192886273, 25217102063, 25240699592, 25263680059, 25286044671, 25307794617, 25328931067, 25349455172, 25369368038, 25388670726,
  25407364331, 25425449984, 25442928689, 25459801403, 25476069174, 25491733004, 25506793904, 25521253007, 25535111229, 25548369437,
  25561028510, 25573089363, 25584552836, 25595419749, 25605690902, 25615367076, 25624449033, 25632937545, 25640833365, 25648137196,
  25654849720, 25660971632, 25666503607, 25671446361, 25675800528, 25679566627, 25682745220, 25685336849, 25687342586, 25688762472,
  25689597019, 25689846719, 25689512044, 25688593443, 25687091345, 25685006158, 25682338268, 25679088005, 25675255713, 25670841712,
  25665846302, 25660269761, 25654112343, 25647374244, 25640055674, 25632156820, 25623677846, 25614618892, 25604980037, 25594761375,
  25583962975, 25572584883, 25560627120, 25548089681, 25534972538, 25521275637, 25506998858, 25492142096, 25476705219, 25460688070,
  25444090464, 25426912190, 25409153526, 25390815149, 25371896667, 25352397746, 25332317934, 25311656751, 25290413776, 25268588467,
  25246180251, 25223189082, 25199614319, 25175455289, 25150711286, 25125381570, 25099465367, 25072961868, 25045870329, 25018189868,
  24989919567, 24961058470, 24931605689, 24901560189, 24870920897, 24839686808, 24807856764, 24775429904, 24742405096, 24708781049,
  24674556426, 24639729843, 24604299869, 24568265145, 24531624140, 24494375271, 24456516902, 24418047342, 24378964977, 24339268002,
  24298954553, 24258022705, 24216470673, 24174296510, 24131497895, 24088072761, 24044018896, 23999333882, 23954015469, 23908061065,
  23861468302, 23814234387, 23766356670, 23717832345, 23668658502, 23618832152, 23568350182, 23517209347, 23465406309, 23412937612,
  23359799674, 23305988796, 23251501109, 23196332744, 23140479528, 23083937125, 23026701027, 22968766542, 22910128781, 22850782647,
  22790722819, 22729943738, 22668439587, 22606204339, 22543231578, 22479514562, 22415046194, 22349818984, 22283825010, 22217055876,
  22149502652, 22081155839, 22012005219, 21942039801, 21871247701, 21799615984, 21727130474, 21653775467, 21579533378, 21504384212,
  21428303904, 21351835795, 21274978145, 21197790793, 21120300985, 21042414299, 20964128933, 20885438799, 20806346321, 20726849640,
  20646946875, 20566636127, 20485911087, 20404774207, 20323223527, 20241257064, 20158872817, 20076064241, 19992824705, 19909161253,
  19825081011, 19740563368, 19655601465, 19570211849, 19484387629, 19398131343, 19311464682, 19224351870, 19136785763, 19048768853,
  18960308567, 18871392700, 18782018822, 18692184465, 18601887151, 18511124360, 18419898646, 18328207461, 18236043051, 18143402760,
  18050289176, 17956699610, 17862641983, 17768102912, 17673063411, 17577531418, 17481504050, 17385071999, 17288060962, 17190551223,
  17092539766, 16994023536, 16894999434, 16795464319, 16695415006, 16594848266, 16493754920, 16392137553, 16289992792, 16187317218,
  16084107359, 15980359693, 15876064453, 15771224208, 15665835273, 15559893919, 15453396334, 15346332191, 15238704046, 15130507931,
  15021739785, 14912395496, 14802470885, 14691961703, 14580863630, 14469165346, 14356869321, 14243971011, 14130465792, 14016348959,
  13901615725, 13786348991, 13670617130, 13554238797, 13437223600, 13319551253, 13201216250, 13082228372, 12962566525, 12842224909,
  12721292634, 12599668501, 12477346322, 12354319814, 12230582532, 12106127913, 11980949271, 11855056897, 11728426619, 11601051308,
  11472923639, 11344054158, 11214417176, 11084004893, 10952828007, 10820859571, 10688148768, 10554648727, 10420331183, 10285187118,
  10149207243, 10012382050, 9874722636, 9736198076, 9596798077, 9456512083, 9315329199, 9173260722, 9030272622, 8886353027,
  8741489732, 8595704461, 8448968045, 8301215083, 8152486103, 8002754612, 7851983473, 7700198523, 7547339577, 7393442035,
  7238431476, 7082329072, 6925106004, 6766741417, 6607219370, 6446515555, 6284604459, 6121467146, 5957079941, 5791418301,
  5624458456, 5456168045, 5286542979, 5115527870, 4943090829, 4769198230, 4593814269, 4416900672, 4238417575, 4058321330,
  3876566409, 3693103360, 3507890612, 3320856160, 3131938047, 2941069067, 2748175493, 2553176399, 2355983084, 2156496661,
  1954611179, 1750195067, 1543106762, 1333183394, 1120234355, 904035691, 684313594, 460732703, 232865390, 0]

private def c171_out : List Nat :=
[0, 174551892, 348505569, 521861030, 694618275, 866777305, 1038338119, 1209300718, 1379665101, 1549431269,
  1718599222, 1887168959, 2055140481, 2222513787, 2389288876, 2555465747, 2721044398, 2886024828, 3050407034, 3214191014,
  3377376764, 3539964279, 3701953555, 3863344587, 4024137368, 4184331890, 4343928145, 4502926124, 4661325817, 4819127212,
  4976330296, 5132935055, 5288941474, 5444349535, 5599159220, 5753370509, 5906983380, 6059997809, 6212413771, 6364231238,
  6515450180, 6666070565, 6816092360, 6965515527, 7114340028, 7262565820, 7410192859, 7557221098, 7703650486, 7849480970,
  7994712493, 8139344994, 8283378410, 8426812672, 8569647709, 8711883446, 8853519802, 8994556692, 9134994027, 9274831713,
  9414069650, 9552707734, 9690745853, 9828183891, 9965021724, 10101259223, 10236896250, 10371932661, 10506368303, 10640203015,
  10773436625, 10906068972, 11038099903, 11169529277, 11300356965, 11430582845, 11560206805, 11689228740, 11817648553, 11945466156,
  12072681468, 12199294416, 12325304933, 12450712961, 12575518448, 12699721349, 12823321627, 12946319250, 13068714193, 13190506438,
  13311695973, 13432282791, 13552266892, 13671648281, 13790426968, 13908602971, 14026176312, 14143147020, 14259515127, 14375280671,
  14490443695, 14605004246, 14718962375, 14832318139, 14945071597, 15057222813, 15168771856, 15279718797, 15390063711, 15499806678,
  15608947779, 15717487101, 15825424733, 15932760767, 16039495297, 16145628421, 16251160239, 16356090856, 16460420378, 16564148911,
  16667276565, 16769803451, 16871729682, 16973055373, 17073780641, 17173905604, 17273430381, 17372355093, 17470679861, 17568404807,
  17665530055, 17762055729, 17857981952, 17953308850, 18048036548, 18142165170, 18235694842, 18328625689, 18420957835, 18512691404,
  18603826520, 18694363306, 18784301883, 18873642373, 18962384896, 19050529570, 19138076513, 19225025840, 19311377665, 19397132100,
  19482289256, 19566849243, 19650812176, 19734178166, 19816947322, 19899119749, 19980695549, 20061674820, 20142057658, 20221844153,
  20301034396, 20379628472, 20457626463, 20535028445, 20611834490, 20688044665, 20763659031, 20838677645, 20913100559, 20986927819,
  21060159464, 21132795528, 21204836040, 21276281021, 21347130487, 21417384446, 21487042902, 21556105851, 21624573283, 21692445180,
  21759721515, 21826402253, 21892487352, 21957976761, 22022870419, 22087168257, 22150870197, 22213976150, 22276486019, 22338399695,
  22399717059, 22460437983, 22520562328, 22580089941, 22639020660, 22697354309, 22755090700, 22812229633, 22868770894, 22924714256,
  22980059477, 23034806301, 23088954457, 23142503659, 23195453606, 23247803979, 23299554442, 23350704643, 23401254211, 23451202756,
  23500549869, 23549295121, 23597438063, 23644978223, 23691915109, 23738248203, 23783976965, 23829100827, 23873619197, 23917531455,
  23960836951, 24003535006, 24045624910, 24087105919, 24127977254, 24168238100, 24207887603, 24246924868, 24285348955, 24323158879,
  24360353605, 24396932045, 24432893052, 24468235418, 24502957866, 24537059044, 24570537517, 24603391756, 24635620124, 24667220854,
  24698195358, 24728545031, 24758271249, 24787375730, 24815860341, 24843726385, 24870975149, 24897607876, 24923625815, 24949030198,
  24973822238, 24998003130, 25021574025, 25044536082, 25066890442, 25088638226, 25109780539, 25130318441, 25150252945, 25169585102,
  25188315996, 25206446586, 25223977784, 25240910594, 25257245974, 25272984891, 25288128433, 25302677473, 25316632836, 25329995359,
  25342765915, 25354945302, 25366534298, 25377533663, 25387944138, 25397766445, 25407001316, 25415649465, 25423711555, 25431188230,
  25438080146, 25444387939, 25450112288, 25455253790, 25459812926, 25463790222, 25467186184, 25470001845, 25472237212, 25473892762,
  25474968953, 25475466220, 25475384979, 25474725625, 25473488531, 25471674050, 25469282479, 25466314129, 25462769288, 25458648223,
  25453951180, 25448678382, 25442829993, 25436406193, 25429407137, 25421832960, 25413683772, 25404959622, 25395660574, 25385786669,
  25375337923, 25364314329, 25352715855, 25340542444, 25327794014, 25314470418, 25300571524, 25286097175, 25271047186, 25255421347,
  25239219421, 25222441657, 25205088702, 25187160139, 25168655611, 25149574642, 25129916728, 25109681426, 25088868170, 25067476365,
  25045505940, 25022956233, 24999826550, 24976116163, 24951824312, 24926950202, 24901493004, 24875451954, 24848826151, 24821614658,
  24793816500, 24765430770, 24736456415, 24706892344, 24676737535, 24645990813, 24614651298, 24582717841, 24550189135, 24517063827,
  24483340519, 24449017764, 24414094189, 24378568249, 24342438346, 24305702832, 24268360002, 24230408230, 24191845699, 24152670533,
  24112880796, 24072474690, 24031450258, 23989805170, 23947537349, 23904644574, 23861124419, 23816974625, 23772192593, 23726775947,
  23680721889, 23634027762, 23586690755, 23538707952, 23490076361, 23440792865, 23390854217, 23340257076, 23288997985, 23237073361,
  23184479505, 23131212549, 23077268624, 23022643561, 22967333027, 22911332519, 22854637350, 22797242638, 22739143295, 22680334008,
  22620809229, 22560563153, 22499589766, 22437882668, 22375435134, 22312240086, 22248290055, 22183577143, 22118092980, 22051828667,
  21984774736, 21916921005, 21848256525, 21778769458, 21708446921, 21637274795, 21565237444, 21492317362, 21418494644, 21343745340,
  21268609966, 21193086791, 21117174075, 21040931657, 20964386783, 20887445032, 20810104601, 20732359401, 20654211857, 20575660110,
  20496702280, 20417336466, 20337556361, 20257364416, 20176758670, 20095737142, 20014297830, 19932434188, 19850139587, 19767421069,
  19684285761, 19600713052, 19516696083, 19432251401, 19347372115, 19262060764, 19176339038, 19090171161, 19003549988, 18916478012,
  18828962660, 18740991727, 18652562784, 18563673361, 18474320981, 18384503124, 18294222345, 18203476095, 18112256620, 18020561264,
  17928392614, 17835747983, 17742635290, 17649041154, 17554946587, 17460359529, 17365277095, 17269789979, 17173723877, 17077159072,
  16980092550, 16882521254, 16784442086, 16685851906, 16586747528, 16487125722, 16386977311, 16286304878, 16185105052, 16083374412,
  15981109488, 15878306756, 15774956451, 15671061141, 15566617141, 15461620722, 15356068071, 15249948863, 15143265653, 15036014472,
  14928191261, 14819791907, 14710812230, 14601247982, 14491094843, 14380341494, 14268990403, 14157037027, 14044476742, 13931304843,
  13817516543, 13703194744, 13588407817, 13472974419, 13356904156, 13240176744, 13122786676, 13004743733, 12886026821, 12766630140,
  12646642800, 12525963601, 12404586357, 12282504783, 12159712435, 12036202750, 11911969043, 11787021603, 11661336260, 11534905884,
  11407723150, 11279798603, 11151106555, 11021639206, 10891407255, 10760383754, 10628617885, 10496062779, 10362690169, 10228491039,
  10093456099, 9957575840, 9820861360, 9683281735, 9544826670, 9405485610, 9265247661, 9124124119, 8982080954, 8839106294,
  8695187934, 8550347598, 8404556117, 8257748090, 8109964045, 7961177488, 7811351283, 7660511267, 7508597256, 7355644649,
  7201579024, 7046421555, 6890143421, 6732723769, 6574146657, 6414387777, 6253421615, 6091229237, 5927786967, 5763070262,
  5597055351, 5429709875, 5261029744, 5090959570, 4919467463, 4746519799, 4572080772, 4396112110, 4218573948, 4039422638,
  3858612652, 3676094538, 3491826724, 3305737206, 3117764028, 2927839982, 2735891342, 2541837182, 2345588801, 2147047313,
  1946106766, 1742635588, 1536492218, 1327513785, 1115509681, 900255952, 681478789, 458842833, 231920455, 0]

private def c172_m0 : List Nat :=
[0, 172502260, 344413296, 515733133, 686461795, 856599307, 1026145693, 1195100977, 1363465182, 1531238332,
  1698420448, 1865011552, 2031011666, 2196420811, 2361239006, 2525466271, 2689102624, 2852148083, 3014602664, 3176466383,
  3337739255, 3498421294, 3658512512, 3818012920, 3976922528, 4135241344, 4292969376, 4450106630, 4606653109, 4762608816,
  4917973751, 5072747914, 5226931301, 5380523908, 5533525727, 5685936749, 5837756962, 5988986353, 6139624905, 6289672599,
  6439129414, 6587995325, 6736270304, 6883954322, 7031047345, 7177549336, 7323460254, 7468780056, 7613508694, 7757646117,
  7901192269, 8044147090, 8186510516, 8328282478, 8469462902, 8610051710, 8750048817, 8889454134, 9028267565, 9166489009,
  9304118358, 9441155496, 9577600302, 9713452646, 9848712390, 9983379387, 10117453482, 10250934527, 10383822384, 10516116923,
  10647818022, 10778925571, 10909439469, 11039359624, 11168685951, 11297418374, 11425556822, 11553101233, 11680051551, 11806407728,
  11932169722, 12057337497, 12181911025, 12305890283, 12429275255, 12552065931, 12674262306, 12795864382, 12916872165, 13037285668,
  13157104909, 13276329910, 13394960699, 13512997309, 13630439778, 13747288151, 13863542475, 13979202802, 14094269188, 14208741694,
  14322620384, 14435905326, 14548596593, 14660694259, 14772198403, 14883109108, 14993426458, 15103150542, 15212281452, 15320819282,
  15428764129, 15536116093, 15642875276, 15749041782, 15854615718, 15959597195, 16063986323, 16167783215, 16270987985, 16373600749,
  16475621624, 16577050729, 16677888184, 16778134110, 16877788629, 16976851864, 17075323938, 17173204975, 17270495100, 17367194437,
  17463303112, 17558821249, 17653748974, 17748086411, 17841833685, 17934990920, 18027558239, 18119535764, 18210923618, 18301721921,
  18391930793, 18481550352, 18570580716, 18659022000, 18746874318, 18834137782, 18920812502, 19006898586, 19092396141, 19177305272,
  19261626089, 19345358698, 19428503203, 19511059704, 19593028296, 19674409073, 19755202123, 19835407531, 19915025380, 19994055750,
  20072498715, 20150354345, 20227622704, 20304303852, 20380397843, 20455904726, 20530824545, 20605157338, 20678903137, 20752061968,
  20824633850, 20896618797, 20968016815, 21038827905, 21109052061, 21178689272, 21247739517, 21316202769, 21384078993, 21451368144,
  21518070171, 21584185013, 21649712600, 21714652854, 21779005685, 21842770997, 21905948682, 21968538621, 22030540686, 22091954739,
  22152780631, 22213018199, 22272667271, 22331727661, 22390199171, 22448081591, 22505374696, 22562078250, 22618192001, 22673715683,
  22728649016, 22782991703, 22836743433, 22889903878, 22942472692, 22994449513, 23045833960, 23096625634, 23146824117, 23196428970,
  23245439734, 23293855929, 23341677053, 23388902580, 23435531960, 23481564618, 23526999953, 23571837336, 23616076109, 23659715586,
  23702755048, 23745193744, 23787030889, 23828265660, 23868897197, 23908924598, 23948346918, 23987163167, 24025372304, 24062973236,
  24099964813, 24136345823, 24172114987, 24207270950, 24241812276, 24275737436, 24309044793, 24341732582, 24373802171, 24405254910,
  24436092130, 24466315145, 24495925609, 24524925325, 24553315536, 24581097468, 24608272304, 24634841235, 24660805433, 24686166054,
  24710924234, 24735081068, 24758637657, 24781595085, 24803954418, 24825716705, 24846882950, 24867454112, 24887431187, 24906815205,
  24925607072, 24943807647, 24961417882, 24978438681, 24994870960, 25010715755, 25025973887, 25040646131, 25054733273, 25068236137,
  25081155471, 25093492005, 25105246451, 25116419500, 25127011827, 25137024117, 25146457035, 25155311199, 25163587207, 25171285668,
  25178407173, 25184952356, 25190921767, 25196315845, 25201135072, 25205379909, 25209051343, 25212149342, 25214674340, 25216626752,
  25218006972, 25218815374, 25219052311, 25218718116, 25217813102, 25216337525, 25214291657, 25211675746, 25208490021, 25204734688,
  25200409932, 25195515880, 25190052674, 25184020432, 25177419251, 25170249205, 25162510307, 25154202586, 25145326046, 25135880669,
  25125866412, 25115283209, 25104130969, 25092409577, 25080118851, 25067258627, 25053828714, 25039828896, 25025258930, 25010118548,
  24994407964, 24978127789, 24961277575, 24943856935, 24925865364, 24907302329, 24888167356, 24868459853, 24848179196, 24827325283,
  24805897424, 24783894898, 24761316951, 24738162797, 24714431614, 24690122548, 24665234810, 24639767473, 24613719576, 24587090120,
  24559878173, 24532082660, 24503702465, 24474736543, 24445183697, 24415043024, 24384313352, 24352993353, 24321081653, 24288576834,
  24255477429, 24221782045, 24187489117, 24152597029, 24117104114, 24081008650, 24044308992, 24007003306, 23969089699, 23930566220,
  23891431053, 23851682226, 23811317396, 23770334469, 23728731211, 23686505184, 23643654115, 23600175393, 23556066629, 23511325015,
  23465947882, 23419932410, 23373275674, 23325974672, 23278026279, 23229427240, 23180174209, 23130263721, 23079692189, 23028455909,
  22976551010, 22923973619, 22870719564, 22816784513, 22762163962, 22706853226, 22650847425, 22594141474, 22536730066, 22478607658,
  22419768454, 22360206448, 22299915251, 22238888151, 22177118084, 22114597599, 22051318817, 21987273391, 21922452445, 21856846540,
  21790445527, 21723238492, 21655213639, 21586358131, 21516657905, 21446097387, 21374659143, 21302323356, 21229066185, 21155424650,
  21081397045, 21006981639, 20932176692, 20857042043, 20781604938, 20705770956, 20629538294, 20552900863, 20475861088, 20398417110,
  20320567049, 20242309004, 20163636668, 20084552492, 20005054515, 19925140756, 19844809213, 19764053340, 19682866508, 19601255759,
  19519228220, 19436763280, 19353854080, 19270517167, 19186745650, 19102542068, 19017928110, 18932868001, 18847354597, 18761390390,
  18674982807, 18588119643, 18500798468, 18413016814, 18324772203, 18236062115, 18146889105, 18057250623, 17967138916, 17876551328,
  17785490447, 17693953585, 17601948661, 17509462294, 17416475496, 17322996207, 17229021542, 17134642195, 17039683862, 16944226826,
  16848268072, 16751804545, 16654833146, 16557350734, 16459354124, 16360840087, 16261799444, 16162234780, 16062142723, 15961519852,
  15860362697, 15758667734, 15656425197, 15553637656, 15450301425, 15346412775, 15241967893, 15136956454, 15031381013, 14925237601,
  14818522158, 14711230572, 14603358664, 14494902185, 14385856815, 14276211235, 14165967913, 14055122306, 13943669790, 13831605660,
  13718925129, 13605711098, 13492031940, 13377706311, 13262743817, 13147124173, 13030841873, 12913906699, 12796297555, 12678008642,
  12559129070, 12439557640, 12319288164, 12198314359, 12076629780, 11954227864, 11831101926, 11707262255, 11582684681, 11457362074,
  11331287108, 11204470330, 11076886051, 10948526471, 10819402289, 10689486557, 10558828457, 10427381120, 10295116279, 10162024917,
  10028097746, 9893325256, 9757718545, 9621246689, 9483899393, 9345666102, 9206535922, 9066520149, 8925584753, 8783717862,
  8640907270, 8497174702, 8352490990, 8206790731, 8060114454, 7912435666, 7763717230, 7613984983, 7463178741, 7311333903,
  7158376047, 7004326347, 6849155982, 6692844099, 6535374755, 6376723643, 6216865250, 6055780640, 5893446138, 5729837202,
  5564930060, 5398692352, 5231119989, 5062157584, 4891773246, 4719933351, 4546602093, 4371741200, 4195310806, 4017267264,
  3837565046, 3656154701, 3472994656, 3288012907, 3101147498, 2912331221, 2721490350, 2528543959, 2333403347, 2135969627,
  1936136849, 1733773440, 1528737838, 1320867174, 1109970838, 895824878, 678155484, 456627296, 230812686, 0]

private def c172_out : List Nat :=
[0, 172497919, 344404629, 515720156, 686444524, 856577757, 1026119880, 1195070917, 1363430891, 1531199825,
  1698377741, 1864964662, 2030960609, 2196365602, 2361179662, 2525402808, 2689035059, 2852076432, 3014526944, 3176386611,
  3337655448, 3498333468, 3658420684, 3817917107, 3976822747, 4135137613, 4292861712, 4449995049, 4606537629, 4762489454,
  4917850525, 5072620841, 5226800399, 5380389194, 5533387219, 5685794465, 5837610920, 5988836570, 6139471399, 6289515388,
  6438968516, 6587830758, 6736102087, 6883782473, 7030871882, 7177370277, 7323277618, 7468593861, 7613318959, 7757452860,
  7900995508, 8043946844, 8186306804, 8328075319, 8469252315, 8609837713, 8749831429, 8889233374, 9028043452, 9166261562,
  9303887596, 9440921438, 9577362967, 9713212053, 9848468558, 9983132336, 10117203231, 10250681095, 10383565790, 10515857187,
  10647555164, 10778659609, 10909170423, 11039087514, 11168410797, 11297140195, 11425275638, 11552817063, 11679764415, 11806117646,
  11931876713, 12057041581, 12181612222, 12305588613, 12428970738, 12551758587, 12673952155, 12795551443, 12916556458, 13036967213,
  13156783725, 13276006017, 13394634117, 13512668058, 13630107879, 13746953623, 13863205338, 13978863076, 14093926894, 14208396852,
  14322273014, 14435555448, 14548244227, 14660339425, 14771841121, 14882749398, 14993064341, 15102786038, 15211914580, 15320450062,
  15428392581, 15535742237, 15642499133, 15748663372, 15854235061, 15959214311, 16063601232, 16167395937, 16270598541, 16373209159,
  16475227908, 16576654907, 16677490276, 16777734136, 16877386609, 16976447818, 17074917886, 17172796937, 17270085096, 17366782487,
  17462889236, 17558405467, 17653331305, 17747666876, 17841412303, 17934567711, 18027133223, 18119108961, 18210495047, 18301291603,
  18391498747, 18481116599, 18570145275, 18658584891, 18746435561, 18833697397, 18920370508, 19006455003, 19091950988, 19176858569,
  19261177856, 19344908955, 19428051969, 19510606998, 19592574138, 19673953482, 19754745119, 19834949133, 19914565608, 19993594623,
  20072036253, 20149890567, 20227157630, 20303837501, 20379930234, 20455435879, 20530354479, 20604686072, 20678430690, 20751588359,
  20824159099, 20896142922, 20967539836, 21038349841, 21108572931, 21178209094, 21247258311, 21315720554, 21383595787, 21450883966,
  21517585040, 21583698948, 21649225620, 21714164977, 21778516931, 21842281384, 21905458228, 21968047345, 22030048607, 22091461875,
  22152287000, 22212523820, 22272172162, 22331231841, 22389702658, 22447584404, 22504876853, 22561579769, 22617692901, 22673215982,
  22728148732, 22782490854, 22836242037, 22889401953, 22941970256, 22993946584, 23045330556, 23096121773, 23146319817, 23195924248,
  23244934608, 23293350417, 23341171173, 23388396350, 23435025397, 23481057740, 23526492777, 23571329879, 23615568389, 23659207620,
  23702246854, 23744685340, 23786522292, 23827756887, 23868388265, 23908415524, 23947837720, 23986653861, 24024862908, 24062463767,
  24099455288, 24135836259, 24171605400, 24206761358, 24241302695, 24275227883, 24308535285, 24341223136, 24373292803, 24404745636,
  24435582967, 24465806109, 24495416716, 24524416591, 24552806978, 24580589102, 24607764146, 24634333300, 24660297737, 24685658612,
  24710417062, 24734574181, 24758131071, 24781088815, 24803448479, 24825211112, 24846377718, 24866949256, 24886926722, 24906311146,
  24925103433, 24943304443, 24960915127, 24977936390, 24994369147, 25010214433, 25025473071, 25040145835, 25054233511, 25067736923,
  25080656819, 25092993929, 25104748963, 25115922615, 25126515558, 25136528477, 25145962038, 25154816858, 25163093535, 25170792678,
  25177914878, 25184460768, 25190430900, 25195825712, 25200645685, 25204891281, 25208563486, 25211662269, 25214188063, 25216141283,
  25217522323, 25218331558, 25218569340, 25218236002, 25217331857, 25215857161, 25213812185, 25211197179, 25208012370, 25204257965,
  25199934149, 25195041049, 25189578805, 25183547537, 25176947341, 25169778292, 25162040402, 25153733700, 25144858190, 25135413854,
  25125400649, 25114818509, 25103667342, 25091947034, 25079657403, 25066798284, 25053369487, 25039370795, 25024801966, 25009662731,
  24993953304, 24977674296, 24960825260, 24943405808, 24925415435, 24906853608, 24887719853, 24868013577, 24847734157, 24826881491,
  24805454889, 24783453630, 24760876960, 24737724091, 24713994204, 24689686443, 24664800019, 24639334006, 24613287442, 24586659328,
  24559448732, 24531654579, 24503275754, 24474311210, 24444759751, 24414620474, 24383892207, 24352573621, 24320663344, 24288159956,
  24255061991, 24221368055, 24187076584, 24152185961, 24116694520, 24080600538, 24043902370, 24006598183, 23968686083, 23930164119,
  23891030476, 23851283180, 23810919889, 23769938510, 23728336808, 23686112345, 23643262847, 23599785704, 23555678527, 23510938508,
  23465562978, 23419549116, 23372893997, 23325594620, 23277647860, 23229050461, 23179799078, 23129890245, 23079320376, 23028085766,
  22976182544, 22923606837, 22870354474, 22816421121, 22761802276, 22706493253, 22650489172, 22593784948, 22536375274, 22478254607,
  22419417150, 22359856898, 22299567462, 22238542129, 22176773836, 22114255132, 22050978138, 21986934506, 21922115360, 21856511262,
  21790112062, 21722906847, 21654883820, 21586030145, 21516331758, 21445773085, 21374336693, 21302002764, 21228747457, 21155107786,
  21081082045, 21006668503, 20931865420, 20856732635, 20781297394, 20705465276, 20629234477, 20552598910, 20475560999, 20398118885,
  20320270687, 20242014506, 20163344034, 20084261722, 20004765609, 19924853714, 19844524035, 19763770026, 19682585058, 19600976173,
  19518950498, 19436487422, 19353580086, 19270245037, 19186475384, 19102273666, 19017661572, 18932603327, 18847091787, 18761129444,
  18674723725, 18587862425, 18500543114, 18412763324, 18324520577, 18235812353, 18146641207, 18057004589, 17966894746, 17876309022,
  17785250005, 17693715006, 17601711946, 17509227442, 17416242508, 17322765082, 17228792281, 17134414798, 17039458329, 16944003157,
  16848046267, 16751584604, 16654615069, 16557134521, 16459139775, 16360627602, 16261588823, 16162026023, 16061935830, 15961314823,
  15860159531, 15758466432, 15656225759, 15553440082, 15450105715, 15346218929, 15241775911, 15136766336, 15031192759, 14925051211,
  14818337632, 14711047910, 14603177866, 14494723251, 14385679745, 14276036029, 14165794571, 14054950828, 13943500176, 13831437910,
  13718759243, 13605547076, 13491869782, 13377546016, 13262585386, 13146967606, 13030687170, 12913753860, 12796146580, 12677859531,
  12558981823, 12439412257, 12319144645, 12198172704, 12076489989, 11954089937, 11830965863, 11707128056, 11582552346, 11457231602,
  11331158500, 11204343586, 11076761171, 10948403455, 10819281137, 10689367268, 10558711032, 10427265559, 10295002582, 10161913084,
  10027987776, 9893217150, 9757612303, 9621142311, 9483796879, 9345565452, 9206437136, 9066423226, 8925489694, 8783624667,
  8640815939, 8497085235, 8352403386, 8206704991, 8060030578, 7912353654, 7763637082, 7613906699, 7463102321, 7311259347,
  7158303355, 7004255519, 6849087018, 6692776999, 6535309519, 6376660271, 6216803742, 6055720996, 5893388358, 5729781286,
  5564876008, 5398640164, 5231069665, 5062109124, 4891726650, 4719888618, 4546559224, 4371700194, 4195271664, 4017229986,
  3837529632, 3656121151, 3472962970, 3287983085, 3101119540, 2912305127, 2721466120, 2528521593, 2333382845, 2135950989,
  1936120075, 1733758530, 1528724792, 1320855991, 1109961519, 895817423, 678149893, 456623569, 230810823, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 579 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 449 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 100246803 101023910 1000000 tailC_130_1024 449 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 302560701880 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    302560701880 * 777107 ^ 100 ≤ 4 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 4 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 579, (runPrimalTours 579 130 1024 100 (gsInitList180 579)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 579) (b := 130) (epsP := 1024) (s_sub_b := 449) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 100246803) (bp := 101023910) (p := 777107) (q := 1000000)
    (D := 1000000000) (A := 302560701880) (B := 4) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 579 169 44000 2 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 410) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 579 170 44000 5 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 409) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 579 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 408) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 579 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 407) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 579 172 44000 7 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 407) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 579 172 44000 21 c171_out = c172_out := by
  have ha0 : runPrimalTours 579 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 579 172 44000 21 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 579 172 44000 t c171_out) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 579 172 44000 14 7 c171_out).trans
        ((congrArg (runPrimalTours 579 172 44000 7) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 579 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 579 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 172497773 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 579 W14_D_FIN W14_EPS_172 (runCone 579 w14OuterCone c172_out) = 172497773 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 172497773 D24 (1708583 * 1708583) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 579 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 579 579 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 579 579 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 579, (gsSchedUQ24_180 579 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 579 w14OuterStages = (runPrimalTours 579 172 W14_EPS_172 21 (runPrimalTours 579 171 W14_EPS_172 2 (runPrimalTours 579 170 W14_EPS_172 5 (runPrimalTours 579 169 W14_EPS_172 2 (runPrimalTours 579 130 W14_EPS_PRE 100 (gsInitList180 579)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 579 w14OuterStages = (runPrimalTours 579 172 44000 21 (runPrimalTours 579 171 44000 2 (runPrimalTours 579 170 44000 5 (runPrimalTours 579 169 44000 2 (runPrimalTours 579 130 1024 100 (gsInitList180 579)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 579, (runPrimalTours 579 169 44000 2 (runPrimalTours 579 130 1024 100 (gsInitList180 579))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h_stage0_le r hr
  have h2 : ∀ r ≤ 579, (runPrimalTours 579 170 44000 5 (runPrimalTours 579 169 44000 2 (runPrimalTours 579 130 1024 100 (gsInitList180 579)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h1 r hr
  have h3 : ∀ r ≤ 579, (runPrimalTours 579 171 44000 2 (runPrimalTours 579 170 44000 5 (runPrimalTours 579 169 44000 2 (runPrimalTours 579 130 1024 100 (gsInitList180 579))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 579 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 579) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 579) (le_refl 579)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 579) (le_refl 579)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 172497773 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 579 W14_D_FIN W14_EPS_172
            (runCone 579 w14OuterCone (gsSchedUQ24_180 579 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 579 W14_D_FIN W14_EPS_172 (runCone 579 w14OuterCone c172_out) := hmono_n
      _ = 172497773 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((172497773 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1708583 * 1708583 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
