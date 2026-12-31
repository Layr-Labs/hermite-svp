import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 504` Hermite Multiplier (`gamma = 888344 / 10000 = 88.834400`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 171x4 -> 172x25` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `150550242` (`gamma_exact = 88.831991 <= 88.834400`).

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
def W14_GAMMA_NUM : Nat := 888344
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 171 4 W14_EPS_172
  , .primal 172 25 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨172, 172, W14_EPS_172⟩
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
[0, 1270521664, 2535991552, 3796409664, 5051776000, 6302090560, 7547353344, 8787564352, 10022723584, 11252831040,
  12477886720, 13697890624, 14912842752, 16122743104, 17327591680, 18527388480, 19722133504, 20911826752, 22096468224, 23276057920,
  24450595840, 25620081984, 26784516352, 27943898944, 29098229760, 30247508800, 31391736064, 32530911552, 33665035264, 34794107200,
  35918127360, 37037095744, 38151012352, 39259877184, 40363690240, 41462451520, 42556161024, 43644818752, 44728424704, 45806978880,
  46880481280, 47948931904, 49012330752, 50070677824, 51123973120, 52172216640, 53215408384, 54253548352, 55286636544, 56314672960,
  57337657600, 58355590464, 59368471552, 60376300864, 61379078400, 62376804160, 63369478144, 64357100352, 65339670784, 66317189440,
  67289656320, 68257071424, 69219434752, 70176746304, 71129006080, 72076214080, 73018370304, 73955474752, 74887527424, 75814528320,
  76736477440, 77653374784, 78565220352, 79472014144, 80373756160, 81270446400, 82162084864, 83048671552, 83930206464, 84806689600,
  85678120960, 86544500544, 87405828352, 88262104384, 89113328640, 89959501120, 90800621824, 91636690752, 92467707904, 93293673280,
  94114586880, 94930448704, 95741258752, 96547017024, 97347723520, 98143378240, 98933981184, 99719532352, 100500031744, 101275479360,
  102045875200, 102811219264, 103571511552, 104326752064, 105076940800, 105822077760, 106562162944, 107297196352, 108027177984, 108752107840,
  109471985920, 110186812224, 110896586752, 111601309504, 112300980480, 112995599680, 113685167104, 114369682752, 115049146624, 115723558720,
  116392919040, 117057227584, 117716484352, 118370689344, 119019842560, 119663944000, 120302993664, 120936991552, 121565937664, 122189832000,
  122808674560, 123422465344, 124031204352, 124634891584, 125233527040, 125827110720, 126415642624, 126999122752, 127577551104, 128150927680,
  128719252480, 129282525504, 129840746752, 130393916224, 130942033920, 131485099840, 132023113984, 132556076352, 133083986944, 133606845760,
  134124652800, 134637408064, 135145111552, 135647763264, 136145363200, 136637911360, 137125407744, 137607852352, 138085245184, 138557586240,
  139024875520, 139487113024, 139944298752, 140396432704, 140843514880, 141285545280, 141722523904, 142154450752, 142581325824, 143003149120,
  143419920640, 143831640384, 144238308352, 144639924544, 145036488960, 145428001600, 145814462464, 146195871552, 146572228864, 146943534400,
  147309788160, 147670990144, 148027140352, 148378238784, 148724285440, 149065280320, 149401223424, 149732114752, 150057954304, 150378742080,
  150694478080, 151005162304, 151310794752, 151611375424, 151906904320, 152197381440, 152482806784, 152763180352, 153038502144, 153308772160,
  153573990400, 153834156864, 154089271552, 154339334464, 154584345600, 154824304960, 155059212544, 155289068352, 155513872384, 155733624640,
  155948325120, 156157973824, 156362570752, 156562115904, 156756609280, 156946050880, 157130440704, 157309778752, 157484065024, 157653299520,
  157817482240, 157976613184, 158130692352, 158279719744, 158423695360, 158562619200, 158696491264, 158825311552, 158949080064, 159067796800,
  159181461760, 159290074944, 159393636352, 159492145984, 159585603840, 159674009920, 159757364224, 159835666752, 159908917504, 159977116480,
  160040263680, 160098359104, 160151402752, 160199394624, 160242334720, 160280223040, 160313059584, 160340844352, 160363577344, 160381258560,
  160393888000, 160401465664, 160403991552, 160401465664, 160393888000, 160381258560, 160363577344, 160340844352, 160313059584, 160280223040,
  160242334720, 160199394624, 160151402752, 160098359104, 160040263680, 159977116480, 159908917504, 159835666752, 159757364224, 159674009920,
  159585603840, 159492145984, 159393636352, 159290074944, 159181461760, 159067796800, 158949080064, 158825311552, 158696491264, 158562619200,
  158423695360, 158279719744, 158130692352, 157976613184, 157817482240, 157653299520, 157484065024, 157309778752, 157130440704, 156946050880,
  156756609280, 156562115904, 156362570752, 156157973824, 155948325120, 155733624640, 155513872384, 155289068352, 155059212544, 154824304960,
  154584345600, 154339334464, 154089271552, 153834156864, 153573990400, 153308772160, 153038502144, 152763180352, 152482806784, 152197381440,
  151906904320, 151611375424, 151310794752, 151005162304, 150694478080, 150378742080, 150057954304, 149732114752, 149401223424, 149065280320,
  148724285440, 148378238784, 148027140352, 147670990144, 147309788160, 146943534400, 146572228864, 146195871552, 145814462464, 145428001600,
  145036488960, 144639924544, 144238308352, 143831640384, 143419920640, 143003149120, 142581325824, 142154450752, 141722523904, 141285545280,
  140843514880, 140396432704, 139944298752, 139487113024, 139024875520, 138557586240, 138085245184, 137607852352, 137125407744, 136637911360,
  136145363200, 135647763264, 135145111552, 134637408064, 134124652800, 133606845760, 133083986944, 132556076352, 132023113984, 131485099840,
  130942033920, 130393916224, 129840746752, 129282525504, 128719252480, 128150927680, 127577551104, 126999122752, 126415642624, 125827110720,
  125233527040, 124634891584, 124031204352, 123422465344, 122808674560, 122189832000, 121565937664, 120936991552, 120302993664, 119663944000,
  119019842560, 118370689344, 117716484352, 117057227584, 116392919040, 115723558720, 115049146624, 114369682752, 113685167104, 112995599680,
  112300980480, 111601309504, 110896586752, 110186812224, 109471985920, 108752107840, 108027177984, 107297196352, 106562162944, 105822077760,
  105076940800, 104326752064, 103571511552, 102811219264, 102045875200, 101275479360, 100500031744, 99719532352, 98933981184, 98143378240,
  97347723520, 96547017024, 95741258752, 94930448704, 94114586880, 93293673280, 92467707904, 91636690752, 90800621824, 89959501120,
  89113328640, 88262104384, 87405828352, 86544500544, 85678120960, 84806689600, 83930206464, 83048671552, 82162084864, 81270446400,
  80373756160, 79472014144, 78565220352, 77653374784, 76736477440, 75814528320, 74887527424, 73955474752, 73018370304, 72076214080,
  71129006080, 70176746304, 69219434752, 68257071424, 67289656320, 66317189440, 65339670784, 64357100352, 63369478144, 62376804160,
  61379078400, 60376300864, 59368471552, 58355590464, 57337657600, 56314672960, 55286636544, 54253548352, 53215408384, 52172216640,
  51123973120, 50070677824, 49012330752, 47948931904, 46880481280, 45806978880, 44728424704, 43644818752, 42556161024, 41462451520,
  40363690240, 39259877184, 38151012352, 37037095744, 35918127360, 34794107200, 33665035264, 32530911552, 31391736064, 30247508800,
  29098229760, 27943898944, 26784516352, 25620081984, 24450595840, 23276057920, 22096468224, 20911826752, 19722133504, 18527388480,
  17327591680, 16122743104, 14912842752, 13697890624, 12477886720, 11252831040, 10022723584, 8787564352, 7547353344, 6302090560,
  5051776000, 3796409664, 2535991552, 1270521664, 0]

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
[0, 182092609, 363465603, 544118959, 724052655, 903266669, 1081760980, 1259535567, 1436590409, 1612925486,
  1788540779, 1963436269, 2137611938, 2311067770, 2483803748, 2655819857, 2827116084, 2997692415, 3167548838, 3336685343,
  3505101920, 3672798561, 3839775259, 4006032008, 4171568804, 4336385644, 4500482526, 4663859450, 4826516417, 4988453429,
  5149670491, 5310167608, 5469944787, 5629002037, 5787339368, 5944956791, 6101854320, 6258031970, 6413489757, 6568227698,
  6722245812, 6875544120, 7028122644, 7179981407, 7331120434, 7481539750, 7631239383, 7780219360, 7928479712, 8076020468,
  8222841661, 8368943323, 8514325487, 8658988188, 8802931462, 8946155344, 9088659871, 9230445081, 9371511012, 9511857702,
  9651485191, 9790393518, 9928582722, 10066052843, 10202803922, 10338835998, 10474149111, 10608743300, 10742618605, 10875775065,
  11008212718, 11139931602, 11270931754, 11401213211, 11530776007, 11659620177, 11787745754, 11915152769, 12041841252, 12167811231,
  12293062733, 12417595783, 12541410403, 12664506613, 12786884431, 12908543872, 13029484948, 13149707668, 13269212038, 13387998061,
  13506065735, 13623415056, 13740046015, 13855958599, 13971152790, 14085628565, 14199385896, 14312424750, 14424745089, 14536346867,
  14647230034, 14757394532, 14866840296, 14975567254, 15083575326, 15190864423, 15297434449, 15403285297, 15508416851, 15612828985,
  15716521562, 15819494433, 15921747437, 16023280398, 16124093129, 16224185425, 16323557066, 16422207813, 16520137447, 16617345765,
  16713832583, 16809597732, 16904641060, 16998962430, 17092561726, 17185438843, 17277593690, 17369026191, 17459736284, 17549723920,
  17638989064, 17727531694, 17815351800, 17902449384, 17988824459, 18074477051, 18159407195, 18243614939, 18327100339, 18409863461,
  18491904381, 18573223185, 18653819966, 18733694826, 18812847875, 18891279230, 18968989016, 19045977365, 19122244416, 19197790313,
  19272615206, 19346719251, 19420102610, 19492765448, 19564707935, 19635930245, 19706432556, 19776215050, 19845277916, 19913621357,
  19981245576, 20048150777, 20114337166, 20179804949, 20244554332, 20308585522, 20371898723, 20434494145, 20496371996, 20557532482,
  20617975806, 20677702169, 20736711769, 20795004801, 20852581456, 20909441921, 20965586379, 21021015008, 21075727982, 21129725469,
  21183007631, 21235574624, 21287426599, 21338563701, 21388986069, 21438693834, 21487687119, 21535966037, 21583530692, 21630381180,
  21676517586, 21721939983, 21766648435, 21810642993, 21853923698, 21896490576, 21938343643, 21979482898, 22019908330, 22059619914,
  22098617606, 22136901349, 22174471069, 22211326673, 22247468054, 22282895083, 22317607616, 22351605486, 22384888507, 22417456473,
  22449309154, 22480446298, 22510867630, 22540572850, 22569561632, 22597833624, 22625388447, 22652225692, 22678344921, 22703745667,
  22728427429, 22752389674, 22775631832, 22798153297, 22819953424, 22841031528, 22861386883, 22881018718, 22899926215, 22918108509,
  22935564683, 22952293767, 22968294731, 22983566487, 22998107881, 23011917690, 23024994618, 23037337291, 23048944250, 23059813943,
  23069944719, 23079334818, 23087982357, 23095885320, 23103041537, 23109448664, 23115104147, 23120010108, 23124168715, 23127582016,
  23130251898, 23132180293, 23133369097, 23133820889, 23133536888, 23132518919, 23130768772, 23128288200, 23125078916, 23121142599,
  23116480888, 23111095386, 23104987613, 23098159096, 23090611326, 23082345756, 23073363800, 23063666835, 23053256151, 23042133050,
  23030298794, 23017754608, 23004501677, 22990541098, 22975873979, 22960501389, 22944424358, 22927643876, 22910160894, 22891976322,
  22873091031, 22853505798, 22833221412, 22812238621, 22790558133, 22768180614, 22745106688, 22721337612, 22696875159, 22671719693,
  22645871650, 22619331307, 22592098896, 22564174722, 22535558926, 22506251603, 22476253533, 22445564712, 22414185088, 22382114561,
  22349352983, 22315900156, 22281755832, 22246919845, 22211391844, 22175171425, 22138258133, 22100651595, 22062351245, 22023356462,
  21983666710, 21943281252, 21902199734, 21860421444, 21817945459, 21774770794, 21730896399, 21686321160, 21641044056, 21595063837,
  21548379184, 21500988706, 21452890940, 21404084520, 21354567829, 21304339173, 21253396775, 21201739041, 21149364163, 21096269845,
  21042454121, 20987914836, 20932649566, 20876656104, 20819931799, 20762474291, 20704280667, 20645348198, 20585673957, 20525254877,
  20464087794, 20402169380, 20339496138, 20276064452, 20211870551, 20146910507, 20081180237, 20014675443, 19947391827, 19879324700,
  19810469164, 19740820101, 19670372156, 19599119722, 19527056930, 19454177620, 19380475330, 19305943269, 19230574379, 19154361104,
  19077295469, 18999369047, 18920572909, 18840897574, 18760332954, 18678868281, 18596492057, 18513191864, 18428954295, 18343764800,
  18257607483, 18170464857, 18082317481, 17993143510, 17902918035, 17811611358, 17719829033, 17627578982, 17534847826, 17441616581,
  17347893188, 17253674766, 17159052011, 17063850622, 16968150886, 16871949790, 16775244282, 16678031266, 16580307605, 16482070116,
  16383315574, 16284034803, 16184230391, 16083898969, 15983037121, 15881641379, 15779708224, 15677227893, 15574202959, 15470629740,
  15366504512, 15261823465, 15156576278, 15050765510, 14944387197, 14837437284, 14729911662, 14621806155, 14513116521, 14403838443,
  14293960607, 14183485487, 14072408544, 13960725159, 13848430632, 13735520182, 13622076715, 13508168609, 13393614526, 13278424078,
  13162576986, 13046067749, 12928906155, 12811071116, 12692556839, 12573452440, 12453656727, 12333163519, 12211966540, 12090059352,
  11967435400, 11844088006, 11720027469, 11595229625, 11469687353, 11343393337, 11216358132, 11088556057, 10959979323, 10830638638,
  10700507064, 10569633794, 10437971968, 10305493332, 10172188880, 10038049334, 9903065198, 9767247582, 9630565575, 9493008895,
  9354567002, 9215229015, 9075006246, 8933864681, 8791792463, 8648777404, 8504841246, 8359954839, 8214052800, 8067175677,
  7919296998, 7770379648, 7620449486, 7469446352, 7317405670, 7164253045, 7010009677, 6854646776, 6698143518, 6540483993,
  6381643928, 6221597846, 6060326849, 5897807303, 5734014709, 5568925342, 5402506891, 5234755320, 5065615298, 4895054996,
  4723040856, 4549537143, 4374505664, 4197906638, 4019696510, 3839829855, 3658257334, 3474937501, 3289798492, 3102778509,
  2913810523, 2722821012, 2529729287, 2334446922, 2136875357, 1936909031, 1734416849, 1529257846, 1321269920, 1110263485,
  896016020, 678255865, 456651242, 230781684, 0]

private def eVec130 : List Nat :=
[0, 9246111, 18459771, 27640709, 36788656, 45903347, 54984519, 64031910, 73045262, 82024318,
  90968825, 99878531, 108753187, 117592546, 126396363, 135164397, 143896409, 152592161, 161251418, 169873948,
  178459522, 187007912, 195518893, 203992242, 212427739, 220825167, 229184311, 237504957, 245786895, 254029917,
  262233817, 270398394, 278523444, 286608772, 294654180, 302659475, 310624466, 318548965, 326432785, 334275742,
  342077656, 349838347, 357557638, 365235356, 372871328, 380465384, 388017359, 395527087, 402994405, 410419155,
  417801177, 425140317, 432436421, 439689340, 446898924, 454065028, 461187507, 468266221, 475301031, 482291798,
  489238390, 496140673, 502998518, 509811796, 516580382, 523304153, 529982987, 536616766, 543205373, 549748693,
  556246615, 562699027, 569105823, 575466895, 581782141, 588051459, 594274750, 600451915, 606582861, 612667494,
  618705723, 624697458, 630642614, 636541105, 642392849, 648197764, 653955773, 659666798, 665330764, 670947600,
  676517234, 682039597, 687514623, 692942246, 698322404, 703655036, 708940082, 714177486, 719367192, 724509146,
  729603298, 734649596, 739647994, 744598444, 749500904, 754355330, 759161682, 763919920, 768630008, 773291910,
  777905593, 782471025, 786988174, 791457014, 795877517, 800249658, 804573414, 808848762, 813075685, 817254166,
  821384194, 825465759, 829498855, 833483479, 837419629, 841307309, 845146525, 848937283, 852679595, 856373475,
  860018938, 863616004, 867164694, 870665031, 874117043, 877520758, 880876207, 884183425, 887442446, 890653310,
  893816057, 896930730, 899997373, 903016034, 905986763, 908909610, 911784628, 914611874, 917391405, 920123279,
  922807559, 925444307, 928033588, 930575469, 933070019, 935517308, 937917407, 940270391, 942576335, 944835315,
  947047412, 949212703, 951331273, 953403202, 955428577, 957407484, 959340009, 961226242, 963066274, 964860196,
  966608100, 968310082, 969966238, 971576663, 973141455, 974660716, 976134543, 977563040, 978946309, 980284454,
  981577579, 982825791, 984029196, 985187903, 986302021, 987371659, 988396928, 989377941, 990314810, 991207648,
  992056570, 992861692, 993623129, 994340999, 995015419, 995646508, 996234384, 996779169, 997280983, 997739946,
  998156182, 998529812, 998860961, 999149752, 999396309, 999600759, 999763226, 999883837, 999962720, 1000000000,
  999995807, 999950268, 999863512, 999735669, 999566869, 999357241, 999106917, 998816027, 998484702, 998113075,
  997701278, 997249444, 996757704, 996226193, 995655043, 995044389, 994394364, 993705104, 992976742, 992209414,
  991403255, 990558399, 989674983, 988753142, 987793012, 986794730, 985758431, 984684252, 983572331, 982422802,
  981235804, 980011473, 978749947, 977451363, 976115857, 974743568, 973334632, 971889333, 970407948, 968890757,
  967338034, 965750053, 964127085, 962469399, 960777262, 959050939, 957290694, 955496786, 953669476, 951809019,
  949915672, 947989686, 946031314, 944040803, 942018402, 939964356, 937878907, 935762299, 933614770, 931436557,
  929227898, 926989027, 924720175, 922421574, 920093452, 917736037, 915349553, 912934224, 910490273, 908017919,
  905517381, 902988875, 900432617, 897848821, 895237697, 892599457, 889934309, 887242460, 884524115, 881779478,
  879008751, 876212135, 873389830, 870542032, 867668938, 864770743, 861847639, 858899819, 855927471, 852930786,
  849909949, 846865148, 843796566, 840704386, 837588790, 834449958, 831288068, 828103299, 824895825, 821665822,
  818413463, 815138919, 811842363, 808523962, 805183885, 801822298, 798439368, 795035258, 791610131, 788164149,
  784697473, 781210260, 777702671, 774174860, 770626984, 767059198, 763471653, 759864503, 756237898, 752591987,
  748926920, 745242843, 741539903, 737818245, 734078013, 730319350, 726542397, 722747295, 718934185, 715103203,
  711254488, 707388177, 703504404, 699603304, 695685011, 691749655, 687797370, 683828284, 679842528, 675840229,
  671821514, 667786511, 663735344, 659668137, 655585014, 651486098, 647371509, 643241369, 639095797, 634934912,
  630758831, 626567672, 622361550, 618140580, 613904878, 609654555, 605389725, 601110499, 596816988, 592509302,
  588187549, 583851839, 579502278, 575138972, 570762029, 566371552, 561981075, 557590598, 553200121, 548809644,
  544419167, 540028690, 535638213, 531247736, 526857259, 522466782, 518076305, 513685828, 509295351, 504904874,
  500514397, 496123920, 491733443, 487342966, 482952489, 478562012, 474171535, 469781058, 465390581, 461000104,
  456609627, 452219150, 447828673, 443438196, 439047719, 434657242, 430266765, 425876288, 421485811, 417095334,
  412704857, 408314380, 403923903, 399533426, 395142949, 390752472, 386361995, 381971518, 377581041, 373190564,
  368800087, 364409610, 360019133, 355628656, 351238179, 346847702, 342457225, 338066748, 333676271, 329285794,
  324895317, 320504840, 316114363, 311723886, 307333409, 302942932, 298552455, 294161978, 289771501, 285381024,
  280990547, 276600070, 272209593, 267819116, 263428639, 259038162, 254647685, 250257208, 245866731, 241476254,
  237085777, 232695300, 228304823, 223914346, 219523869, 215133392, 210742915, 206352438, 201961961, 197571484,
  193181007, 188790530, 184400053, 180009576, 175619099, 171228622, 166838145, 162447668, 158057191, 153666714,
  149276237, 144885760, 140495283, 136104806, 131714329, 127323852, 122933375, 118542898, 114152421, 109761944,
  105371467, 100980990, 96590513, 92200036, 87809559, 83419082, 79028604, 74638126, 70247648, 65857170,
  61466692, 57076214, 52685736, 48295258, 43904780, 39514302, 35123824, 30733346, 26342868, 21952390,
  17561912, 13171434, 8780956, 4390478, 0]

private def u130 : List Nat :=
[0, 182092610, 363465604, 544118960, 724052656, 903266670, 1081760981, 1259535568, 1436590410, 1612925487,
  1788540780, 1963436270, 2137611939, 2311067771, 2483803749, 2655819858, 2827116085, 2997692416, 3167548839, 3336685344,
  3505101921, 3672798562, 3839775260, 4006032009, 4171568805, 4336385645, 4500482527, 4663859451, 4826516418, 4988453430,
  5149670492, 5310167609, 5469944788, 5629002038, 5787339369, 5944956792, 6101854321, 6258031971, 6413489758, 6568227699,
  6722245813, 6875544121, 7028122645, 7179981408, 7331120435, 7481539751, 7631239384, 7780219361, 7928479713, 8076020469,
  8222841662, 8368943324, 8514325488, 8658988189, 8802931463, 8946155345, 9088659872, 9230445082, 9371511013, 9511857703,
  9651485192, 9790393519, 9928582723, 10066052844, 10202803923, 10338835999, 10474149112, 10608743301, 10742618606, 10875775066,
  11008212719, 11139931603, 11270931755, 11401213212, 11530776008, 11659620178, 11787745755, 11915152770, 12041841253, 12167811232,
  12293062734, 12417595784, 12541410404, 12664506614, 12786884432, 12908543873, 13029484949, 13149707669, 13269212039, 13387998062,
  13506065736, 13623415057, 13740046016, 13855958600, 13971152791, 14085628566, 14199385897, 14312424751, 14424745090, 14536346868,
  14647230035, 14757394533, 14866840297, 14975567255, 15083575327, 15190864424, 15297434450, 15403285298, 15508416852, 15612828986,
  15716521563, 15819494434, 15921747438, 16023280399, 16124093130, 16224185426, 16323557067, 16422207814, 16520137448, 16617345766,
  16713832584, 16809597733, 16904641061, 16998962431, 17092561727, 17185438844, 17277593691, 17369026192, 17459736285, 17549723921,
  17638989065, 17727531695, 17815351801, 17902449385, 17988824460, 18074477052, 18159407196, 18243614940, 18327100340, 18409863462,
  18491904382, 18573223186, 18653819967, 18733694827, 18812847876, 18891279231, 18968989017, 19045977366, 19122244417, 19197790314,
  19272615207, 19346719252, 19420102611, 19492765449, 19564707936, 19635930246, 19706432557, 19776215051, 19845277917, 19913621358,
  19981245577, 20048150778, 20114337167, 20179804950, 20244554333, 20308585523, 20371898724, 20434494146, 20496371997, 20557532483,
  20617975807, 20677702170, 20736711770, 20795004802, 20852581457, 20909441922, 20965586380, 21021015009, 21075727983, 21129725470,
  21183007632, 21235574625, 21287426600, 21338563702, 21388986070, 21438693835, 21487687120, 21535966038, 21583530693, 21630381181,
  21676517587, 21721939984, 21766648436, 21810642994, 21853923699, 21896490577, 21938343644, 21979482899, 22019908331, 22059619915,
  22098617607, 22136901350, 22174471070, 22211326674, 22247468055, 22282895084, 22317607617, 22351605487, 22384888508, 22417456474,
  22449309155, 22480446299, 22510867631, 22540572851, 22569561633, 22597833625, 22625388448, 22652225693, 22678344922, 22703745668,
  22728427430, 22752389675, 22775631833, 22798153298, 22819953425, 22841031529, 22861386884, 22881018719, 22899926216, 22918108510,
  22935564684, 22952293768, 22968294732, 22983566488, 22998107882, 23011917691, 23024994619, 23037337292, 23048944251, 23059813944,
  23069944720, 23079334819, 23087982358, 23095885321, 23103041538, 23109448665, 23115104148, 23120010109, 23124168716, 23127582017,
  23130251899, 23132180294, 23133369098, 23133820890, 23133536889, 23132518920, 23130768773, 23128288201, 23125078917, 23121142600,
  23116480889, 23111095387, 23104987614, 23098159097, 23090611327, 23082345757, 23073363801, 23063666836, 23053256152, 23042133051,
  23030298795, 23017754609, 23004501678, 22990541099, 22975873980, 22960501390, 22944424359, 22927643877, 22910160895, 22891976323,
  22873091032, 22853505799, 22833221413, 22812238622, 22790558134, 22768180615, 22745106689, 22721337613, 22696875160, 22671719694,
  22645871651, 22619331308, 22592098897, 22564174723, 22535558927, 22506251604, 22476253534, 22445564713, 22414185089, 22382114562,
  22349352984, 22315900157, 22281755833, 22246919846, 22211391845, 22175171426, 22138258134, 22100651596, 22062351246, 22023356463,
  21983666711, 21943281253, 21902199735, 21860421445, 21817945460, 21774770795, 21730896400, 21686321161, 21641044057, 21595063838,
  21548379185, 21500988707, 21452890941, 21404084521, 21354567830, 21304339174, 21253396776, 21201739042, 21149364164, 21096269846,
  21042454122, 20987914837, 20932649567, 20876656105, 20819931800, 20762474292, 20704280668, 20645348199, 20585673958, 20525254878,
  20464087795, 20402169381, 20339496139, 20276064453, 20211870552, 20146910508, 20081180238, 20014675444, 19947391828, 19879324701,
  19810469165, 19740820102, 19670372157, 19599119723, 19527056931, 19454177621, 19380475331, 19305943270, 19230574380, 19154361105,
  19077295470, 18999369048, 18920572910, 18840897575, 18760332955, 18678868282, 18596492058, 18513191865, 18428954296, 18343764801,
  18257607484, 18170464858, 18082317482, 17993143511, 17902918036, 17811611359, 17719829034, 17627578983, 17534847827, 17441616582,
  17347893189, 17253674767, 17159052012, 17063850623, 16968150887, 16871949791, 16775244283, 16678031267, 16580307606, 16482070117,
  16383315575, 16284034804, 16184230392, 16083898970, 15983037122, 15881641380, 15779708225, 15677227894, 15574202960, 15470629741,
  15366504513, 15261823466, 15156576279, 15050765511, 14944387198, 14837437285, 14729911663, 14621806156, 14513116522, 14403838444,
  14293960608, 14183485488, 14072408545, 13960725160, 13848430633, 13735520183, 13622076716, 13508168610, 13393614527, 13278424079,
  13162576987, 13046067750, 12928906156, 12811071117, 12692556840, 12573452441, 12453656728, 12333163520, 12211966541, 12090059353,
  11967435401, 11844088007, 11720027470, 11595229626, 11469687354, 11343393338, 11216358133, 11088556058, 10959979324, 10830638639,
  10700507065, 10569633795, 10437971969, 10305493333, 10172188881, 10038049335, 9903065199, 9767247583, 9630565576, 9493008896,
  9354567003, 9215229016, 9075006247, 8933864682, 8791792464, 8648777405, 8504841247, 8359954840, 8214052801, 8067175678,
  7919296999, 7770379649, 7620449487, 7469446353, 7317405671, 7164253046, 7010009678, 6854646777, 6698143519, 6540483994,
  6381643929, 6221597847, 6060326850, 5897807304, 5734014710, 5568925343, 5402506892, 5234755321, 5065615299, 4895054997,
  4723040857, 4549537144, 4374505665, 4197906639, 4019696511, 3839829856, 3658257335, 3474937502, 3289798493, 3102778510,
  2913810524, 2722821013, 2529729288, 2334446923, 2136875358, 1936909032, 1734416850, 1529257847, 1321269921, 1110263486,
  896016021, 678255866, 456651243, 230781685, 0]

private def c171_out : List Nat :=
[0, 155773146, 310928291, 465465255, 619383867, 772683965, 925365397, 1077428020, 1228871698, 1379696305,
  1529901723, 1679487842, 1828454561, 1976801785, 2124529428, 2271637412, 2418125665, 2563994123, 2709242729, 2853871433,
  2997880192, 3141268971, 3284037740, 3426186477, 3567715164, 3708623791, 3848912353, 3988580850, 4127629289, 4266057681,
  4403866042, 4541054394, 4677622764, 4813571184, 4948899689, 5083608320, 5217697123, 5351166147, 5484015445, 5616245075,
  5747855098, 5878845579, 6009216589, 6138968200, 6268100486, 6396613526, 6524507400, 6651782193, 6778437992, 6904474886,
  7029892966, 7154692326, 7278873063, 7402435274, 7525379059, 7647704520, 7769411759, 7890500881, 8010971992, 8130825198,
  8250060607, 8368678328, 8486678469, 8604061141, 8720826453, 8836974515, 8952505438, 9067419333, 9181716309, 9295396477,
  9408459945, 9520906823, 9632737218, 9743951236, 9854548984, 9964530566, 10073896088, 10182645660, 10290779390, 10398297384,
  10505199745, 10611486573, 10717157966, 10822214019, 10926654823, 11030480469, 11133691045, 11236286634, 11338267316, 11439633166,
  11540384255, 11640520650, 11740042413, 11838949601, 11937242267, 12034920457, 12131984214, 12228433573, 12324268565, 12419489215,
  12514095542, 12608087559, 12701465274, 12794228687, 12886377792, 12977912575, 13068833015, 13159139082, 13248830739, 13337907940,
  13426370630, 13514218747, 13601452217, 13688070960, 13774074883, 13859463885, 13944237855, 14028396672, 14111940202, 14194868301,
  14277180813, 14358877569, 14439958389, 14520423079, 14600271434, 14679503232, 14758118240, 14836116208, 14913496873, 14990259956,
  15066405162, 15141932178, 15216840676, 15291130309, 15364800711, 15437851498, 15510282267, 15582092593, 15653282032, 15723850116,
  15793796355, 15863120234, 15931821214, 15999898729, 16067352187, 16134180966, 16200384416, 16265961854, 16330912565, 16395235801,
  16458930775, 16521996662, 16584432597, 16646237671, 16707410929, 16767951366, 16827857925, 16887129491, 16945764887, 17003762867,
  17061122112, 17117841218, 17173918688, 17229352918, 17284142173, 17338287968, 17391791798, 17444655139, 17496879808, 17548467771,
  17599420431, 17649739172, 17699425334, 17748480263, 17796905287, 17844701715, 17891870837, 17938413898, 17984332152, 18029626832,
  18074299154, 18118350314, 18161781462, 18204593705, 18246788183, 18288366071, 18329328417, 18369676222, 18409410579, 18448532534,
  18487043142, 18524943578, 18562234801, 18598917723, 18634993265, 18670462386, 18705325968, 18739584874, 18773239947, 18806292011,
  18838741870, 18870590339, 18901838212, 18932486235, 18962535132, 18991985639, 19020838472, 19049094389, 19076754066, 19103818062,
  19130286981, 19156161407, 19181442449, 19206130191, 19230225187, 19253727969, 19276639048, 19298958914, 19320688037, 19341826864,
  19362375821, 19382335278, 19401705618, 19420487202, 19438680369, 19456285436, 19473302696, 19489732385, 19505574752, 19520830023,
  19535498400, 19549580063, 19563075130, 19575983733, 19588305980, 19600041954, 19611191715, 19621755298, 19631732712, 19641123940,
  19649928901, 19658147528, 19665779728, 19672825380, 19679284338, 19685156429, 19690441964, 19695141654, 19699255144, 19702782138,
  19705722223, 19708074955, 19709839952, 19711016709, 19711604691, 19711603887, 19711013694, 19709833477, 19708062567, 19705700262,
  19702745826, 19699198487, 19695057538, 19690322136, 19684991401, 19679064413, 19672540322, 19665418132, 19657696806, 19649375376,
  19640452723, 19630928021, 19620800176, 19610067934, 19598729996, 19586785017, 19574231603, 19561068433, 19547294014, 19532906802,
  19517905198, 19502287551, 19486052284, 19469197631, 19451721767, 19433622806, 19414899000, 19395548441, 19375568849, 19354958195,
  19333714307, 19311834809, 19289317489, 19266159796, 19242359401, 19217913553, 19192819643, 19167074906, 19140676473, 19113621398,
  19085906611, 19057528908, 19028484996, 18998771462, 18968384768, 18937321260, 18905577114, 18873148505, 18840031308, 18806221233,
  18771713821, 18736504428, 18700588214, 18663960135, 18626614919, 18588547061, 18549750797, 18510220155, 18469948776, 18428929977,
  18387156720, 18344621577, 18301316691, 18257233731, 18212363837, 18166697582, 18120224824, 18072934653, 18024815269, 17975853828,
  17926036250, 17875346937, 17823768421, 17771280835, 17717860267, 17664053629, 17609859190, 17555275210, 17500361528, 17445145390,
  17389532375, 17333520680, 17277104216, 17220285408, 17163062397, 17105433303, 17047396225, 16988944856, 16930081647, 16870804637,
  16811111845, 16751001269, 16690466363, 16629500498, 16568110716, 16506304144, 16444060171, 16381371938, 16318255992, 16254705442,
  16190722827, 16126329836, 16061490694, 15996198257, 15930455017, 15864268401, 15797626204, 15730525996, 15662965309, 15594941665,
  15526452544, 15457500501, 15388082986, 15318192246, 15247825625, 15176985711, 15105669815, 15033885858, 14961620457, 14888854626,
  14815596303, 14741842605, 14667684225, 14592946859, 14517710790, 14441973003, 14365730443, 14288980011, 14211718566, 14133942923,
  14055649853, 13976830177, 13897486480, 13817615390, 13737213486, 13656277298, 13574803302, 13492781732, 13410215158, 13327099894,
  13243432211, 13159208296, 13074417824, 12989063350, 12903140905, 12816646429, 12729575810, 12641924869, 12553689357, 12464864954,
  12375440341, 12285417986, 12194793346, 12103561797, 12011718634, 11919259070, 11826266006, 11732807815, 11638703153, 11543961626,
  11448562949, 11352501616, 11255787409, 11158399232, 11060331286, 10961672681, 10862322218, 10762273709, 10661520871, 10560057259,
  10457876310, 10354971339, 10251352635, 10146996028, 10041894387, 9936040388, 9829444577, 9722081265, 9613942652, 9505039437,
  9395344672, 9284907539, 9173681169, 9061637295, 8948766900, 8835060695, 8720509172, 8605123428, 8488872539, 8371746210,
  8253733886, 8134824673, 8015029867, 7894315438, 7772669514, 7650079889, 7526568288, 7402105542, 7276626250, 7150170940,
  7022713119, 6894215650, 6764704370, 6634119095, 6502495224, 6369758335, 6235929602, 6100980204, 5964889288, 5827640911,
  5689210766, 5549573340, 5408709697, 5266596162, 5123208193, 4978522018, 4832505277, 4685153881, 4536412443, 4386249072,
  4234630144, 4081519853, 3926879927, 3770670500, 3612847925, 3453366674, 3292177296, 3129238218, 2964477436, 2797832994,
  2629237684, 2458617780, 2285892356, 2110972711, 1933759958, 1754148147, 1572005705, 1387191070, 1199541373, 1008866004,
  814941011, 617492584, 416185363, 210591720, 0]

private def c172_m0 : List Nat :=
[0, 150551558, 300509093, 449872550, 598641880, 746817041, 894397998, 1041384722, 1187777190, 1333575387,
  1478779302, 1623388930, 1767404273, 1910825338, 2053652137, 2195884687, 2337523012, 2478567139, 2619017101, 2758872937,
  2898134690, 3036802409, 3174876145, 3312355954, 3449241897, 3585534039, 3721232447, 3856337194, 3990848354, 4124766006,
  4258090233, 4390821120, 4522958755, 4654503230, 4785454638, 4915813077, 5045578648, 5174751452, 5303331593, 5431319178,
  5558714318, 5685517123, 5811727706, 5937346181, 6062372664, 6186807272, 6310650124, 6433901340, 6556561041, 6678629349,
  6800106386, 6920992276, 7041287143, 7160991111, 7280104306, 7398626852, 7516558874, 7633900497, 7750651846, 7866813046,
  7982384220, 8097365492, 8211756984, 8325558818, 8438771115, 8551393994, 8663427574, 8774871972, 8885727304, 8995993684,
  9105671223, 9214760032, 9323260218, 9431171888, 9538495148, 9645230107, 9751376872, 9856935545, 9961906227, 10066289014,
  10170083999, 10273291270, 10375910912, 10477943009, 10579387640, 10680244879, 10780514796, 10880197455, 10979292916, 11077801233,
  11175722455, 11273056626, 11369803784, 11465963961, 11561537182, 11656523468, 11750922831, 11844735278, 11937960810, 12030599421,
  12122651099, 12214115824, 12304993569, 12395284298, 12484987967, 12574104524, 12662633909, 12750576052, 12837930874, 12924698286,
  13010878191, 13096470481, 13181475038, 13265891734, 13349720430, 13432960976, 13515613211, 13597676962, 13679152043, 13760038257,
  13840335393, 13920043226, 13999161520, 14077690023, 14155628470, 14232976579, 14309734055, 14385900585, 14461475842, 14536459480,
  14610851137, 14684650432, 14757856966, 14830470320, 14902490056, 14973915715, 15044746817, 15114982859, 15184623316, 15253667638,
  15322115249, 15389965548, 15457217907, 15523871668, 15589926144, 15655380616, 15720234334, 15784486512, 15848136328, 15911182921,
  15973625389, 16035462788, 16096694126, 16157318364, 16217334408, 16276741108, 16335537252, 16393721561, 16451292681, 16508249175,
  16564589513, 16620312059, 16675415049, 16729899849, 16783767809, 16837020261, 16889658519, 16941684237, 16993099217, 17043904703,
  17094101920, 17143692052, 17192676289, 17241055804, 17288831751, 17336005268, 17382577448, 17428549393, 17473922187, 17518696897,
  17562874570, 17606456210, 17649442778, 17691835268, 17733634711, 17774842012, 17815458031, 17855483719, 17894919981, 17933767732,
  17972028008, 18009701630, 18046789374, 18083292025, 18119210407, 18154545268, 18189297338, 18223467328, 18257055931, 18290063820,
  18322491681, 18354340179, 18385609931, 18416301536, 18446415603, 18475952722, 18504913527, 18533298569, 18561108286, 18588343160,
  18615003653, 18641090751, 18666604422, 18691545100, 18715913200, 18739709116, 18762933222, 18785585871, 18807667396, 18829178110,
  18850118269, 18870488144, 18890287984, 18909518018, 18928178451, 18946269469, 18963791199, 18980743782, 18997127336, 19012941959,
  19028187724, 19042864645, 19056972749, 19070512042, 19083482505, 19095884095, 19107716746, 19118980367, 19129674843, 19139799993,
  19149355651, 19158341627, 19166757705, 19174603642, 19181879169, 19188584501, 19194720248, 19200285964, 19205281260, 19209705631,
  19213558545, 19216839528, 19219547987, 19221683298, 19223245359, 19224233481, 19224646943, 19224484990, 19223746836, 19222431660,
  19220538607, 19218066887, 19215015575, 19211383709, 19207170290, 19202374386, 19196994921, 19191030781, 19184480919, 19177344139,
  19169619538, 19161305944, 19152402028, 19142906418, 19132817694, 19122134389, 19110855111, 19098978295, 19086502324, 19073425532,
  19059746196, 19045462672, 19030573125, 19015075663, 18998968334, 18982249323, 18964916656, 18946967992, 18928401237, 18909214156,
  18889404311, 18868969428, 18847906898, 18826214331, 18803888919, 18780927993, 18757328733, 18733088213, 18708203433, 18682671267,
  18656488460, 18629651665, 18602157418, 18574002132, 18545182103, 18515693459, 18485532328, 18454694538, 18423175757, 18390971481,
  18358077024, 18324487506, 18290197843, 18255202727, 18219496616, 18183073713, 18145928013, 18108053126, 18069442341, 18030088593,
  17989984431, 17949121977, 17907492883, 17865088273, 17821898708, 17777914039, 17733123353, 17687514853, 17641075703, 17593791839,
  17545647686, 17496625812, 17446706399, 17395865606, 17344640448, 17293029221, 17241030193, 17188641624, 17135923353, 17082902626,
  17029485021, 16975668736, 16921447683, 16866824286, 16811796686, 16756363002, 16700521335, 16644265376, 16587597577, 16530515978,
  16473018596, 16415103430, 16356763935, 16297993480, 16238799109, 16179187948, 16119139385, 16058646563, 15997726028, 15936370889,
  15874583684, 15812386104, 15749742373, 15686645347, 15623097518, 15559106313, 15494659527, 15429754730, 15364389454, 15298561221,
  15232267511, 15165510878, 15098288774, 15030593445, 14962422235, 14893777732, 14824657247, 14755068701, 14684998711, 14614428291,
  14543365379, 14471807092, 14399844122, 14327302166, 14254261508, 14180719132, 14106671983, 14032116962, 13957050928, 13881470696,
  13805373037, 13728748772, 13651600486, 13573924806, 13495718313, 13416977535, 13337698949, 13257872790, 13177501626, 13096581772,
  13015109499, 12933080995, 12850485933, 12767326869, 12683599835, 12599300770, 12514425562, 12428970031, 12342929930, 12256300938,
  12169071735, 12081244791, 11992815562, 11903779424, 11814131672, 11723867519, 11633069866, 11541807086, 11449897834, 11357351718,
  11264148452, 11170282530, 11075763733, 10980570967, 10884698432, 10788235238, 10691080186, 10593227088, 10494669661, 10395401460,
  10295415922, 10194706361, 10093283068, 9991121871, 9888215641, 9784557053, 9680156653, 9574988752, 9469045550, 9362337745,
  9254838390, 9146596668, 9037565708, 8927717245, 8817042261, 8705531467, 8593175355, 8479985022, 8365929543, 8250998625,
  8135181712, 8018467909, 7900868513, 7782349494, 7662898980, 7542504766, 7421188576, 7298921241, 7175637360, 7051377461,
  6926115051, 6799812993, 6672497124, 6544107259, 6414678798, 6284137320, 6152503997, 6019750010, 5885854504, 5750801538,
  5614566804, 5477124789, 5338456557, 5198538433, 5057345874, 4914855110, 4771033780, 4625877795, 4479331767, 4331363806,
  4181940288, 4031025407, 3878580891, 3724566875, 3568939711, 3411653871, 3252659903, 3091916236, 2929350865, 2764901833,
  2598501934, 2430077440, 2259547427, 2086823193, 1911805851, 1734389450, 1554442419, 1371823195, 1186368908, 997888950,
  806159367, 610906351, 411794541, 208396309, 0]

private def c172_out : List Nat :=
[0, 150550244, 300506471, 449868626, 598636660, 746810532, 894390206, 1041375653, 1187766851, 1333563784,
  1478766442, 1623374820, 1767388919, 1910808746, 2053634314, 2195865640, 2337502747, 2478545663, 2618994421, 2758849059,
  2898109621, 3036776155, 3174848713, 3312327352, 3449212131, 3585503116, 3721200374, 3856303977, 3990814000, 4124730522,
  4258053626, 4390783397, 4522919923, 4654463295, 4785413608, 4915770959, 5045535448, 5174707177, 5303286250, 5431272774,
  5558666860, 5685468618, 5811678161, 5937295603, 6062321060, 6186754649, 6310596489, 6433846700, 6556505403, 6678572720,
  6800048774, 6920933688, 7041227586, 7160930592, 7280042832, 7398564430, 7516495511, 7633836201, 7750586624, 7866746904,
  7982317166, 8097297533, 8211688127, 8325489070, 8438700483, 8551322486, 8663355197, 8774798733, 8885653210, 8995918742,
  9105595440, 9214683415, 9323182775, 9431093626, 9538416074, 9645150228, 9751296195, 9856854078, 9961823977, 10066205988,
  10170000204, 10273206714, 10375825602, 10477856952, 10579300843, 10680157349, 10780426540, 10880108481, 10979203231, 11077710844,
  11175631369, 11272964851, 11369711326, 11465870827, 11561443380, 11656429004, 11750827713, 11844639513, 11937864405, 12030502383,
  12122553435, 12214017542, 12304894676, 12395184801, 12484887873, 12574003840, 12662532642, 12750474209, 12837828462, 12924595312,
  13010774662, 13096366404, 13181370421, 13265786583, 13349614752, 13432854779, 13515506502, 13597569747, 13679044330, 13759930052,
  13840226703, 13919934059, 13999051883, 14077579923, 14155517913, 14232865573, 14309622606, 14385788701, 14461363529, 14536346745,
  14610737987, 14684536874, 14757743007, 14830355967, 14902375315, 14973800593, 15044631321, 15114866996, 15184507093, 15253551061,
  15321998326, 15389848286, 15457100312, 15523753747, 15589807903, 15655262063, 15720115475, 15784367354, 15848016877, 15911063184,
  15973505373, 16035342499, 16096573571, 16157197549, 16217213340, 16276619794, 16335415699, 16393599775, 16451170668, 16508126942,
  16564467067, 16620189407, 16675292197, 16729776804, 16783644577, 16836896849, 16889534933, 16941560483, 16992975302, 17043780633,
  17093977701, 17143567690, 17192551790, 17240931174, 17288706997, 17335880395, 17382452463, 17428424302, 17473796996, 17518571611,
  17562749195, 17606330753, 17649317244, 17691709663, 17733509041, 17774716283, 17815332248, 17855357888, 17894794107, 17933641821,
  17971902065, 18009575661, 18046663385, 18083166021, 18119084393, 18154419250, 18189171321, 18223341318, 18256929933, 18289937839,
  18322365722, 18354214247, 18385484032, 18416175675, 18446289785, 18475826952, 18504787810, 18533172910, 18560982690, 18588217632,
  18614878198, 18640965374, 18666479128, 18691419894, 18715788087, 18739584100, 18762808308, 18785461064, 18807542701, 18829053531,
  18849993811, 18870363812, 18890163782, 18909393950, 18928054523, 18946145685, 18963667563, 18980620299, 18997004011, 19012818796,
  19028064727, 19042741818, 19056850097, 19070389569, 19083360215, 19095761993, 19107594836, 19118858653, 19129553329, 19139678683,
  19149234550, 19158220739, 19166637034, 19174483192, 19181758944, 19188464505, 19194600485, 19200166438, 19205161975, 19209586591,
  19213439754, 19216720990, 19219429705, 19221565277, 19223127603, 19224115994, 19224529728, 19224368051, 19223630176, 19222315283,
  19220422517, 19217951088, 19214900070, 19211268501, 19207055383, 19202259784, 19196880628, 19190916800, 19184367254, 19177230794,
  19169506515, 19161193247, 19152289661, 19142794384, 19132705996, 19122023031, 19110744096, 19098867626, 19086392005, 19073315566,
  19059636587, 19045353422, 19030464238, 19014967142, 18998860182, 18982141543, 18964809252, 18946860966, 18928294593, 18909107897,
  18889298440, 18868863949, 18847801813, 18826109643, 18803784631, 18780824109, 18757225256, 18732985146, 18708100778, 18682569027,
  18656386638, 18629550264, 18602056441, 18573901582, 18545081982, 18515593771, 18485433076, 18454595725, 18423077385, 18390873552,
  18357979542, 18324390474, 18290101263, 18255106602, 18219400949, 18182978506, 18145833268, 18107958847, 18069348530, 18029995253,
  17989891565, 17949029587, 17907400971, 17864996842, 17821807761, 17777823579, 17733033382, 17687425373, 17640986716, 17593703348,
  17545559694, 17496538321, 17446619411, 17395779124, 17344554472, 17292943750, 17240945228, 17188557165, 17135839399, 17082819177,
  17029402078, 16975586299, 16921365751, 16866742859, 16811715764, 16756282586, 16700441424, 16644185971, 16587518678, 16530437585,
  16472940709, 16415026049, 16356687060, 16297917111, 16238723246, 16179112591, 16119064534, 16058572217, 15997652188, 15936297554,
  15874510855, 15812313781, 15749670556, 15686574036, 15623026712, 15559036013, 15494589733, 15429685442, 15364320671, 15298492943,
  15232199739, 15165443612, 15098222014, 15030527191, 14962356487, 14893712490, 14824592511, 14755004471, 14684934987, 14614365072,
  14543302666, 14471744885, 14399782421, 14327240971, 14254200818, 14180658948, 14106612304, 14032057789, 13956992261, 13881412535,
  13805315381, 13728691622, 13651543841, 13573868667, 13495662679, 13416922407, 13337644327, 13257818674, 13177448016, 13096528668,
  13015056901, 12933028903, 12850434347, 12767275789, 12683549260, 12599250701, 12514375999, 12428920974, 12342881379, 12256252892,
  12169024195, 12081197756, 11992769032, 11903733399, 11814086152, 11723822505, 11633025358, 11541763084, 11449854338, 11357308727,
  11264105967, 11170240551, 11075722260, 10980530000, 10884657971, 10788195283, 10691040737, 10593188145, 10494631223, 10395363528,
  10295378495, 10194669440, 10093246652, 9991085961, 9888180237, 9784522155, 9680122261, 9574954865, 9469012168, 9362304869,
  9254806020, 9146564803, 9037534349, 8927686391, 8817011913, 8705501625, 8593146018, 8479956191, 8365901218, 8250970805,
  8135154397, 8018441100, 7900842210, 7782323697, 7662873689, 7542479981, 7421164297, 7298897468, 7175614093, 7051354700,
  6926092795, 6799791243, 6672475879, 6544086520, 6414658565, 6284117592, 6152484775, 6019731293, 5885836293, 5750783833,
  5614549605, 5477108096, 5338440370, 5198522752, 5057330699, 4914840441, 4771019617, 4625864138, 4479318616, 4331351161,
  4181928149, 4031013774, 3878569764, 3724556254, 3568929596, 3411644262, 3252650800, 3091907638, 2929342773, 2764894247,
  2598494853, 2430070865, 2259541357, 2086817628, 1911800792, 1734384897, 1554438371, 1371819653, 1186365872, 997886420,
  806157343, 610904833, 411793529, 208395803, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 504 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 374 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 92301951 93017470 1000000 tailC_130_1024 374 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 236817034501 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    236817034501 * 715519 ^ 80 ≤ 1 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 504, (runPrimalTours 504 130 1024 80 (gsInitList180 504)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 504) (b := 130) (epsP := 1024) (s_sub_b := 374) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 92301951) (bp := 93017470) (p := 715519) (q := 1000000)
    (D := 1000000000) (A := 236817034501) (B := 1) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c171_all : runPrimalTours 504 171 44000 4 u130 = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 333) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 504 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 332) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 504 172 44000 11 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 332) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 504 172 44000 25 c171_out = c172_out := by
  have ha0 : runPrimalTours 504 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 504 172 44000 25 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 504 172 44000 t c171_out) (show (25 : Nat) = 14 + 11 from rfl)).trans
      ((runPrimalTours_add 504 172 44000 14 11 c171_out).trans
        ((congrArg (runPrimalTours 504 172 44000 11) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 504 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 504 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 150550242 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 504 W14_D_FIN W14_EPS_172 (runCone 504 w14OuterCone c172_out) = 150550242 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 150550242 D24 (888344 * 888344) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 504 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 504 504 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 504 504 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 504, (gsSchedUQ24_180 504 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 504 w14OuterStages = (runPrimalTours 504 172 W14_EPS_172 25 (runPrimalTours 504 171 W14_EPS_172 4 (runPrimalTours 504 130 W14_EPS_PRE 80 (gsInitList180 504)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 504 w14OuterStages = (runPrimalTours 504 172 44000 25 (runPrimalTours 504 171 44000 4 (runPrimalTours 504 130 1024 80 (gsInitList180 504)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 504, (runPrimalTours 504 171 44000 4 (runPrimalTours 504 130 1024 80 (gsInitList180 504))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 25 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 504 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 504) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 504) (le_refl 504)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 504) (le_refl 504)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 150550242 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 504 W14_D_FIN W14_EPS_172
            (runCone 504 w14OuterCone (gsSchedUQ24_180 504 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 504 W14_D_FIN W14_EPS_172 (runCone 504 w14OuterCone c172_out) := hmono_n
      _ = 150550242 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((150550242 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((888344 * 888344 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
