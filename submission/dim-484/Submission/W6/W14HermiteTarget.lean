import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 484` Hermite Multiplier (`gamma = 745178 / 10000 = 74.517800`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 171x5 -> 172x25` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `144654362` (`gamma_exact = 74.517644 <= 74.517800`).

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
def W14_GAMMA_NUM : Nat := 745178
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 171 5 W14_EPS_172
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
[0, 1220003904, 2434956032, 3644856384, 4849704960, 6049501760, 7244246784, 8433940032, 9618581504, 10798171200,
  11972709120, 13142195264, 14306629632, 15466012224, 16620343040, 17769622080, 18913849344, 20053024832, 21187148544, 22316220480,
  23440240640, 24559209024, 25673125632, 26781990464, 27885803520, 28984564800, 30078274304, 31166932032, 32250537984, 33329092160,
  34402594560, 35471045184, 36534444032, 37592791104, 38646086400, 39694329920, 40737521664, 41775661632, 42808749824, 43836786240,
  44859770880, 45877703744, 46890584832, 47898414144, 48901191680, 49898917440, 50891591424, 51879213632, 52861784064, 53839302720,
  54811769600, 55779184704, 56741548032, 57698859584, 58651119360, 59598327360, 60540483584, 61477588032, 62409640704, 63336641600,
  64258590720, 65175488064, 66087333632, 66994127424, 67895869440, 68792559680, 69684198144, 70570784832, 71452319744, 72328802880,
  73200234240, 74066613824, 74927941632, 75784217664, 76635441920, 77481614400, 78322735104, 79158804032, 79989821184, 80815786560,
  81636700160, 82452561984, 83263372032, 84069130304, 84869836800, 85665491520, 86456094464, 87241645632, 88022145024, 88797592640,
  89567988480, 90333332544, 91093624832, 91848865344, 92599054080, 93344191040, 94084276224, 94819309632, 95549291264, 96274221120,
  96994099200, 97708925504, 98418700032, 99123422784, 99823093760, 100517712960, 101207280384, 101891796032, 102571259904, 103245672000,
  103915032320, 104579340864, 105238597632, 105892802624, 106541955840, 107186057280, 107825106944, 108459104832, 109088050944, 109711945280,
  110330787840, 110944578624, 111553317632, 112157004864, 112755640320, 113349224000, 113937755904, 114521236032, 115099664384, 115673040960,
  116241365760, 116804638784, 117362860032, 117916029504, 118464147200, 119007213120, 119545227264, 120078189632, 120606100224, 121128959040,
  121646766080, 122159521344, 122667224832, 123169876544, 123667476480, 124160024640, 124647521024, 125129965632, 125607358464, 126079699520,
  126546988800, 127009226304, 127466412032, 127918545984, 128365628160, 128807658560, 129244637184, 129676564032, 130103439104, 130525262400,
  130942033920, 131353753664, 131760421632, 132162037824, 132558602240, 132950114880, 133336575744, 133717984832, 134094342144, 134465647680,
  134831901440, 135193103424, 135549253632, 135900352064, 136246398720, 136587393600, 136923336704, 137254228032, 137580067584, 137900855360,
  138216591360, 138527275584, 138832908032, 139133488704, 139429017600, 139719494720, 140004920064, 140285293632, 140560615424, 140830885440,
  141096103680, 141356270144, 141611384832, 141861447744, 142106458880, 142346418240, 142581325824, 142811181632, 143035985664, 143255737920,
  143470438400, 143680087104, 143884684032, 144084229184, 144278722560, 144468164160, 144652553984, 144831892032, 145006178304, 145175412800,
  145339595520, 145498726464, 145652805632, 145801833024, 145945808640, 146084732480, 146218604544, 146347424832, 146471193344, 146589910080,
  146703575040, 146812188224, 146915749632, 147014259264, 147107717120, 147196123200, 147279477504, 147357780032, 147431030784, 147499229760,
  147562376960, 147620472384, 147673516032, 147721507904, 147764448000, 147802336320, 147835172864, 147862957632, 147885690624, 147903371840,
  147916001280, 147923578944, 147926104832, 147923578944, 147916001280, 147903371840, 147885690624, 147862957632, 147835172864, 147802336320,
  147764448000, 147721507904, 147673516032, 147620472384, 147562376960, 147499229760, 147431030784, 147357780032, 147279477504, 147196123200,
  147107717120, 147014259264, 146915749632, 146812188224, 146703575040, 146589910080, 146471193344, 146347424832, 146218604544, 146084732480,
  145945808640, 145801833024, 145652805632, 145498726464, 145339595520, 145175412800, 145006178304, 144831892032, 144652553984, 144468164160,
  144278722560, 144084229184, 143884684032, 143680087104, 143470438400, 143255737920, 143035985664, 142811181632, 142581325824, 142346418240,
  142106458880, 141861447744, 141611384832, 141356270144, 141096103680, 140830885440, 140560615424, 140285293632, 140004920064, 139719494720,
  139429017600, 139133488704, 138832908032, 138527275584, 138216591360, 137900855360, 137580067584, 137254228032, 136923336704, 136587393600,
  136246398720, 135900352064, 135549253632, 135193103424, 134831901440, 134465647680, 134094342144, 133717984832, 133336575744, 132950114880,
  132558602240, 132162037824, 131760421632, 131353753664, 130942033920, 130525262400, 130103439104, 129676564032, 129244637184, 128807658560,
  128365628160, 127918545984, 127466412032, 127009226304, 126546988800, 126079699520, 125607358464, 125129965632, 124647521024, 124160024640,
  123667476480, 123169876544, 122667224832, 122159521344, 121646766080, 121128959040, 120606100224, 120078189632, 119545227264, 119007213120,
  118464147200, 117916029504, 117362860032, 116804638784, 116241365760, 115673040960, 115099664384, 114521236032, 113937755904, 113349224000,
  112755640320, 112157004864, 111553317632, 110944578624, 110330787840, 109711945280, 109088050944, 108459104832, 107825106944, 107186057280,
  106541955840, 105892802624, 105238597632, 104579340864, 103915032320, 103245672000, 102571259904, 101891796032, 101207280384, 100517712960,
  99823093760, 99123422784, 98418700032, 97708925504, 96994099200, 96274221120, 95549291264, 94819309632, 94084276224, 93344191040,
  92599054080, 91848865344, 91093624832, 90333332544, 89567988480, 88797592640, 88022145024, 87241645632, 86456094464, 85665491520,
  84869836800, 84069130304, 83263372032, 82452561984, 81636700160, 80815786560, 79989821184, 79158804032, 78322735104, 77481614400,
  76635441920, 75784217664, 74927941632, 74066613824, 73200234240, 72328802880, 71452319744, 70570784832, 69684198144, 68792559680,
  67895869440, 66994127424, 66087333632, 65175488064, 64258590720, 63336641600, 62409640704, 61477588032, 60540483584, 59598327360,
  58651119360, 57698859584, 56741548032, 55779184704, 54811769600, 53839302720, 52861784064, 51879213632, 50891591424, 49898917440,
  48901191680, 47898414144, 46890584832, 45877703744, 44859770880, 43836786240, 42808749824, 41775661632, 40737521664, 39694329920,
  38646086400, 37592791104, 36534444032, 35471045184, 34402594560, 33329092160, 32250537984, 31166932032, 30078274304, 28984564800,
  27885803520, 26781990464, 25673125632, 24559209024, 23440240640, 22316220480, 21187148544, 20053024832, 18913849344, 17769622080,
  16620343040, 15466012224, 14306629632, 13142195264, 11972709120, 10798171200, 9618581504, 8433940032, 7244246784, 6049501760,
  4849704960, 3644856384, 2434956032, 1220003904, 0]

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
[0, 174938587, 349157231, 522655927, 695434669, 867493455, 1038832283, 1209451153, 1379350066, 1548529024,
  1716988032, 1884727095, 2051746220, 2218045416, 2383624693, 2548484063, 2712623538, 2876043134, 3038742867, 3200722754,
  3361982814, 3522523068, 3682343538, 3841444247, 3999825220, 4157486482, 4314428061, 4470649985, 4626152283, 4780934986,
  4934998125, 5088341733, 5240965844, 5392870492, 5544055712, 5694521540, 5844268014, 5993295170, 6141603047, 6289191684,
  6436061119, 6582211392, 6727642542, 6872354610, 7016347635, 7159621657, 7302176716, 7444012851, 7585130102, 7725528508,
  7865208107, 8004168937, 8142411036, 8279934439, 8416739182, 8552825298, 8688192821, 8822841782, 8956772211, 9089984137,
  9222477586, 9354252582, 9485309148, 9615647304, 9745267068, 9874168455, 10002351477, 10129816143, 10256562459, 10382590428,
  10507900049, 10632491316, 10756364221, 10879518751, 11001954888, 11123672609, 11244671886, 11364952686, 11484514971, 11603358696,
  11721483809, 11838890253, 11955577963, 12071546867, 12186796885, 12301327928, 12415139900, 12528232694, 12640606195, 12752260276,
  12863194799, 12973409616, 13082904566, 13191679474, 13299734151, 13407068393, 13513681980, 13619574673, 13724746253, 13829196517,
  13932925281, 14035932376, 14138217650, 14239780966, 14340622209, 14440741272, 14540138065, 14638812512, 14736764551, 14833994133,
  14930501223, 15026285799, 15121347851, 15215687381, 15309304402, 15402198940, 15494371031, 15585820721, 15676548067, 15766553135,
  15855836002, 15944396752, 16032235479, 16119352285, 16205747280, 16291420581, 16376372314, 16460602609, 16544111606, 16626899449,
  16708966288, 16790312279, 16870937584, 16950842368, 17030026801, 17108491057, 17186235314, 17263259754, 17339564567, 17415149954,
  17490016119, 17564163266, 17637591601, 17710301330, 17782292660, 17853565796, 17924120943, 17993958311, 18063078108, 18131480540,
  18199165810, 18266134120, 18332385667, 18397920645, 18462739246, 18526841657, 18590228061, 18652898637, 18714853557, 18776092990,
  18836617098, 18896426038, 18955519959, 19013899007, 19071563321, 19128513032, 19184748263, 19240269127, 19295075728, 19349168162,
  19402546514, 19455210858, 19507161256, 19558397760, 19608920411, 19658729236, 19707824249, 19756205451, 19803872830, 19850826360,
  19897065998, 19942591687, 19987403353, 20031500903, 20074884230, 20117553205, 20159507684, 20200747500, 20241272467, 20281082379,
  20320177006, 20358556096, 20396219374, 20433166540, 20469397268, 20504911206, 20539707975, 20573787166, 20607148341, 20639791033,
  20671714741, 20702918932, 20733403036, 20763166447, 20792208520, 20820528571, 20848125872, 20874999653, 20901149096, 20926573336,
  20951271456, 20975242486, 20998485396, 21020999098, 21042782438, 21063834193, 21084153067, 21103737686, 21122586591, 21140698230,
  21158070952, 21174702997, 21190592482, 21205737391, 21220135554, 21233784628, 21246682057, 21258829964, 21270230517, 21280885764,
  21290797592, 21299967933, 21308398683, 21316092421, 21323050366, 21329274343, 21334766142, 21339527516, 21343560179, 21346865808,
  21349446043, 21351302487, 21352436660, 21352850090, 21352544266, 21351520642, 21349780632, 21347325613, 21344156875, 21340275720,
  21335683410, 21330381170, 21324370185, 21317651552, 21310226379, 21302095735, 21293260650, 21283722114, 21273481078, 21262538453,
  21250895108, 21238551821, 21225509381, 21211768536, 21197329994, 21182194421, 21166362441, 21149835311, 21132614804, 21114701284,
  21096095187, 21076796790, 21056806325, 21036124097, 21014750247, 20992684870, 20969928746, 20946481871, 20922344193, 20897515612,
  20871995980, 20845785099, 20818882721, 20791288680, 20763002625, 20734024153, 20704352807, 20673988215, 20642929811, 20611176974,
  20578729168, 20545585656, 20511746084, 20477209740, 20441975701, 20406042982, 20369410533, 20332077240, 20294042082, 20255303810,
  20215861103, 20175712571, 20134856751, 20093292277, 20051017533, 20008030823, 19964330371, 19919914583, 19874781651, 19828929279,
  19782355501, 19735058162, 19687034838, 19638283322, 19588800963, 19538585401, 19487633723, 19435943201, 19383510906, 19330333772,
  19276408635, 19221732167, 19166300871, 19110111131, 19053159177, 18995441079, 18936952755, 18877689907, 18817648237, 18756823057,
  18695209467, 18632802350, 18569596351, 18505585863, 18440765017, 18375127653, 18308667309, 18241377194, 18173250250, 18104278921,
  18034455232, 17963770756, 17892216564, 17819783175, 17746460501, 17672237774, 17597103496, 17521045249, 17444049626, 17366102077,
  17287186706, 17207286026, 17126380596, 17044448572, 16961465043, 16877400312, 16792859933, 16707851828, 16622362618, 16536373319,
  16449891872, 16362915396, 16275534587, 16187575144, 16099117354, 16010158204, 15920694642, 15830723572, 15740241857, 15649246314,
  15557733718, 15465694893, 15373132427, 15280042952, 15186423050, 15092269254, 14997578045, 14902339660, 14806556672, 14710225400,
  14613342118, 14515903018, 14417897777, 14319328955, 14220192588, 14120484621, 14020200945, 13919337385, 13817889697, 13715853565,
  13613217676, 13509984502, 13406149505, 13301708066, 13196655485, 13090986981, 12984785460, 12878119300, 12770807163, 12662858661,
  12554253515, 12444986224, 12335066576, 12224473483, 12113201152, 12001338699, 11888784932, 11775533670, 11661578637, 11546913395,
  11431531389, 11315425942, 11198607351, 11081051453, 10962751127, 10843699057, 10723905798, 10603345669, 10482010881, 10359912142,
  10237022514, 10113391190, 9988971311, 9863734621, 9737672115, 9610774515, 9483032325, 9354456655, 9225016594, 9094701860,
  8963501913, 8831405872, 8698425049, 8564525430, 8429695158, 8293922045, 8157227833, 8019583372, 7880923279, 7741288102,
  7600651369, 7458975965, 7316287749, 7172526561, 7027727825, 6881817146, 6734815725, 6586694770, 6437433458, 6287015879,
  6135417760, 5982613624, 5828584574, 5673306975, 5516756327, 5358908906, 5199732401, 5039222776, 4877324700, 4714006344,
  4549234150, 4382972384, 4215182851, 4045825771, 3874857589, 3702232880, 3527902305, 3351824418, 3173927355, 2994149318,
  2812423278, 2628675713, 2442825934, 2254785516, 2064455897, 1871731517, 1676481281, 1478564224, 1277818244, 1074053755,
  867048236, 656530027, 442167350, 223539738, 0]

private def eVec130 : List Nat :=
[0, 9775935, 19514552, 29215553, 38878642, 48503526, 58089916, 67637524, 77146067, 86615263,
  96044834, 105434506, 114784006, 124093064, 133361415, 142588796, 151774945, 160919606, 170022523, 179083446,
  188102126, 197078317, 206011776, 214902263, 223749542, 232553378, 241313540, 250029800, 258701933, 267329715,
  275912929, 284451356, 292944783, 301392999, 309795796, 318152968, 326464313, 334729631, 342948726, 351121404,
  359247472, 367326743, 375359032, 383344154, 391281931, 399172184, 407014740, 414809425, 422556072, 430254513,
  437904584, 445506126, 453058978, 460562986, 468017996, 475423859, 482780425, 490087550, 497345092, 504552909,
  511710866, 518818827, 525876660, 532884235, 539841424, 546748104, 553604152, 560409449, 567163877, 573867321,
  580519669, 587120812, 593670642, 600169054, 606615946, 613011217, 619354770, 625646509, 631886341, 638074175,
  644209924, 650293500, 656324821, 662303803, 668230370, 674104442, 679925946, 685694809, 691410960, 697074332,
  702684858, 708242475, 713747121, 719198737, 724597265, 729942649, 735234838, 740473779, 745659425, 750791734,
  755870665, 760896184, 765868257, 770786857, 775651959, 780463542, 785221588, 789926083, 794577016, 799174379,
  803718168, 808208383, 812645024, 817028099, 821357614, 825633581, 829856016, 834024934, 838140358, 842202308,
  846210813, 850165899, 854067599, 857915947, 861710979, 865452736, 869141258, 872776590, 876358779, 879887874,
  883363927, 886786992, 890157125, 893474385, 896738832, 899950530, 903109544, 906215941, 909269790, 912271163,
  915220134, 918116777, 920961170, 923753393, 926493526, 929181652, 931817856, 934402225, 936934847, 939415811,
  941845211, 944223138, 946549688, 948824957, 951049044, 953222048, 955344070, 957415212, 959435579, 961405276,
  963324410, 965193089, 967011422, 968779521, 970497496, 972165463, 973783534, 975351827, 976870457, 978339542,
  979759203, 981129558, 982450731, 983722842, 984946015, 986120375, 987246047, 988323158, 989351834, 990332204,
  991264398, 992148544, 992984774, 993773220, 994514014, 995207288, 995853178, 996451819, 997003344, 997507892,
  997965598, 998376600, 998741037, 999059047, 999330770, 999556345, 999735915, 999869619, 999957600, 1000000000,
  999996962, 999948629, 999855144, 999716653, 999533300, 999305231, 999032590, 998715523, 998354178, 997948701,
  997499239, 997005940, 996468951, 995888421, 995264497, 994597329, 993887066, 993133857, 992337852, 991499200,
  990618051, 989694556, 988728864, 987721127, 986671496, 985580121, 984447154, 983272913, 982057718, 980801883,
  979505720, 978169540, 976793650, 975378357, 973923962, 972430768, 970899072, 969329170, 967721357, 966075924,
  964393161, 962673354, 960916788, 959123747, 957294511, 955429358, 953528564, 951592405, 949621151, 947615073,
  945574439, 943499514, 941390562, 939247845, 937071623, 934862153, 932619692, 930344493, 928036807, 925696885,
  923324975, 920921322, 918486171, 916019765, 913522343, 910994144, 908435405, 905846362, 903227246, 900578289,
  897899721, 895191770, 892454662, 889688620, 886893868, 884070627, 881219115, 878339549, 875432147, 872497122,
  869534686, 866545050, 863528423, 860485014, 857415028, 854318669, 851196141, 848047644, 844873379, 841673544,
  838448335, 835197947, 831922575, 828622410, 825297644, 821948464, 818575060, 815177618, 811756322, 808311356,
  804842901, 801351140, 797836250, 794298411, 790737797, 787154586, 783548950, 779921061, 776271092, 772599212,
  768905589, 765190391, 761453784, 757695932, 753916999, 750117147, 746296537, 742455328, 738593680, 734711748,
  730809690, 726887660, 722945812, 718984298, 715003269, 711002876, 706983268, 702944591, 698886994, 694810622,
  690715618, 686602126, 682470290, 678320248, 674152143, 669966112, 665762293, 661540824, 657301840, 653045476,
  648771865, 644481141, 640173434, 635848876, 631507596, 627149722, 622775383, 618384705, 613977814, 609554834,
  605115890, 600661103, 596190596, 591704490, 587202905, 582685960, 578169015, 573652070, 569135125, 564618180,
  560101235, 555584290, 551067345, 546550400, 542033455, 537516510, 532999565, 528482620, 523965675, 519448730,
  514931785, 510414840, 505897895, 501380950, 496864005, 492347060, 487830115, 483313170, 478796225, 474279280,
  469762335, 465245390, 460728445, 456211500, 451694555, 447177610, 442660665, 438143720, 433626775, 429109830,
  424592885, 420075940, 415558995, 411042050, 406525105, 402008160, 397491215, 392974270, 388457325, 383940380,
  379423435, 374906490, 370389545, 365872600, 361355655, 356838710, 352321765, 347804820, 343287875, 338770930,
  334253985, 329737040, 325220095, 320703150, 316186205, 311669260, 307152315, 302635370, 298118425, 293601480,
  289084535, 284567590, 280050645, 275533700, 271016755, 266499810, 261982865, 257465920, 252948975, 248432030,
  243915084, 239398138, 234881192, 230364246, 225847300, 221330354, 216813408, 212296462, 207779516, 203262570,
  198745624, 194228678, 189711732, 185194786, 180677840, 176160894, 171643948, 167127002, 162610056, 158093110,
  153576164, 149059218, 144542272, 140025326, 135508380, 130991434, 126474488, 121957542, 117440596, 112923650,
  108406704, 103889758, 99372812, 94855866, 90338920, 85821974, 81305028, 76788082, 72271136, 67754190,
  63237244, 58720298, 54203352, 49686406, 45169460, 40652514, 36135568, 31618622, 27101676, 22584730,
  18067784, 13550838, 9033892, 4516946, 0]

private def u130 : List Nat :=
[0, 174938588, 349157232, 522655928, 695434670, 867493456, 1038832284, 1209451154, 1379350067, 1548529025,
  1716988033, 1884727096, 2051746221, 2218045417, 2383624694, 2548484064, 2712623539, 2876043135, 3038742868, 3200722755,
  3361982815, 3522523069, 3682343539, 3841444248, 3999825221, 4157486483, 4314428062, 4470649986, 4626152284, 4780934987,
  4934998126, 5088341734, 5240965845, 5392870493, 5544055713, 5694521541, 5844268015, 5993295171, 6141603048, 6289191685,
  6436061120, 6582211393, 6727642543, 6872354611, 7016347636, 7159621658, 7302176717, 7444012852, 7585130103, 7725528509,
  7865208108, 8004168938, 8142411037, 8279934440, 8416739183, 8552825299, 8688192822, 8822841783, 8956772212, 9089984138,
  9222477587, 9354252583, 9485309149, 9615647305, 9745267069, 9874168456, 10002351478, 10129816144, 10256562460, 10382590429,
  10507900050, 10632491317, 10756364222, 10879518752, 11001954889, 11123672610, 11244671887, 11364952687, 11484514972, 11603358697,
  11721483810, 11838890254, 11955577964, 12071546868, 12186796886, 12301327929, 12415139901, 12528232695, 12640606196, 12752260277,
  12863194800, 12973409617, 13082904567, 13191679475, 13299734152, 13407068394, 13513681981, 13619574674, 13724746254, 13829196518,
  13932925282, 14035932377, 14138217651, 14239780967, 14340622210, 14440741273, 14540138066, 14638812513, 14736764552, 14833994134,
  14930501224, 15026285800, 15121347852, 15215687382, 15309304403, 15402198941, 15494371032, 15585820722, 15676548068, 15766553136,
  15855836003, 15944396753, 16032235480, 16119352286, 16205747281, 16291420582, 16376372315, 16460602610, 16544111607, 16626899450,
  16708966289, 16790312280, 16870937585, 16950842369, 17030026802, 17108491058, 17186235315, 17263259755, 17339564568, 17415149955,
  17490016120, 17564163267, 17637591602, 17710301331, 17782292661, 17853565797, 17924120944, 17993958312, 18063078109, 18131480541,
  18199165811, 18266134121, 18332385668, 18397920646, 18462739247, 18526841658, 18590228062, 18652898638, 18714853558, 18776092991,
  18836617099, 18896426039, 18955519960, 19013899008, 19071563322, 19128513033, 19184748264, 19240269128, 19295075729, 19349168163,
  19402546515, 19455210859, 19507161257, 19558397761, 19608920412, 19658729237, 19707824250, 19756205452, 19803872831, 19850826361,
  19897065999, 19942591688, 19987403354, 20031500904, 20074884231, 20117553206, 20159507685, 20200747501, 20241272468, 20281082380,
  20320177007, 20358556097, 20396219375, 20433166541, 20469397269, 20504911207, 20539707976, 20573787167, 20607148342, 20639791034,
  20671714742, 20702918933, 20733403037, 20763166448, 20792208521, 20820528572, 20848125873, 20874999654, 20901149097, 20926573337,
  20951271457, 20975242487, 20998485397, 21020999099, 21042782439, 21063834194, 21084153068, 21103737687, 21122586592, 21140698231,
  21158070953, 21174702998, 21190592483, 21205737392, 21220135555, 21233784629, 21246682058, 21258829965, 21270230518, 21280885765,
  21290797593, 21299967934, 21308398684, 21316092422, 21323050367, 21329274344, 21334766143, 21339527517, 21343560180, 21346865809,
  21349446044, 21351302488, 21352436661, 21352850091, 21352544267, 21351520643, 21349780633, 21347325614, 21344156876, 21340275721,
  21335683411, 21330381171, 21324370186, 21317651553, 21310226380, 21302095736, 21293260651, 21283722115, 21273481079, 21262538454,
  21250895109, 21238551822, 21225509382, 21211768537, 21197329995, 21182194422, 21166362442, 21149835312, 21132614805, 21114701285,
  21096095188, 21076796791, 21056806326, 21036124098, 21014750248, 20992684871, 20969928747, 20946481872, 20922344194, 20897515613,
  20871995981, 20845785100, 20818882722, 20791288681, 20763002626, 20734024154, 20704352808, 20673988216, 20642929812, 20611176975,
  20578729169, 20545585657, 20511746085, 20477209741, 20441975702, 20406042983, 20369410534, 20332077241, 20294042083, 20255303811,
  20215861104, 20175712572, 20134856752, 20093292278, 20051017534, 20008030824, 19964330372, 19919914584, 19874781652, 19828929280,
  19782355502, 19735058163, 19687034839, 19638283323, 19588800964, 19538585402, 19487633724, 19435943202, 19383510907, 19330333773,
  19276408636, 19221732168, 19166300872, 19110111132, 19053159178, 18995441080, 18936952756, 18877689908, 18817648238, 18756823058,
  18695209468, 18632802351, 18569596352, 18505585864, 18440765018, 18375127654, 18308667310, 18241377195, 18173250251, 18104278922,
  18034455233, 17963770757, 17892216565, 17819783176, 17746460502, 17672237775, 17597103497, 17521045250, 17444049627, 17366102078,
  17287186707, 17207286027, 17126380597, 17044448573, 16961465044, 16877400313, 16792859934, 16707851829, 16622362619, 16536373320,
  16449891873, 16362915397, 16275534588, 16187575145, 16099117355, 16010158205, 15920694643, 15830723573, 15740241858, 15649246315,
  15557733719, 15465694894, 15373132428, 15280042953, 15186423051, 15092269255, 14997578046, 14902339661, 14806556673, 14710225401,
  14613342119, 14515903019, 14417897778, 14319328956, 14220192589, 14120484622, 14020200946, 13919337386, 13817889698, 13715853566,
  13613217677, 13509984503, 13406149506, 13301708067, 13196655486, 13090986982, 12984785461, 12878119301, 12770807164, 12662858662,
  12554253516, 12444986225, 12335066577, 12224473484, 12113201153, 12001338700, 11888784933, 11775533671, 11661578638, 11546913396,
  11431531390, 11315425943, 11198607352, 11081051454, 10962751128, 10843699058, 10723905799, 10603345670, 10482010882, 10359912143,
  10237022515, 10113391191, 9988971312, 9863734622, 9737672116, 9610774516, 9483032326, 9354456656, 9225016595, 9094701861,
  8963501914, 8831405873, 8698425050, 8564525431, 8429695159, 8293922046, 8157227834, 8019583373, 7880923280, 7741288103,
  7600651370, 7458975966, 7316287750, 7172526562, 7027727826, 6881817147, 6734815726, 6586694771, 6437433459, 6287015880,
  6135417761, 5982613625, 5828584575, 5673306976, 5516756328, 5358908907, 5199732402, 5039222777, 4877324701, 4714006345,
  4549234151, 4382972385, 4215182852, 4045825772, 3874857590, 3702232881, 3527902306, 3351824419, 3173927356, 2994149319,
  2812423279, 2628675714, 2442825935, 2254785517, 2064455898, 1871731518, 1676481282, 1478564225, 1277818245, 1074053756,
  867048237, 656530028, 442167351, 223539739, 0]

private def c171_out : List Nat :=
[0, 147192721, 293778801, 439758246, 585131066, 729897277, 874056899, 1017609959, 1160556486, 1302896516,
  1444630088, 1585757245, 1726278036, 1866192512, 2005500730, 2144202749, 2282298633, 2419788450, 2556672270, 2692950167,
  2828622218, 2963688503, 3098149107, 3232004116, 3365253618, 3497897704, 3629936467, 3761370002, 3892198407, 4022421781,
  4152040226, 4281053844, 4409462740, 4537267019, 4664466789, 4791062158, 4917053234, 5042440128, 5167222951, 5291401813,
  5414976827, 5537948104, 5660315757, 5782079897, 5903240637, 6023798088, 6143752361, 6263103568, 6381851818, 6499997221,
  6617539885, 6734479917, 6850817423, 6966552508, 7081685274, 7196215823, 7310144257, 7423470682, 7536195201, 7648317915,
  7759838922, 7870758316, 7981076189, 8090792628, 8199907719, 8308421545, 8416334185, 8523645715, 8630356206, 8736465725,
  8841974333, 8946882087, 9051189039, 9154895236, 9258000719, 9360505525, 9462409683, 9563713219, 9664416150, 9764518489,
  9864020242, 9962921409, 10061221985, 10158921957, 10256021304, 10352519998, 10448418002, 10543715273, 10638411758, 10732507395,
  10826002115, 10918895837, 11011188473, 11102879925, 11193970085, 11284458833, 11374346042, 11463631572, 11552315271, 11640396978,
  11727876517, 11814753702, 11901028334, 11986700199, 12071769072, 12156234713, 12240096868, 12323355268, 12406009629, 12488059652,
  12569505020, 12650345400, 12730580443, 12810209780, 12889233024, 12967649770, 13045459591, 13122662042, 13199256655, 13275242941,
  13350620386, 13425388453, 13499546580, 13573094178, 13646030630, 13718355292, 13790067489, 13861166516, 13931651633, 14001522067,
  14070777007, 14139415604, 14207436968, 14274840166, 14341624217, 14407788092, 14473330708, 14538250924, 14602547538, 14666219279,
  14729264801, 14791682675, 14853471378, 14914629280, 14975154620, 15035048839, 15094313361, 15152949589, 15210959270, 15268344299,
  15325106009, 15381245713, 15436764681, 15491664190, 15545945500, 15599609850, 15652658463, 15705092517, 15756913197, 15808121671,
  15858719087, 15908706575, 15958085221, 16006856065, 16055020182, 16102578683, 16149532552, 16195882726, 16241630235, 16286776062,
  16331321198, 16375266757, 16418613635, 16461362683, 16503514761, 16545070767, 16586031522, 16626397829, 16666170472, 16705350215,
  16743937803, 16781933991, 16819339517, 16856155066, 16892381307, 16928018917, 16963068556, 16997530924, 17031406641, 17064696211,
  17097400181, 17129519079, 17161053960, 17192004853, 17222372257, 17252156651, 17281358491, 17309978215, 17338016238, 17365472956,
  17392348741, 17418643912, 17444358799, 17469493712, 17494048938, 17518024742, 17541421368, 17564239001, 17586477840, 17608138060,
  17629219815, 17649723235, 17669648389, 17688995360, 17707764208, 17725954968, 17743567652, 17760602247, 17777058715, 17792936993,
  17808236952, 17822958478, 17837101432, 17850665649, 17863650936, 17876057074, 17887884330, 17899133369, 17909803792, 17919895258,
  17929407310, 17938339461, 17946691285, 17954462234, 17961651730, 17968259718, 17974285554, 17979728559, 17984588024, 17988863204,
  17992553321, 17995657562, 17998175180, 18000105290, 18001446971, 18002199264, 18002361278, 18001931976, 18000910283, 17999295191,
  17997085542, 17994280471, 17990878845, 17986879371, 17982280713, 17977081486, 17971280260, 17964875676, 17957866204, 17950250261,
  17942026213, 17933192370, 17923747120, 17913688661, 17903015131, 17891724609, 17879815310, 17867285292, 17854132239, 17840354087,
  17825948629, 17810913454, 17795246316, 17778944629, 17762006031, 17744427738, 17726207105, 17707341335, 17687827525, 17667662697,
  17646843746, 17625367438, 17603230446, 17580429324, 17556960503, 17532820296, 17508004849, 17482510305, 17456332506, 17429467133,
  17401909694, 17373655515, 17344699726, 17315037251, 17284662789, 17253570804, 17221755503, 17189210884, 17155930559, 17121907814,
  17087135583, 17051606408, 17015312404, 16978245211, 16940395941, 16901755137, 16862312630, 16822057481, 16780977863, 16739060904,
  16696292496, 16652657014, 16608136963, 16562712449, 16516359532, 16469620545, 16422493757, 16374977428, 16327131397, 16278982910,
  16230437546, 16181493502, 16132144689, 16082393532, 16032238172, 15981676729, 15930707302, 15879323584, 15827528026, 15775318668,
  15722693527, 15669650602, 15616183347, 15562285133, 15507963003, 15453224082, 15398047760, 15342427178, 15286378884, 15229895985,
  15172981021, 15115655682, 15057884192, 14999659407, 14940983818, 14881864854, 14822290309, 14762257753, 14701764717, 14640808724,
  14579387255, 14517502863, 14455153000, 14392329912, 14329030943, 14265258681, 14201010437, 14136294131, 14071096382, 14005398202,
  13939207531, 13872521485, 13805430756, 13737761041, 13669592623, 13600922488, 13531747579, 13462064799, 13391871006, 13321163015,
  13249937596, 13178185572, 13105909526, 13033106087, 12959771834, 12885903297, 12811496952, 12736543034, 12661044111, 12584996498,
  12508396466, 12431240203, 12353517382, 12275230559, 12196375765, 12116948941, 12036945974, 11956362684, 11875194824, 11793438072,
  11711081110, 11628126406, 11544569417, 11460405519, 11375630007, 11290238095, 11204312683, 11117922143, 11030885132, 10943211256,
  10854880231, 10765886550, 10676239994, 10585919469, 10494919175, 10403328222, 10311045410, 10218064553, 10124379366, 10029983406,
  9934870108, 9839032788, 9742481735, 9645192779, 9547158790, 9448372443, 9348844284, 9248548623, 9147477661, 9045642097,
  8943014983, 8839645501, 8735486782, 8630510559, 8524707816, 8418069263, 8310585391, 8202267298, 8093084060, 7983025382,
  7872080709, 7760239147, 7647511992, 7533865214, 7419286941, 7303764968, 7187321019, 7069925925, 6951514285, 6832126627,
  6711736457, 6590306640, 6467863011, 6344345387, 6219789167, 6094119929, 5967358847, 5839477100, 5710453835, 5580273110,
  5448910617, 5316340843, 5182544852, 5047498969, 4911178651, 4773560127, 4634611038, 4494327294, 4352653507, 4209557787,
  4065006510, 3918963870, 3771391595, 3622249820, 3471494897, 3319081298, 3164959571, 3009088144, 2851395014, 2691818223,
  2530290564, 2366738311, 2201080538, 2033228544, 1863083443, 1690539283, 1515464492, 1337717509, 1157135463, 973527746,
  786670404, 596289628, 402050059, 203524068, 0]

private def c172_m0 : List Nat :=
[0, 144654691, 288715404, 432182195, 575055125, 717334259, 859019665, 1000111414, 1140609582, 1280514247,
  1419825492, 1558543402, 1696668065, 1834199573, 1971138020, 2107483503, 2243236122, 2378395979, 2512963179, 2646937828,
  2780320037, 2913109917, 3045307580, 3176913140, 3307926713, 3438348417, 3568178370, 3697416692, 3826063504, 3954118928,
  4081583087, 4208456104, 4334738103, 4460429209, 4585529546, 4710039240, 4833958415, 4957287197, 5080025710, 5202174079,
  5323732427, 5444700878, 5565079555, 5684868579, 5804068071, 5922678151, 6040698937, 6158130547, 6274973096, 6391226698,
  6506891464, 6621967505, 6736454929, 6850353842, 6963664350, 7076386563, 7188520587, 7300066525, 7411024477, 7521394539,
  7631176804, 7740371361, 7848978294, 7956997687, 8064429619, 8171274165, 8277531394, 8383201371, 8488284155, 8592779800,
  8696688356, 8800009866, 8902744368, 9004891894, 9106452470, 9207426115, 9307812843, 9407612661, 9506825568, 9605451560,
  9703490624, 9800942740, 9897807881, 9994086012, 10089777088, 10184881057, 10279397859, 10373327424, 10466669673, 10559424518,
  10651591861, 10743171594, 10834163600, 10924567749, 11014383903, 11103611913, 11192251617, 11280302842, 11367765403, 11454639101,
  11540923726, 11626619054, 11711724848, 11796240856, 11880166813, 11963502437, 12046247433, 12128401489, 12209964276, 12290935450,
  12371314648, 12451101489, 12530295574, 12608896484, 12686903781, 12764317006, 12841135679, 12917359297, 12992987335, 13068019242,
  13142454444, 13216292339, 13289532298, 13362173664, 13434215750, 13505657838, 13576499177, 13646738981, 13716376427, 13785410655,
  13853840763, 13921665807, 13988884795, 14055496687, 14121500391, 14186894756, 14251678570, 14315850553, 14379409351, 14442353528,
  14504681554, 14566391793, 14627482481, 14687954984, 14747810652, 14807050817, 14865676792, 14923690231, 14981092937, 15037886154,
  15094071107, 15149648979, 15204620960, 15258988223, 15312751923, 15365913197, 15418473139, 15470432851, 15521793416, 15572555901,
  15622721353, 15672290777, 15721265133, 15769645415, 15817432655, 15864627757, 15911231581, 15957245078, 16002669153, 16047504721,
  16091752818, 16135414266, 16178489839, 16220980323, 16262886542, 16304209244, 16344949159, 16385106998, 16424683454, 16463679200,
  16502094921, 16539931283, 16577188903, 16613868380, 16649970322, 16685495321, 16720444009, 16754816938, 16788614546, 16821837314,
  16854485704, 16886560703, 16918062279, 16948990866, 16979346878, 17009130709, 17038342734, 17066983305, 17095052756, 17122551399,
  17149479491, 17175837302, 17201625082, 17226843058, 17251491438, 17275570406, 17299080089, 17322020628, 17344392142, 17366194727,
  17387428458, 17408093348, 17428189424, 17447716692, 17466675133, 17485064705, 17502885341, 17520136950, 17536819416, 17552932559,
  17568476214, 17583450190, 17597854271, 17611688214, 17624951750, 17637645093, 17649768855, 17661322588, 17672305904, 17682718299,
  17692559239, 17701828251, 17710524742, 17718648088, 17726198187, 17733174350, 17739575855, 17745401948, 17750651842, 17755324717,
  17759419718, 17762936055, 17765872802, 17768228998, 17770003643, 17771195806, 17771804411, 17771828343, 17771266557, 17770117855,
  17768381334, 17766055822, 17763139992, 17759632469, 17755531835, 17750836623, 17745545440, 17739656721, 17733168850, 17726080160,
  17718388929, 17710093512, 17701192074, 17691682724, 17681563509, 17670832614, 17659488066, 17647527523, 17634948891, 17621749935,
  17607928218, 17593481466, 17578407068, 17562702636, 17546365361, 17529392575, 17511781457, 17493529081, 17474632446, 17455088428,
  17434893771, 17414045129, 17392539037, 17370371908, 17347540037, 17324039554, 17299866586, 17275016961, 17249486346, 17223270238,
  17196363952, 17168762607, 17140461119, 17111454180, 17081736248, 17051301526, 17020144008, 16988257306, 16955634707, 16922269148,
  16888153177, 16853278915, 16817638015, 16781221601, 16744020234, 16706023765, 16667221281, 16627600985, 16587150040, 16545854383,
  16503698439, 16460664776, 16416733575, 16371880996, 16326644052, 16281021039, 16235010225, 16188609870, 16141879813, 16094847300,
  16047417909, 15999589838, 15951356999, 15902721816, 15853682430, 15804236960, 15754383507, 15704115762, 15653436177, 15602342792,
  15550833624, 15498906672, 15446555391, 15393773151, 15340566994, 15286944047, 15232883699, 15178379091, 15123446770, 15068079845,
  15012280854, 14956071488, 14899415971, 14842307159, 14784747544, 14726744553, 14668285981, 14609369398, 14549992336, 14490152317,
  14429846821, 14369078402, 14307844512, 14246137397, 14183954401, 14121298112, 14058165841, 13994565509, 13930483733, 13865901527,
  13800826829, 13735256756, 13669282000, 13602728258, 13535675814, 13468121652, 13400062717, 13331495910, 13262418090, 13192826072,
  13122716627, 13052080576, 12980920504, 12909233039, 12837014760, 12764262196, 12690971825, 12617133880, 12542750930, 12467819291,
  12392335232, 12316294942, 12239688094, 12162517244, 12084778424, 12006467573, 11927580579, 11848113263, 11768061376, 11687420598,
  11606179610, 11524340880, 11441899865, 11358851941, 11275192403, 11190916464, 11106107025, 11020832459, 10934911421, 10848353519,
  10761138467, 10673260759, 10584730176, 10495525624, 10405641303, 10315166323, 10223999485, 10132134601, 10039565388, 9946285401,
  9852288077, 9757566730, 9662131651, 9565958669, 9469040653, 9371370279, 9272958093, 9173778406, 9073823418, 8973103827,
  8871592686, 8769339178, 8666296433, 8562436184, 8457749414, 8352226834, 8245858936, 8138656817, 8030589553, 7921646849,
  7811818150, 7701092561, 7589481379, 7476950575, 7363488275, 7249082275, 7133754299, 7017475178, 6900179511, 6781907826,
  6662633630, 6542319786, 6420992131, 6298590480, 6175150233, 6050596969, 5924951860, 5798186087, 5670278795, 5541214043,
  5410967523, 5279513722, 5146833704, 5012903794, 4877699449, 4741196899, 4603363783, 4464196012, 4323638198, 4181658452,
  4038223148, 3893296482, 3746840180, 3598814378, 3449175428, 3297877802, 3144872049, 2990116596, 2833539439, 2675078622,
  2514666937, 2352230658, 2187688859, 2020952839, 1851923711, 1680495524, 1506536707, 1329905697, 1150439624, 967947880,
  782206511, 592941709, 399818113, 202408095, 0]

private def c172_out : List Nat :=
[0, 144654363, 288714750, 432181217, 575053825, 717332638, 859017724, 1000109155, 1140607007, 1280511358,
  1419822290, 1558539889, 1696664243, 1834195444, 1971133585, 2107478764, 2243231081, 2378390638, 2512957540, 2646931892,
  2780313806, 2913103393, 3045300765, 3176906036, 3307919322, 3438340740, 3568170409, 3697408449, 3826054981, 3954110127,
  4081574009, 4208446751, 4334728477, 4460419312, 4585519380, 4710028807, 4833947717, 4957276235, 5080014486, 5202162595,
  5323720686, 5444688881, 5565067304, 5684856076, 5804055318, 5922665150, 6040685690, 6158117055, 6274959361, 6391212722,
  6506877249, 6621953053, 6736440242, 6850338921, 6963649198, 7076371181, 7188504977, 7300050689, 7411008417, 7521378257,
  7631160302, 7740354640, 7848961357, 7956980535, 8064412254, 8171256589, 8277513609, 8383183378, 8488265956, 8592761398,
  8696669752, 8799991062, 8902725366, 9004872696, 9106433078, 9207406531, 9307793069, 9407592698, 9506805419, 9605431226,
  9703470107, 9800922043, 9897787006, 9994064960, 10089755861, 10184859657, 10279376288, 10373305684, 10466647766, 10559402445,
  10651569624, 10743149196, 10834141042, 10924545033, 11014361031, 11103588887, 11192228439, 11280279514, 11367741926, 11454615477,
  11540899957, 11626595142, 11711700795, 11796216664, 11880142483, 11963477972, 12046222834, 12128376758, 12209939415, 12290910461,
  12371289532, 12451076248, 12530270210, 12608870999, 12686878177, 12764291285, 12841109842, 12917333347, 12992961273, 13067993071,
  13142428165, 13216265954, 13289505809, 13362147073, 13434189059, 13505631048, 13576472290, 13646711998, 13716349351, 13785383487,
  13853813505, 13921638461, 13988857363, 14055469171, 14121472792, 14186867076, 14251650811, 14315822717, 14379381440, 14442325543,
  14504653497, 14566363666, 14627454285, 14687926721, 14747782324, 14807022425, 14865648338, 14923661717, 14981064365, 15037857525,
  15094042423, 15149620242, 15204592172, 15258959386, 15312723038, 15365884266, 15418444163, 15470403832, 15521764356, 15572526801,
  15622692215, 15672261602, 15721235923, 15769616172, 15817403380, 15864598451, 15911202246, 15957215715, 16002639764, 16047475308,
  16091723382, 16135384808, 16178460361, 16220950827, 16262857029, 16304179716, 16344919617, 16385077443, 16424653887, 16463649623,
  16502065336, 16539901691, 16577159306, 16613838778, 16649940718, 16685465715, 16720414403, 16754787333, 16788584943, 16821807715,
  16854456111, 16886531117, 16918032701, 16948961297, 16979317319, 17009101162, 17038313200, 17066953786, 17095023253, 17122521913,
  17149450023, 17175807853, 17201595653, 17226813651, 17251462054, 17275541046, 17299050754, 17321991319, 17344362861, 17366165475,
  17387399236, 17408064157, 17428160266, 17447687568, 17466646044, 17485035652, 17502856325, 17520107972, 17536790478, 17552903662,
  17568447359, 17583421378, 17597825503, 17611659491, 17624923073, 17637616464, 17649740274, 17661294057, 17672277424, 17682689871,
  17692530864, 17701799930, 17710496475, 17718619877, 17726170033, 17733146254, 17739547818, 17745373971, 17750623926, 17755296863,
  17759391927, 17762908328, 17765845140, 17768201402, 17769976114, 17771168345, 17771777019, 17771801021, 17771239305, 17770090675,
  17768354226, 17766028788, 17763113032, 17759605585, 17755505027, 17750809892, 17745518787, 17739630147, 17733142356, 17726053747,
  17718362598, 17710067263, 17701165909, 17691656643, 17681537513, 17670806704, 17659462243, 17647501788, 17634923245, 17621724379,
  17607902752, 17593456091, 17578381785, 17562677445, 17546340263, 17529367571, 17511756548, 17493504268, 17474607730, 17455063809,
  17434869250, 17414020707, 17392514715, 17370347686, 17347515917, 17324015536, 17299842671, 17274993150, 17249462640, 17223246638,
  17196340458, 17168739220, 17140437840, 17111431009, 17081713186, 17051278574, 17020121167, 16988234576, 16955612089, 16922246642,
  16888130784, 16853256636, 16817615850, 16781199551, 16743998300, 16706001948, 16667199581, 16627579403, 16587128577, 16545833039,
  16503677215, 16460643672, 16416712592, 16371860135, 16326623313, 16281000422, 16234989730, 16188589497, 16141859562, 16094827171,
  16047397902, 15999569953, 15951337236, 15902702175, 15853662911, 15804217563, 15754364232, 15704096609, 15653417146, 15602323883,
  15550814837, 15498888007, 15446536848, 15393754730, 15340548695, 15286925870, 15232865644, 15178361158, 15123428959, 15068062156,
  15012263287, 14956054043, 14899398648, 14842289958, 14784730465, 14726727596, 14668269146, 14609352685, 14549975745, 14490135848,
  14429830474, 14369062177, 14307828409, 14246121416, 14183938542, 14121282375, 14058150226, 13994550016, 13930468362, 13865886278,
  13800811702, 13735241751, 13669267117, 13602713497, 13535661175, 13468107135, 13400048322, 13331481637, 13262403939, 13192812043,
  13122702720, 13052066791, 12980906841, 12909219498, 12837001341, 12764248899, 12690958650, 12617120827, 12542737999, 12467806482,
  12392322545, 12316282377, 12239675651, 12162504923, 12084766225, 12006455496, 11927568624, 11848101430, 11768049665, 11687409009,
  11606168143, 11524329535, 11441888642, 11358840840, 11275181424, 11190905607, 11106096290, 11020821846, 10934900930, 10848343150,
  10761128220, 10673250634, 10584720173, 10495515743, 10405631544, 10315156686, 10223989970, 10132125208, 10039556117, 9946276252,
  9852279050, 9757557825, 9662122868, 9565950008, 9469032114, 9371361862, 9272949798, 9173770233, 9073815367, 8973095898,
  8871584879, 8769331493, 8666288870, 8562428743, 8457742095, 8352219637, 8245851861, 8138649864, 8030582722, 7921640140,
  7811811563, 7701086096, 7589475036, 7476944353, 7363482175, 7249076297, 7133748443, 7017469444, 6900173899, 6781902336,
  6662628262, 6542314540, 6420987007, 6298585478, 6175145353, 6050592211, 5924947224, 5798181573, 5670274403, 5541209773,
  5410963375, 5279509696, 5146829800, 5012900012, 4877695789, 4741193361, 4603360367, 4464192718, 4323635026, 4181655402,
  4038220220, 3893293676, 3746837496, 3598811816, 3449172988, 3297875484, 3144869853, 2990114522, 2833537487, 2675076792,
  2514665229, 2352229072, 2187687395, 2020951497, 1851922491, 1680494426, 1506535731, 1329904843, 1150438892, 967947270,
  782206023, 592941343, 399817869, 202407973, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 484 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 354 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 89669319 90364430 1000000 tailC_130_1024 354 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 220605729181 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    220605729181 * 695111 ^ 80 ≤ 1 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 484, (runPrimalTours 484 130 1024 80 (gsInitList180 484)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 484) (b := 130) (epsP := 1024) (s_sub_b := 354) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 89669319) (bp := 90364430) (p := 695111) (q := 1000000)
    (D := 1000000000) (A := 220605729181) (B := 1) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c171_all : runPrimalTours 484 171 44000 5 u130 = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 313) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 484 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 312) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 484 172 44000 11 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 312) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 484 172 44000 25 c171_out = c172_out := by
  have ha0 : runPrimalTours 484 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 484 172 44000 25 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 484 172 44000 t c171_out) (show (25 : Nat) = 14 + 11 from rfl)).trans
      ((runPrimalTours_add 484 172 44000 14 11 c171_out).trans
        ((congrArg (runPrimalTours 484 172 44000 11) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 484 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 484 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 144654362 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 484 W14_D_FIN W14_EPS_172 (runCone 484 w14OuterCone c172_out) = 144654362 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 144654362 D24 (745178 * 745178) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 484 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 484 484 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 484 484 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 484, (gsSchedUQ24_180 484 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 484 w14OuterStages = (runPrimalTours 484 172 W14_EPS_172 25 (runPrimalTours 484 171 W14_EPS_172 5 (runPrimalTours 484 130 W14_EPS_PRE 80 (gsInitList180 484)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 484 w14OuterStages = (runPrimalTours 484 172 44000 25 (runPrimalTours 484 171 44000 5 (runPrimalTours 484 130 1024 80 (gsInitList180 484)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 484, (runPrimalTours 484 171 44000 5 (runPrimalTours 484 130 1024 80 (gsInitList180 484))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 25 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 484 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 484) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 484) (le_refl 484)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 484) (le_refl 484)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 144654362 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 484 W14_D_FIN W14_EPS_172
            (runCone 484 w14OuterCone (gsSchedUQ24_180 484 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 484 W14_D_FIN W14_EPS_172 (runCone 484 w14OuterCone c172_out) := hmono_n
      _ = 144654362 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((144654362 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((745178 * 745178 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
