import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 353` Hermite Multiplier (`gamma = 24013724 / 1000000 = 24.013724`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x13` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `106656971` (`gamma_exact = 24.013722 <= 24.013724`).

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
def W14_GAMMA_NUM : Nat := 24013724
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 13 W14_EPS_172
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
[0, 889112576, 1773173376, 2652182400, 3526139648, 4395045120, 5258898816, 6117700736, 6971450880, 7820149248,
  8663795840, 9502390656, 10335933696, 11164424960, 11987864448, 12806252160, 13619588096, 14427872256, 15231104640, 16029285248,
  16822414080, 17610491136, 18393516416, 19171489920, 19944411648, 20712281600, 21475099776, 22232866176, 22985580800, 23733243648,
  24475854720, 25213414016, 25945921536, 26673377280, 27395781248, 28113133440, 28825433856, 29532682496, 30234879360, 30932024448,
  31624117760, 32311159296, 32993149056, 33670087040, 34341973248, 35008807680, 35670590336, 36327321216, 36979000320, 37625627648,
  38267203200, 38903726976, 39535198976, 40161619200, 40782987648, 41399304320, 42010569216, 42616782336, 43217943680, 43814053248,
  44405111040, 44991117056, 45572071296, 46147973760, 46718824448, 47284623360, 47845370496, 48401065856, 48951709440, 49497301248,
  50037841280, 50573329536, 51103766016, 51629150720, 52149483648, 52664764800, 53174994176, 53680171776, 54180297600, 54675371648,
  55165393920, 55650364416, 56130283136, 56605150080, 57074965248, 57539728640, 57999440256, 58454100096, 58903708160, 59348264448,
  59787768960, 60222221696, 60651622656, 61075971840, 61495269248, 61909514880, 62318708736, 62722850816, 63121941120, 63515979648,
  63904966400, 64288901376, 64667784576, 65041616000, 65410395648, 65774123520, 66132799616, 66486423936, 66834996480, 67178517248,
  67516986240, 67850403456, 68178768896, 68502082560, 68820344448, 69133554560, 69441712896, 69744819456, 70042874240, 70335877248,
  70623828480, 70906727936, 71184575616, 71457371520, 71725115648, 71987808000, 72245448576, 72498037376, 72745574400, 72988059648,
  73225493120, 73457874816, 73685204736, 73907482880, 74124709248, 74336883840, 74544006656, 74746077696, 74943096960, 75135064448,
  75321980160, 75503844096, 75680656256, 75852416640, 76019125248, 76180782080, 76337387136, 76488940416, 76635441920, 76776891648,
  76913289600, 77044635776, 77170930176, 77292172800, 77408363648, 77519502720, 77625590016, 77726625536, 77822609280, 77913541248,
  77999421440, 78080249856, 78156026496, 78226751360, 78292424448, 78353045760, 78408615296, 78459133056, 78504599040, 78545013248,
  78580375680, 78610686336, 78635945216, 78656152320, 78671307648, 78681411200, 78686462976, 78686462976, 78681411200, 78671307648,
  78656152320, 78635945216, 78610686336, 78580375680, 78545013248, 78504599040, 78459133056, 78408615296, 78353045760, 78292424448,
  78226751360, 78156026496, 78080249856, 77999421440, 77913541248, 77822609280, 77726625536, 77625590016, 77519502720, 77408363648,
  77292172800, 77170930176, 77044635776, 76913289600, 76776891648, 76635441920, 76488940416, 76337387136, 76180782080, 76019125248,
  75852416640, 75680656256, 75503844096, 75321980160, 75135064448, 74943096960, 74746077696, 74544006656, 74336883840, 74124709248,
  73907482880, 73685204736, 73457874816, 73225493120, 72988059648, 72745574400, 72498037376, 72245448576, 71987808000, 71725115648,
  71457371520, 71184575616, 70906727936, 70623828480, 70335877248, 70042874240, 69744819456, 69441712896, 69133554560, 68820344448,
  68502082560, 68178768896, 67850403456, 67516986240, 67178517248, 66834996480, 66486423936, 66132799616, 65774123520, 65410395648,
  65041616000, 64667784576, 64288901376, 63904966400, 63515979648, 63121941120, 62722850816, 62318708736, 61909514880, 61495269248,
  61075971840, 60651622656, 60222221696, 59787768960, 59348264448, 58903708160, 58454100096, 57999440256, 57539728640, 57074965248,
  56605150080, 56130283136, 55650364416, 55165393920, 54675371648, 54180297600, 53680171776, 53174994176, 52664764800, 52149483648,
  51629150720, 51103766016, 50573329536, 50037841280, 49497301248, 48951709440, 48401065856, 47845370496, 47284623360, 46718824448,
  46147973760, 45572071296, 44991117056, 44405111040, 43814053248, 43217943680, 42616782336, 42010569216, 41399304320, 40782987648,
  40161619200, 39535198976, 38903726976, 38267203200, 37625627648, 36979000320, 36327321216, 35670590336, 35008807680, 34341973248,
  33670087040, 32993149056, 32311159296, 31624117760, 30932024448, 30234879360, 29532682496, 28825433856, 28113133440, 27395781248,
  26673377280, 25945921536, 25213414016, 24475854720, 23733243648, 22985580800, 22232866176, 21475099776, 20712281600, 19944411648,
  19171489920, 18393516416, 17610491136, 16822414080, 16029285248, 15231104640, 14427872256, 13619588096, 12806252160, 11987864448,
  11164424960, 10335933696, 9502390656, 8663795840, 7820149248, 6971450880, 6117700736, 5258898816, 4395045120, 3526139648,
  2652182400, 1773173376, 889112576, 0]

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
[0, 128189929, 255659337, 382408394, 508437274, 633746155, 758335219, 882204656, 1005354667, 1127785456,
  1249497227, 1370490186, 1490764539, 1610320493, 1729158253, 1847278024, 1964680016, 2081364437, 2197331493, 2312581387,
  2427114321, 2540930492, 2654030094, 2766413319, 2878080354, 2989031382, 3099266582, 3208786126, 3317590183, 3425678915,
  3533052479, 3639711024, 3745654696, 3850883634, 3955397969, 4059197824, 4162283312, 4264654537, 4366311595, 4467254571,
  4567483539, 4666998561, 4765799689, 4863886964, 4961260413, 5057920050, 5153865876, 5249097879, 5343616033, 5437420295,
  5530510608, 5622886898, 5714549072, 5805497023, 5895730622, 5985249725, 6074054165, 6162143757, 6249518293, 6336177544,
  6422121258, 6507349160, 6591860950, 6675656302, 6758734864, 6841096257, 6922740072, 7003665872, 7083873188, 7163361520,
  7242130335, 7320179063, 7397507098, 7474113795, 7549998470, 7625160395, 7699598800, 7773312867, 7846301731, 7918564475,
  7990100129, 8060907663, 8130985989, 8200333953, 8268950332, 8336833830, 8403983073, 8470396602, 8536072865, 8601010212,
  8665206881, 8728660990, 8791370523, 8853333311, 8914547009, 8975009062, 9034721593, 9093686770, 9151906642, 9209383094,
  9266118059, 9322113433, 9377371795, 9431894364, 9485682965, 9538739389, 9591065387, 9642662674, 9693532927, 9743677786,
  9793098854, 9841797651, 9889775705, 9937034505, 9983575505, 10029400119, 10074509724, 10118905610, 10162589079, 10205561393,
  10247823777, 10289377416, 10330223407, 10370362858, 10409796838, 10448526377, 10486552465, 10523876053, 10560498052, 10596419331,
  10631640668, 10666162852, 10699986631, 10733112713, 10765541764, 10797274408, 10828311902, 10858656019, 10888307123, 10917265650,
  10945531877, 10973106036, 10999988432, 11026179206, 11051678453, 11076486953, 11100604702, 11124031648, 11146767691, 11168812683,
  11190166426, 11210828672, 11230799255, 11250077824, 11268663976, 11286557254, 11303757286, 11320263506, 11336075293, 11351192111,
  11365613223, 11379338275, 11392366555, 11404697140, 11416329045, 11427261220, 11437492551, 11447022017, 11455848369, 11463970286,
  11471386378, 11478095182, 11484095332, 11489385212, 11493963126, 11497827298, 11500976134, 11503407826, 11505120078, 11506110924,
  11506378209, 11505919509, 11504732618, 11502814883, 11500163945, 11496776891, 11492650993, 11487783322, 11482170812, 11475810299,
  11468698455, 11460831783, 11452206667, 11442819337, 11432665863, 11421742163, 11410043939, 11397566893, 11384306337, 11370257371,
  11355414878, 11339773503, 11323327639, 11306071417, 11287998677, 11269102957, 11249377466, 11228815146, 11207408441, 11185149376,
  11162029524, 11138039956, 11113171191, 11087413141, 11060755038, 11033185384, 11004691761, 10975260762, 10944877837, 10913527090,
  10881191034, 10847850228, 10813482828, 10778063923, 10741563816, 10704588061, 10667144580, 10629219994, 10590795319, 10551878496,
  10512466644, 10472650459, 10432255640, 10391362474, 10349967948, 10308069010, 10265662564, 10222745473, 10179314554, 10135366582,
  10090892381, 10045894539, 10000369688, 9954314410, 9907725238, 9860598653, 9812924892, 9764706528, 9715939880, 9666621222,
  9616746746, 9566306129, 9515301931, 9463730188, 9411586845, 9358867793, 9305568857, 9251685793, 9197214285, 9142143020,
  9086474470, 9030204097, 8973327282, 8915839325, 8857735445, 8799098548, 8739997012, 8680249499, 8619865621, 8558825099,
  8497122432, 8434767408, 8371738939, 8308031232, 8243733403, 8178744260, 8113057622, 8046667213, 7979566595, 7911749213,
  7843208390, 7773954423, 7703963149, 7633227447, 7561740001, 7489511366, 7416515861, 7342745697, 7268211582, 7192886578,
  7116819878, 7039964623, 6962292557, 6883794675, 6804461699, 6724284133, 6643273087, 6561397650, 6478647540, 6395012217,
  6310480800, 6225064601, 6138729606, 6051463958, 5963255469, 5874125881, 5784046044, 5692950575, 5600880022, 5507807913,
  5413697133, 5318573541, 5222376977, 5125142865, 5026796810, 4927360013, 4826803682, 4725106994, 4622254039, 4518220544,
  4412981032, 4306516606, 4198803631, 4089817607, 3979534810, 3867922929, 3754977928, 3640644476, 3524890744, 3407683174,
  3288986032, 3168761123, 3046968667, 2923565109, 2798505024, 2671739073, 2543225810, 2412893371, 2280679958, 2146518542,
  2010335601, 1872050446, 1731574652, 1588809657, 1443649901, 1295964289, 1145611856, 992430500, 836230635, 676789740,
  513836155, 347038102, 175975114, 0]

private def eVec130 : List Nat :=
[0, 15431461, 30749275, 45952946, 61041993, 76015950, 90874364, 105616795, 120242817, 134752019,
  149144002, 163418379, 177574778, 191612838, 205532211, 219332562, 233013568, 246574918, 260016312, 273337461,
  286538091, 299617937, 312576744, 325414270, 338130283, 350724563, 363196898, 375547091, 387774949, 399880295,
  411862958, 423722779, 435459608, 447073305, 458563739, 469930788, 481174340, 492294291, 503290547, 514163022,
  524911639, 535536330, 546037034, 556413699, 566666282, 576794746, 586799064, 596679216, 606435190, 616066979,
  625574587, 634958024, 644217306, 653352458, 662363511, 671250502, 680013476, 688652486, 697167587, 705558846,
  713826332, 721970123, 729990301, 737886956, 745660182, 753310081, 760836759, 768240328, 775520907, 782678619,
  789713592, 796625960, 803415863, 810083444, 816628854, 823052247, 829353781, 835533621, 841591934, 847528896,
  853344682, 859039475, 864613463, 870066835, 875399786, 880612517, 885705230, 890678132, 895531434, 900265352,
  904880104, 909375913, 913753005, 918011609, 922151958, 926174290, 930079512, 933868524, 937542221, 941101490,
  944547211, 947880257, 951101495, 954211786, 957211982, 960102931, 962885472, 965560440, 968128663, 970590961,
  972948149, 975201036, 977350424, 979397109, 981341881, 983185525, 984928817, 986572531, 988117431, 989564279,
  990913828, 992166827, 993324018, 994386139, 995353920, 996228088, 997009363, 997698458, 998296084, 998802944,
  999219736, 999547152, 999785881, 999936605, 1000000000, 999976738, 999867487, 999672906, 999393653, 999030380,
  998583731, 998054350, 997442871, 996749927, 995976145, 995122145, 994188546, 993175959, 992084992, 990916249,
  989670326, 988347819, 986949315, 985475400, 983926654, 982303653, 980606967, 978837163, 976994804, 975080448,
  973094649, 971037956, 968910915, 966714066, 964447948, 962113092, 959710027, 957239278, 954701366, 952096808,
  949426115, 946689797, 943888359, 941022301, 938092121, 935098312, 932041362, 928921759, 925739984, 922496515,
  919191826, 915826389, 912400671, 908915136, 905370243, 901766450, 898104209, 894383970, 890606179, 886771280,
  882879710, 878931907, 874928302, 870869325, 866755402, 862586955, 858364404, 854088166, 849758652, 845376274,
  840941437, 836454545, 831915998, 827326195, 822685528, 817994390, 813253168, 808462249, 803622013, 798732841,
  793795109, 788809191, 783775456, 778694274, 773566009, 768391023, 763169675, 757902322, 752589319, 747231015,
  741827761, 736379900, 730887778, 725351733, 719772105, 714192477, 708612849, 703033221, 697453593, 691873965,
  686294337, 680714709, 675135081, 669555453, 663975825, 658396197, 652816569, 647236941, 641657313, 636077685,
  630498057, 624918429, 619338801, 613759173, 608179545, 602599917, 597020289, 591440661, 585861033, 580281405,
  574701777, 569122149, 563542521, 557962893, 552383265, 546803637, 541224009, 535644381, 530064753, 524485125,
  518905497, 513325868, 507746239, 502166610, 496586981, 491007352, 485427723, 479848094, 474268465, 468688836,
  463109207, 457529578, 451949949, 446370320, 440790691, 435211062, 429631433, 424051804, 418472175, 412892546,
  407312917, 401733288, 396153659, 390574030, 384994401, 379414772, 373835143, 368255514, 362675885, 357096256,
  351516627, 345936998, 340357369, 334777740, 329198111, 323618482, 318038853, 312459224, 306879595, 301299966,
  295720337, 290140708, 284561079, 278981450, 273401821, 267822192, 262242563, 256662934, 251083305, 245503676,
  239924047, 234344418, 228764789, 223185160, 217605531, 212025902, 206446273, 200866644, 195287015, 189707386,
  184127757, 178548128, 172968499, 167388870, 161809241, 156229612, 150649983, 145070354, 139490725, 133911096,
  128331467, 122751838, 117172209, 111592580, 106012951, 100433322, 94853693, 89274064, 83694435, 78114806,
  72535177, 66955548, 61375919, 55796290, 50216661, 44637032, 39057403, 33477774, 27898145, 22318516,
  16738887, 11159258, 5579629, 0]

private def u130 : List Nat :=
[0, 128189930, 255659338, 382408395, 508437275, 633746156, 758335220, 882204657, 1005354668, 1127785457,
  1249497228, 1370490187, 1490764540, 1610320494, 1729158254, 1847278025, 1964680017, 2081364438, 2197331494, 2312581388,
  2427114322, 2540930493, 2654030095, 2766413320, 2878080355, 2989031383, 3099266583, 3208786127, 3317590184, 3425678916,
  3533052480, 3639711025, 3745654697, 3850883635, 3955397970, 4059197825, 4162283313, 4264654538, 4366311596, 4467254572,
  4567483540, 4666998562, 4765799690, 4863886965, 4961260414, 5057920051, 5153865877, 5249097880, 5343616034, 5437420296,
  5530510609, 5622886899, 5714549073, 5805497024, 5895730623, 5985249726, 6074054166, 6162143758, 6249518294, 6336177545,
  6422121259, 6507349161, 6591860951, 6675656303, 6758734865, 6841096258, 6922740073, 7003665873, 7083873189, 7163361521,
  7242130336, 7320179064, 7397507099, 7474113796, 7549998471, 7625160396, 7699598801, 7773312868, 7846301732, 7918564476,
  7990100130, 8060907664, 8130985990, 8200333954, 8268950333, 8336833831, 8403983074, 8470396603, 8536072866, 8601010213,
  8665206882, 8728660991, 8791370524, 8853333312, 8914547010, 8975009063, 9034721594, 9093686771, 9151906643, 9209383095,
  9266118060, 9322113434, 9377371796, 9431894365, 9485682966, 9538739390, 9591065388, 9642662675, 9693532928, 9743677787,
  9793098855, 9841797652, 9889775706, 9937034506, 9983575506, 10029400120, 10074509725, 10118905611, 10162589080, 10205561394,
  10247823778, 10289377417, 10330223408, 10370362859, 10409796839, 10448526378, 10486552466, 10523876054, 10560498053, 10596419332,
  10631640669, 10666162853, 10699986632, 10733112714, 10765541765, 10797274409, 10828311903, 10858656020, 10888307124, 10917265651,
  10945531878, 10973106037, 10999988433, 11026179207, 11051678454, 11076486954, 11100604703, 11124031649, 11146767692, 11168812684,
  11190166427, 11210828673, 11230799256, 11250077825, 11268663977, 11286557255, 11303757287, 11320263507, 11336075294, 11351192112,
  11365613224, 11379338276, 11392366556, 11404697141, 11416329046, 11427261221, 11437492552, 11447022018, 11455848370, 11463970287,
  11471386379, 11478095183, 11484095333, 11489385213, 11493963127, 11497827299, 11500976135, 11503407827, 11505120079, 11506110925,
  11506378210, 11505919510, 11504732619, 11502814884, 11500163946, 11496776892, 11492650994, 11487783323, 11482170813, 11475810300,
  11468698456, 11460831784, 11452206668, 11442819338, 11432665864, 11421742164, 11410043940, 11397566894, 11384306338, 11370257372,
  11355414879, 11339773504, 11323327640, 11306071418, 11287998678, 11269102958, 11249377467, 11228815147, 11207408442, 11185149377,
  11162029525, 11138039957, 11113171192, 11087413142, 11060755039, 11033185385, 11004691762, 10975260763, 10944877838, 10913527091,
  10881191035, 10847850229, 10813482829, 10778063924, 10741563817, 10704588062, 10667144581, 10629219995, 10590795320, 10551878497,
  10512466645, 10472650460, 10432255641, 10391362475, 10349967949, 10308069011, 10265662565, 10222745474, 10179314555, 10135366583,
  10090892382, 10045894540, 10000369689, 9954314411, 9907725239, 9860598654, 9812924893, 9764706529, 9715939881, 9666621223,
  9616746747, 9566306130, 9515301932, 9463730189, 9411586846, 9358867794, 9305568858, 9251685794, 9197214286, 9142143021,
  9086474471, 9030204098, 8973327283, 8915839326, 8857735446, 8799098549, 8739997013, 8680249500, 8619865622, 8558825100,
  8497122433, 8434767409, 8371738940, 8308031233, 8243733404, 8178744261, 8113057623, 8046667214, 7979566596, 7911749214,
  7843208391, 7773954424, 7703963150, 7633227448, 7561740002, 7489511367, 7416515862, 7342745698, 7268211583, 7192886579,
  7116819879, 7039964624, 6962292558, 6883794676, 6804461700, 6724284134, 6643273088, 6561397651, 6478647541, 6395012218,
  6310480801, 6225064602, 6138729607, 6051463959, 5963255470, 5874125882, 5784046045, 5692950576, 5600880023, 5507807914,
  5413697134, 5318573542, 5222376978, 5125142866, 5026796811, 4927360014, 4826803683, 4725106995, 4622254040, 4518220545,
  4412981033, 4306516607, 4198803632, 4089817608, 3979534811, 3867922930, 3754977929, 3640644477, 3524890745, 3407683175,
  3288986033, 3168761124, 3046968668, 2923565110, 2798505025, 2671739074, 2543225811, 2412893372, 2280679959, 2146518543,
  2010335602, 1872050447, 1731574653, 1588809658, 1443649902, 1295964290, 1145611857, 992430501, 836230636, 676789741,
  513836156, 347038103, 175975115, 0]

private def c172_out : List Nat :=
[0, 106656975, 212706856, 318148550, 422980907, 527202714, 630812693, 733809489, 836191665, 937957692,
  1039105934, 1139634626, 1239545135, 1338838811, 1437516985, 1535580971, 1633032423, 1729873143, 1826104376, 1921727346,
  2016743237, 2111153239, 2204958525, 2298160249, 2390759549, 2482757519, 2574155260, 2664953856, 2755154373, 2844757859,
  2933765318, 3022177710, 3109996031, 3197221310, 3283854453, 3369896320, 3455347861, 3540209982, 3624483597, 3708169743,
  3791269241, 3873782866, 3955711403, 4037055677, 4117816435, 4197994407, 4277590305, 4356604821, 4435038628, 4512892412,
  4590166838, 4666862524, 4742980068, 4818520079, 4893483147, 4967869906, 5041680907, 5114916588, 5187577431, 5259663898,
  5331176975, 5402116630, 5472483297, 5542277390, 5611499304, 5680149412, 5748228068, 5815735605, 5882672335, 5949038515,
  6014834416, 6080060287, 6144716356, 6208802829, 6272319891, 6335267670, 6397646306, 6459455918, 6520696603, 6581368434,
  6641471425, 6701005604, 6759970976, 6818367523, 6876195201, 6933453944, 6990143662, 7046264238, 7101815492, 7156797259,
  7211209348, 7265051543, 7318323601, 7371025253, 7423156714, 7474718594, 7525710447, 7576131884, 7625982400, 7675261463,
  7723968599, 7772103214, 7819664685, 7866652911, 7913067201, 7958906834, 8004171057, 8048859082, 8092970088, 8136503221,
  8179457691, 8221832573, 8263626904, 8304839686, 8345469986, 8385516729, 8424978801, 8463855155, 8502144594, 8539846215,
  8576958846, 8613481159, 8649411781, 8684749293, 8719492228, 8753639192, 8787188621, 8820138900, 8852488360, 8884235280,
  8915378015, 8945914730, 8975843533, 9005162472, 9033869733, 9061963341, 9089440955, 9116300481, 9142539684, 9168156126,
  9193147534, 9217511297, 9241245026, 9264345913, 9286811290, 9308638336, 9329824125, 9350365656, 9370259804, 9389503314,
  9408092839, 9426024915, 9443295955, 9459902254, 9475839942, 9491105146, 9505693694, 9519601253, 9532823319, 9545355208,
  9557192038, 9568328726, 9578759964, 9588480210, 9597483666, 9605764327, 9613315804, 9620131385, 9626204007, 9631526218,
  9636090139, 9639887422, 9642909192, 9645146010, 9646587726, 9647223427, 9647041317, 9646028559, 9644171089, 9641453333,
  9637857859, 9633364848, 9627950459, 9622151706, 9615966883, 9609394259, 9602432094, 9595140227, 9587545904, 9579554704,
  9571164824, 9562370175, 9553173182, 9543571986, 9533564707, 9523149444, 9512319890, 9501078496, 9489423301, 9477352324,
  9464863563, 9451950472, 9438606422, 9424838455, 9410653698, 9396031540, 9380965122, 9365470991, 9349542256, 9333181456,
  9316410280, 9299192953, 9281522331, 9263400906, 9244836105, 9225815723, 9206337330, 9186398458, 9165996629, 9145129323,
  9123799095, 9102003395, 9079734470, 9056989664, 9033771565, 9010077485, 8985915343, 8961271758, 8936127742, 8910491235,
  8884359352, 8857822787, 8830707236, 8803092982, 8774977010, 8746356265, 8717227648, 8687588018, 8657434190, 8626762935,
  8595565074, 8563843192, 8531593917, 8498813828, 8465499455, 8431647274, 8397247519, 8362302760, 8326809311, 8290763443,
  8254161343, 8216992686, 8179260027, 8140959397, 8102086737, 8062637934, 8022608808, 7981995111, 7940792523, 7898989725,
  7856589185, 7813586360, 7769976626, 7725755278, 7680917529, 7635546280, 7589709904, 7543227057, 7496107345, 7448330483,
  7399890966, 7350798574, 7301032212, 7250586081, 7199549291, 7147820643, 7095393949, 7042262926, 6988421129, 6933861995,
  6878578839, 6822581950, 6765847158, 6708367333, 6650135149, 6591161153, 6531419656, 6470902858, 6409621458, 6347548508,
  6284733190, 6221128635, 6156706576, 6091457996, 6025373607, 5958443899, 5890679970, 5822050896, 5752546382, 5682155873,
  5610868475, 5538695484, 5465602870, 5391578761, 5316610951, 5240721165, 5163880235, 5086022758, 5007189263, 4927353257,
  4846477603, 4764588138, 4681624678, 4597622622, 4512507548, 4426300630, 4338973047, 4250503946, 4160877384, 4070069055,
  3978053444, 3884811616, 3790319896, 3694553742, 3597489382, 3499094456, 3399364875, 3298245252, 3195703696, 3091706583,
  2986218107, 2879199996, 2770612384, 2660411624, 2548552188, 2434984625, 2319667362, 2202528395, 2083505768, 1962532273,
  1839534184, 1714430575, 1587132745, 1457541807, 1325551811, 1191031184, 1053838364, 913810482, 770756928, 624453750,
  474627138, 320941732, 162969904, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 353 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 223 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 64257351 64755470 1000000 tailC_130_1024 223 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 127810910367 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    127810910367 * 498119 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 353, (runPrimalTours 353 130 1024 40 (gsInitList180 353)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 353) (b := 130) (epsP := 1024) (s_sub_b := 223) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 64257351) (bp := 64755470) (p := 498119) (q := 1000000)
    (D := 1000000000) (A := 127810910367) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 353 172 44000 13 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 181) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 353 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 353 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 106656971 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 353 W14_D_FIN W14_EPS_172 (runCone 353 w14OuterCone c172_out) = 106656971 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 106656971 D24 (24013724 * 24013724) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 353 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 353 353 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 353 353 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 353, (gsSchedUQ24_180 353 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 353 w14OuterStages = (runPrimalTours 353 172 W14_EPS_172 13 (runPrimalTours 353 130 W14_EPS_PRE 40 (gsInitList180 353))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 353 w14OuterStages = (runPrimalTours 353 172 44000 13 (runPrimalTours 353 130 1024 40 (gsInitList180 353))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 13 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 353 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 353) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 353) (le_refl 353)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 353) (le_refl 353)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 106656971 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 353 W14_D_FIN W14_EPS_172
            (runCone 353 w14OuterCone (gsSchedUQ24_180 353 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 353 W14_D_FIN W14_EPS_172 (runCone 353 w14OuterCone c172_out) := hmono_n
      _ = 106656971 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((106656971 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((24013724 * 24013724 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
