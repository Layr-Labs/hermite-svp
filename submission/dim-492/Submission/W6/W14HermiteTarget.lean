import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 492` Hermite Multiplier (`gamma = 799425 / 10000 = 79.942500`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 171x5 -> 172x24` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `147012079` (`gamma_exact = 79.942000 <= 79.942500`).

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
def W14_GAMMA_NUM : Nat := 799425
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 171 5 W14_EPS_172
  , .primal 172 24 W14_EPS_172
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
[0, 1240211008, 2475370240, 3705477696, 4930533376, 6150537280, 7365489408, 8575389760, 9780238336, 10980035136,
  12174780160, 13364473408, 14549114880, 15728704576, 16903242496, 18072728640, 19237163008, 20396545600, 21550876416, 22700155456,
  23844382720, 24983558208, 26117681920, 27246753856, 28370774016, 29489742400, 30603659008, 31712523840, 32816336896, 33915098176,
  35008807680, 36097465408, 37181071360, 38259625536, 39333127936, 40401578560, 41464977408, 42523324480, 43576619776, 44624863296,
  45668055040, 46706195008, 47739283200, 48767319616, 49790304256, 50808237120, 51821118208, 52828947520, 53831725056, 54829450816,
  55822124800, 56809747008, 57792317440, 58769836096, 59742302976, 60709718080, 61672081408, 62629392960, 63581652736, 64528860736,
  65471016960, 66408121408, 67340174080, 68267174976, 69189124096, 70106021440, 71017867008, 71924660800, 72826402816, 73723093056,
  74614731520, 75501318208, 76382853120, 77259336256, 78130767616, 78997147200, 79858475008, 80714751040, 81565975296, 82412147776,
  83253268480, 84089337408, 84920354560, 85746319936, 86567233536, 87383095360, 88193905408, 88999663680, 89800370176, 90596024896,
  91386627840, 92172179008, 92952678400, 93728126016, 94498521856, 95263865920, 96024158208, 96779398720, 97529587456, 98274724416,
  99014809600, 99749843008, 100479824640, 101204754496, 101924632576, 102639458880, 103349233408, 104053956160, 104753627136, 105448246336,
  106137813760, 106822329408, 107501793280, 108176205376, 108845565696, 109509874240, 110169131008, 110823336000, 111472489216, 112116590656,
  112755640320, 113389638208, 114018584320, 114642478656, 115261321216, 115875112000, 116483851008, 117087538240, 117686173696, 118279757376,
  118868289280, 119451769408, 120030197760, 120603574336, 121171899136, 121735172160, 122293393408, 122846562880, 123394680576, 123937746496,
  124475760640, 125008723008, 125536633600, 126059492416, 126577299456, 127090054720, 127597758208, 128100409920, 128598009856, 129090558016,
  129578054400, 130060499008, 130537891840, 131010232896, 131477522176, 131939759680, 132396945408, 132849079360, 133296161536, 133738191936,
  134175170560, 134607097408, 135033972480, 135455795776, 135872567296, 136284287040, 136690955008, 137092571200, 137489135616, 137880648256,
  138267109120, 138648518208, 139024875520, 139396181056, 139762434816, 140123636800, 140479787008, 140830885440, 141176932096, 141517926976,
  141853870080, 142184761408, 142510600960, 142831388736, 143147124736, 143457808960, 143763441408, 144064022080, 144359550976, 144650028096,
  144935453440, 145215827008, 145491148800, 145761418816, 146026637056, 146286803520, 146541918208, 146791981120, 147036992256, 147276951616,
  147511859200, 147741715008, 147966519040, 148186271296, 148400971776, 148610620480, 148815217408, 149014762560, 149209255936, 149398697536,
  149583087360, 149762425408, 149936711680, 150105946176, 150270128896, 150429259840, 150583339008, 150732366400, 150876342016, 151015265856,
  151149137920, 151277958208, 151401726720, 151520443456, 151634108416, 151742721600, 151846283008, 151944792640, 152038250496, 152126656576,
  152210010880, 152288313408, 152361564160, 152429763136, 152492910336, 152551005760, 152604049408, 152652041280, 152694981376, 152732869696,
  152765706240, 152793491008, 152816224000, 152833905216, 152846534656, 152854112320, 152856638208, 152854112320, 152846534656, 152833905216,
  152816224000, 152793491008, 152765706240, 152732869696, 152694981376, 152652041280, 152604049408, 152551005760, 152492910336, 152429763136,
  152361564160, 152288313408, 152210010880, 152126656576, 152038250496, 151944792640, 151846283008, 151742721600, 151634108416, 151520443456,
  151401726720, 151277958208, 151149137920, 151015265856, 150876342016, 150732366400, 150583339008, 150429259840, 150270128896, 150105946176,
  149936711680, 149762425408, 149583087360, 149398697536, 149209255936, 149014762560, 148815217408, 148610620480, 148400971776, 148186271296,
  147966519040, 147741715008, 147511859200, 147276951616, 147036992256, 146791981120, 146541918208, 146286803520, 146026637056, 145761418816,
  145491148800, 145215827008, 144935453440, 144650028096, 144359550976, 144064022080, 143763441408, 143457808960, 143147124736, 142831388736,
  142510600960, 142184761408, 141853870080, 141517926976, 141176932096, 140830885440, 140479787008, 140123636800, 139762434816, 139396181056,
  139024875520, 138648518208, 138267109120, 137880648256, 137489135616, 137092571200, 136690955008, 136284287040, 135872567296, 135455795776,
  135033972480, 134607097408, 134175170560, 133738191936, 133296161536, 132849079360, 132396945408, 131939759680, 131477522176, 131010232896,
  130537891840, 130060499008, 129578054400, 129090558016, 128598009856, 128100409920, 127597758208, 127090054720, 126577299456, 126059492416,
  125536633600, 125008723008, 124475760640, 123937746496, 123394680576, 122846562880, 122293393408, 121735172160, 121171899136, 120603574336,
  120030197760, 119451769408, 118868289280, 118279757376, 117686173696, 117087538240, 116483851008, 115875112000, 115261321216, 114642478656,
  114018584320, 113389638208, 112755640320, 112116590656, 111472489216, 110823336000, 110169131008, 109509874240, 108845565696, 108176205376,
  107501793280, 106822329408, 106137813760, 105448246336, 104753627136, 104053956160, 103349233408, 102639458880, 101924632576, 101204754496,
  100479824640, 99749843008, 99014809600, 98274724416, 97529587456, 96779398720, 96024158208, 95263865920, 94498521856, 93728126016,
  92952678400, 92172179008, 91386627840, 90596024896, 89800370176, 88999663680, 88193905408, 87383095360, 86567233536, 85746319936,
  84920354560, 84089337408, 83253268480, 82412147776, 81565975296, 80714751040, 79858475008, 78997147200, 78130767616, 77259336256,
  76382853120, 75501318208, 74614731520, 73723093056, 72826402816, 71924660800, 71017867008, 70106021440, 69189124096, 68267174976,
  67340174080, 66408121408, 65471016960, 64528860736, 63581652736, 62629392960, 61672081408, 60709718080, 59742302976, 58769836096,
  57792317440, 56809747008, 55822124800, 54829450816, 53831725056, 52828947520, 51821118208, 50808237120, 49790304256, 48767319616,
  47739283200, 46706195008, 45668055040, 44624863296, 43576619776, 42523324480, 41464977408, 40401578560, 39333127936, 38259625536,
  37181071360, 36097465408, 35008807680, 33915098176, 32816336896, 31712523840, 30603659008, 29489742400, 28370774016, 27246753856,
  26117681920, 24983558208, 23844382720, 22700155456, 21550876416, 20396545600, 19237163008, 18072728640, 16903242496, 15728704576,
  14549114880, 13364473408, 12174780160, 10980035136, 9780238336, 8575389760, 7365489408, 6150537280, 4930533376, 3705477696,
  2475370240, 1240211008, 0]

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
[0, 177800571, 354881289, 531242138, 706883104, 881804175, 1056005338, 1229486583, 1402247900, 1574289281,
  1745610719, 1916212208, 2086093744, 2255255324, 2423696946, 2591418610, 2758420316, 2924702068, 3090263869, 3255105725,
  3419227644, 3582629633, 3745311703, 3907273866, 4068516135, 4229038525, 4388841051, 4547923732, 4706286586, 4863929634,
  5020852898, 5177056401, 5332540167, 5487304223, 5641348595, 5794673312, 5947278403, 6099163899, 6250329832, 6400776234,
  6550503138, 6699510579, 6847798593, 6995367215, 7142216482, 7288346432, 7433757103, 7578448533, 7722420762, 7865673828,
  8008207772, 8150022633, 8291118451, 8431495267, 8571153119, 8710092048, 8848312093, 8985813293, 9122595686, 9258659310,
  9394004202, 9528630399, 9662537935, 9795726845, 9928197162, 10059948917, 10190982140, 10321296859, 10450893101, 10579770891,
  10707930251, 10835371201, 10962093759, 11088097939, 11213383754, 11337951214, 11461800324, 11584931086, 11707343500, 11829037561,
  11950013260, 12070270584, 12189809514, 12308630028, 12426732099, 12544115693, 12660780772, 12776727290, 12891955197, 13006464435,
  13120254939, 13233326636, 13345679447, 13457313284, 13568228049, 13678423637, 13787899931, 13896656805, 14004694122, 14112011733,
  14218609476, 14324487177, 14429644647, 14534081683, 14637798064, 14740793551, 14843067924, 14944620982, 15045452540, 15145562429,
  15244950497, 15343616607, 15441560643, 15538782500, 15635282087, 15731059328, 15826114161, 15920446537, 16014056421, 16106943791,
  16199108637, 16290550960, 16381270775, 16471268107, 16560542991, 16649095474, 16736925613, 16824033475, 16910419135, 16996082678,
  17081024198, 17165243798, 17248741587, 17331517682, 17413572208, 17494905297, 17575517087, 17655407723, 17734577356, 17813026141,
  17890754239, 17967761816, 18044049042, 18119616092, 18194463143, 18268590377, 18341997983, 18414686164, 18486655122, 18557905063,
  18628436192, 18698248715, 18767342838, 18835718767, 18903376708, 18970316870, 19036539461, 19102044687, 19166832751, 19230903854,
  19294258194, 19356895966, 19418817360, 19480022565, 19540511763, 19600285132, 19659342846, 19717685073, 19775311975, 19832223708,
  19888420422, 19943902263, 19998669371, 20052721876, 20106059901, 20158683559, 20210592954, 20261788182, 20312269327, 20362036464,
  20411089656, 20459428954, 20507054398, 20553966016, 20600163822, 20645647817, 20690417989, 20734474313, 20777816745, 20820445228,
  20862359687, 20903560031, 20944046151, 20983817920, 21022875193, 21061217803, 21098845564, 21135758269, 21171955689, 21207437573,
  21242203645, 21276253605, 21309587127, 21342203859, 21374103421, 21405285406, 21435749375, 21465494861, 21494521363, 21522828347,
  21550415244, 21577281448, 21603426315, 21628849159, 21653549254, 21677525828, 21700778065, 21723305099, 21745106013, 21766179836,
  21786525540, 21806142035, 21825028168, 21843182717, 21860604385, 21877291798, 21893243496, 21908457929, 21922933445, 21936668283,
  21949660562, 21961908265, 21973409222, 21984161089, 21994161311, 22003412012, 22011915359, 22019673400, 22026688021, 22032961156,
  22038494700, 22043291232, 22047351970, 22050678741, 22053273334, 22055137501, 22056272957, 22056681379, 22056364408, 22055323646,
  22053560613, 22051076836, 22047873806, 22043952975, 22039315758, 22033963532, 22027897588, 22021119227, 22013629711, 22005430264,
  21996522072, 21986906232, 21976583852, 21965556002, 21953823711, 21941387969, 21928249727, 21914409895, 21899869344, 21884628850,
  21868689203, 21852051152, 21834715404, 21816682625, 21797953439, 21778529103, 21758411389, 21737600663, 21716097360, 21693901757,
  21671014085, 21647434650, 21623163593, 21598201009, 21572547679, 21546203598, 21519168714, 21491442927, 21463026089, 21433918002,
  21404118418, 21373627171, 21342443910, 21310568231, 21277999678, 21244737880, 21210782270, 21176132226, 21140787214, 21104746495,
  21068009716, 21030576166, 20992444921, 20953614995, 20914085339, 20873854839, 20832922475, 20791286996, 20748947083, 20705901345,
  20662148318, 20617686638, 20572514687, 20526630771, 20480033113, 20432720118, 20384689980, 20335940402, 20286469418, 20236274873,
  20185354343, 20133705621, 20081326055, 20028213287, 19974364402, 19919776673, 19864447172, 19808372832, 19751550488, 19693976814,
  19635648312, 19576561365, 19516712204, 19456096899, 19394711369, 19332551314, 19269612438, 19205890051, 19141379255, 19076074931,
  19009971725, 18943064031, 18875345978, 18806811407, 18737453857, 18667266536, 18596242386, 18524373850, 18451652955, 18378071273,
  18303619875, 18228289280, 18152069400, 18074949466, 17996917981, 17917962527, 17838069698, 17757224943, 17675412365, 17592614479,
  17508811842, 17423982611, 17338101876, 17251139939, 17163702354, 17075797043, 16987410627, 16898524121, 16809145468, 16719271786,
  16628993771, 16538137122, 16446782125, 16354925769, 16262565000, 16169696724, 16076317802, 15982425053, 15888015250, 15793079219,
  15697619546, 15601632864, 15505115755, 15408064753, 15310476337, 15212340746, 15113660552, 15014432073, 14914651584, 14814315277,
  14713412830, 14611946802, 14509913229, 14407308055, 14304127172, 14200366405, 14096021511, 13991088173, 13885555077, 13779424696,
  13672692493, 13565353848, 13457404061, 13348838351, 13239739624, 13130176258, 13019966914, 12909121205, 12797618852, 12685454355,
  12572637501, 12459147202, 12344977664, 12230218005, 12114767031, 11998618562, 11881766322, 11764203874, 11645924662, 11526922008,
  11407206210, 11286753106, 11165555574, 11043606298, 10920915832, 10797458497, 10673226503, 10548230557, 10422443722, 10295915191,
  10168598105, 10040464209, 9911504497, 9781709691, 9651070295, 9519597419, 9387260151, 9254048211, 9119951057, 8984957810,
  8849079781, 8712282955, 8574555477, 8435885158, 8296293740, 8155752073, 8014194774, 7871662391, 7728128452, 7583555841,
  7437970419, 7291312025, 7143616083, 6994808197, 6844909569, 6693891407, 6541732888, 6388418103, 6233922778, 6078221436,
  5921295179, 5763120373, 5603672519, 5442927891, 5280854180, 5117447348, 4952652065, 4786436503, 4618767102, 4449608129,
  4278921389, 4106667103, 3932801715, 3757279800, 3580052019, 3401076926, 3220282657, 3037607413, 2852984167, 2666339396,
  2477592411, 2286654786, 2093427961, 1897806374, 1699658931, 1498844668, 1295201481, 1088539786, 878637061, 665221646,
  447961762, 226436944, 0]

private def eVec130 : List Nat :=
[0, 9557296, 19079325, 28565800, 38016437, 47430954, 56809071, 66150513, 75455005, 84722277,
  93952060, 103144090, 112298102, 121413837, 130491039, 139529451, 148528823, 157488904, 166409450, 175290215,
  184130959, 192931444, 201691435, 210410698, 219089003, 227726123, 236321834, 244875913, 253388141, 261858302,
  270286181, 278671568, 287014254, 295314034, 303570703, 311784063, 319953914, 328080062, 336162314, 344200481,
  352194374, 360143811, 368048608, 375908587, 383723570, 391493384, 399217856, 406896819, 414530105, 422117551,
  429658995, 437154279, 444603246, 452005744, 459361620, 466670726, 473932916, 481148046, 488315976, 495436566,
  502509680, 509535184, 516512948, 523442842, 530324739, 537158515, 543944050, 550681222, 557369916, 564010017,
  570601412, 577143992, 583637649, 590082277, 596477774, 602824039, 609120973, 615368481, 621566468, 627714842,
  633813515, 639862398, 645861408, 651810460, 657709475, 663558373, 669357078, 675105517, 680803617, 686451307,
  692048521, 697595191, 703091255, 708536651, 713931319, 719275201, 724568242, 729810388, 735001587, 740141791,
  745230950, 750269020, 755255957, 760191719, 765076265, 769909559, 774691565, 779422252, 784101594, 788729566,
  793306147, 797831321, 802305075, 806727396, 811098278, 815417717, 819685711, 823902262, 828067376, 832181061,
  836243326, 840254187, 844213658, 848121761, 851978517, 855783950, 859538088, 863240962, 866892603, 870493048,
  874042333, 877540499, 880987588, 884383645, 887728718, 891022855, 894266109, 897458534, 900600185, 903691122,
  906731404, 909721094, 912660257, 915548959, 918387268, 921175255, 923912992, 926600554, 929238017, 931825457,
  934362956, 936850593, 939288453, 941676620, 944015180, 946304221, 948543833, 950734107, 952875136, 954967012,
  957009833, 959003695, 960948697, 962844937, 964692519, 966491543, 968242114, 969944337, 971598318, 973204165,
  974761986, 976271891, 977733992, 979148400, 980515230, 981834594, 983106610, 984331392, 985509059, 986639729,
  987723522, 988760558, 989750958, 990694844, 991592339, 992443568, 993248656, 994007726, 994720907, 995388326,
  996010109, 996586387, 997117287, 997602941, 998043479, 998439033, 998789734, 999095716, 999357111, 999574054,
  999746679, 999875121, 999959516, 1000000000, 999996709, 999949781, 999859353, 999725564, 999548552, 999328455,
  999065414, 998759567, 998411056, 998020021, 997586602, 997110942, 996593181, 996033461, 995431926, 994788716,
  994103976, 993377848, 992610475, 991802001, 990952571, 990062327, 989131414, 988159977, 987148160, 986096109,
  985003967, 983871880, 982699993, 981488453, 980237403, 978947148, 977617990, 976250228, 974844159, 973400077,
  971918276, 970399044, 968842671, 967249441, 965619638, 963953544, 962251438, 960513596, 958740294, 956931804,
  955088398, 953210343, 951297906, 949351352, 947370943, 945356940, 943309601, 941229182, 939115937, 936970121,
  934791982, 932581769, 930339730, 928066109, 925761149, 923425091, 921058174, 918660636, 916232712, 913774636,
  911286640, 908768955, 906221807, 903645425, 901040032, 898405853, 895743108, 893052017, 890332799, 887585669,
  884810843, 882008533, 879178951, 876322307, 873438809, 870528662, 867592074, 864629246, 861640380, 858625678,
  855585337, 852519555, 849428527, 846312448, 843171511, 840005907, 836815824, 833601453, 830362979, 827100588,
  823814464, 820504789, 817171746, 813815512, 810436267, 807034188, 803609451, 800162229, 796692696, 793201024,
  789687382, 786151939, 782594864, 779016323, 775416481, 771795501, 768153546, 764490779, 760807358, 757103442,
  753379190, 749634758, 745870300, 742085972, 738281925, 734458312, 730615283, 726752987, 722871573, 718971187,
  715051976, 711114085, 707157656, 703182834, 699189758, 695178570, 691149409, 687102413, 683037719, 678955464,
  674855783, 670738809, 666604676, 662453515, 658285458, 654100635, 649899174, 645681204, 641446851, 637196242,
  632929501, 628646753, 624348121, 620033727, 615703692, 611358137, 606997181, 602620942, 598229538, 593823086,
  589401702, 584965499, 580514593, 576049097, 571583601, 567118105, 562652609, 558187113, 553721617, 549256121,
  544790625, 540325129, 535859633, 531394137, 526928641, 522463145, 517997649, 513532153, 509066657, 504601161,
  500135664, 495670167, 491204670, 486739173, 482273676, 477808179, 473342682, 468877185, 464411688, 459946191,
  455480694, 451015197, 446549700, 442084203, 437618706, 433153209, 428687712, 424222215, 419756718, 415291221,
  410825724, 406360227, 401894730, 397429233, 392963736, 388498239, 384032742, 379567245, 375101748, 370636251,
  366170754, 361705257, 357239760, 352774263, 348308766, 343843269, 339377772, 334912275, 330446778, 325981281,
  321515784, 317050287, 312584790, 308119293, 303653796, 299188299, 294722802, 290257305, 285791808, 281326311,
  276860814, 272395317, 267929820, 263464323, 258998826, 254533329, 250067832, 245602335, 241136838, 236671341,
  232205844, 227740347, 223274850, 218809353, 214343856, 209878359, 205412862, 200947365, 196481868, 192016371,
  187550874, 183085377, 178619880, 174154383, 169688886, 165223389, 160757892, 156292395, 151826898, 147361401,
  142895904, 138430407, 133964910, 129499413, 125033916, 120568419, 116102922, 111637425, 107171928, 102706431,
  98240934, 93775437, 89309940, 84844443, 80378946, 75913449, 71447952, 66982455, 62516958, 58051461,
  53585964, 49120467, 44654970, 40189473, 35723976, 31258479, 26792982, 22327485, 17861988, 13396491,
  8930994, 4465497, 0]

private def u130 : List Nat :=
[0, 177800572, 354881290, 531242139, 706883105, 881804176, 1056005339, 1229486584, 1402247901, 1574289282,
  1745610720, 1916212209, 2086093745, 2255255325, 2423696947, 2591418611, 2758420317, 2924702069, 3090263870, 3255105726,
  3419227645, 3582629634, 3745311704, 3907273867, 4068516136, 4229038526, 4388841052, 4547923733, 4706286587, 4863929635,
  5020852899, 5177056402, 5332540168, 5487304224, 5641348596, 5794673313, 5947278404, 6099163900, 6250329833, 6400776235,
  6550503139, 6699510580, 6847798594, 6995367216, 7142216483, 7288346433, 7433757104, 7578448534, 7722420763, 7865673829,
  8008207773, 8150022634, 8291118452, 8431495268, 8571153120, 8710092049, 8848312094, 8985813294, 9122595687, 9258659311,
  9394004203, 9528630400, 9662537936, 9795726846, 9928197163, 10059948918, 10190982141, 10321296860, 10450893102, 10579770892,
  10707930252, 10835371202, 10962093760, 11088097940, 11213383755, 11337951215, 11461800325, 11584931087, 11707343501, 11829037562,
  11950013261, 12070270585, 12189809515, 12308630029, 12426732100, 12544115694, 12660780773, 12776727291, 12891955198, 13006464436,
  13120254940, 13233326637, 13345679448, 13457313285, 13568228050, 13678423638, 13787899932, 13896656806, 14004694123, 14112011734,
  14218609477, 14324487178, 14429644648, 14534081684, 14637798065, 14740793552, 14843067925, 14944620983, 15045452541, 15145562430,
  15244950498, 15343616608, 15441560644, 15538782501, 15635282088, 15731059329, 15826114162, 15920446538, 16014056422, 16106943792,
  16199108638, 16290550961, 16381270776, 16471268108, 16560542992, 16649095475, 16736925614, 16824033476, 16910419136, 16996082679,
  17081024199, 17165243799, 17248741588, 17331517683, 17413572209, 17494905298, 17575517088, 17655407724, 17734577357, 17813026142,
  17890754240, 17967761817, 18044049043, 18119616093, 18194463144, 18268590378, 18341997984, 18414686165, 18486655123, 18557905064,
  18628436193, 18698248716, 18767342839, 18835718768, 18903376709, 18970316871, 19036539462, 19102044688, 19166832752, 19230903855,
  19294258195, 19356895967, 19418817361, 19480022566, 19540511764, 19600285133, 19659342847, 19717685074, 19775311976, 19832223709,
  19888420423, 19943902264, 19998669372, 20052721877, 20106059902, 20158683560, 20210592955, 20261788183, 20312269328, 20362036465,
  20411089657, 20459428955, 20507054399, 20553966017, 20600163823, 20645647818, 20690417990, 20734474314, 20777816746, 20820445229,
  20862359688, 20903560032, 20944046152, 20983817921, 21022875194, 21061217804, 21098845565, 21135758270, 21171955690, 21207437574,
  21242203646, 21276253606, 21309587128, 21342203860, 21374103422, 21405285407, 21435749376, 21465494862, 21494521364, 21522828348,
  21550415245, 21577281449, 21603426316, 21628849160, 21653549255, 21677525829, 21700778066, 21723305100, 21745106014, 21766179837,
  21786525541, 21806142036, 21825028169, 21843182718, 21860604386, 21877291799, 21893243497, 21908457930, 21922933446, 21936668284,
  21949660563, 21961908266, 21973409223, 21984161090, 21994161312, 22003412013, 22011915360, 22019673401, 22026688022, 22032961157,
  22038494701, 22043291233, 22047351971, 22050678742, 22053273335, 22055137502, 22056272958, 22056681380, 22056364409, 22055323647,
  22053560614, 22051076837, 22047873807, 22043952976, 22039315759, 22033963533, 22027897589, 22021119228, 22013629712, 22005430265,
  21996522073, 21986906233, 21976583853, 21965556003, 21953823712, 21941387970, 21928249728, 21914409896, 21899869345, 21884628851,
  21868689204, 21852051153, 21834715405, 21816682626, 21797953440, 21778529104, 21758411390, 21737600664, 21716097361, 21693901758,
  21671014086, 21647434651, 21623163594, 21598201010, 21572547680, 21546203599, 21519168715, 21491442928, 21463026090, 21433918003,
  21404118419, 21373627172, 21342443911, 21310568232, 21277999679, 21244737881, 21210782271, 21176132227, 21140787215, 21104746496,
  21068009717, 21030576167, 20992444922, 20953614996, 20914085340, 20873854840, 20832922476, 20791286997, 20748947084, 20705901346,
  20662148319, 20617686639, 20572514688, 20526630772, 20480033114, 20432720119, 20384689981, 20335940403, 20286469419, 20236274874,
  20185354344, 20133705622, 20081326056, 20028213288, 19974364403, 19919776674, 19864447173, 19808372833, 19751550489, 19693976815,
  19635648313, 19576561366, 19516712205, 19456096900, 19394711370, 19332551315, 19269612439, 19205890052, 19141379256, 19076074932,
  19009971726, 18943064032, 18875345979, 18806811408, 18737453858, 18667266537, 18596242387, 18524373851, 18451652956, 18378071274,
  18303619876, 18228289281, 18152069401, 18074949467, 17996917982, 17917962528, 17838069699, 17757224944, 17675412366, 17592614480,
  17508811843, 17423982612, 17338101877, 17251139940, 17163702355, 17075797044, 16987410628, 16898524122, 16809145469, 16719271787,
  16628993772, 16538137123, 16446782126, 16354925770, 16262565001, 16169696725, 16076317803, 15982425054, 15888015251, 15793079220,
  15697619547, 15601632865, 15505115756, 15408064754, 15310476338, 15212340747, 15113660553, 15014432074, 14914651585, 14814315278,
  14713412831, 14611946803, 14509913230, 14407308056, 14304127173, 14200366406, 14096021512, 13991088174, 13885555078, 13779424697,
  13672692494, 13565353849, 13457404062, 13348838352, 13239739625, 13130176259, 13019966915, 12909121206, 12797618853, 12685454356,
  12572637502, 12459147203, 12344977665, 12230218006, 12114767032, 11998618563, 11881766323, 11764203875, 11645924663, 11526922009,
  11407206211, 11286753107, 11165555575, 11043606299, 10920915833, 10797458498, 10673226504, 10548230558, 10422443723, 10295915192,
  10168598106, 10040464210, 9911504498, 9781709692, 9651070296, 9519597420, 9387260152, 9254048212, 9119951058, 8984957811,
  8849079782, 8712282956, 8574555478, 8435885159, 8296293741, 8155752074, 8014194775, 7871662392, 7728128453, 7583555842,
  7437970420, 7291312026, 7143616084, 6994808198, 6844909570, 6693891408, 6541732889, 6388418104, 6233922779, 6078221437,
  5921295180, 5763120374, 5603672520, 5442927892, 5280854181, 5117447349, 4952652066, 4786436504, 4618767103, 4449608130,
  4278921390, 4106667104, 3932801716, 3757279801, 3580052020, 3401076927, 3220282658, 3037607414, 2852984168, 2666339397,
  2477592412, 2286654787, 2093427962, 1897806375, 1699658932, 1498844669, 1295201482, 1088539787, 878637062, 665221647,
  447961763, 226436945, 0]

private def c171_out : List Nat :=
[0, 149792857, 298978084, 447555638, 595525482, 742887585, 889641923, 1035788478, 1181327238, 1326258198,
  1470581359, 1614296727, 1757404313, 1899904134, 2041796211, 2183080571, 2323757245, 2463826270, 2603287685, 2742141535,
  2880387870, 3018026743, 3155058211, 3291482334, 3427299178, 3562508811, 3697111306, 3831106737, 3964495183, 4097276725,
  4229451450, 4361019444, 4491980798, 4622335603, 4752083954, 4881225948, 5009761684, 5137691262, 5265014786, 5391732360,
  5517844090, 5643350083, 5768250448, 5892545294, 6016234733, 6139318876, 6261797835, 6383671724, 6504940655, 6625604743,
  6745664101, 6865118844, 6983969084, 7102214936, 7219856512, 7336893926, 7453327289, 7569156713, 7684382307, 7799004181,
  7913022442, 8026437197, 8139248551, 8251456607, 8363061469, 8474063245, 8584462041, 8694257959, 8803451099, 8912041557,
  9020029427, 9127414799, 9234197760, 9340378395, 9445956787, 9550933012, 9655307144, 9759079252, 9862249399, 9964817644,
  10066784042, 10168148642, 10268911487, 10369072616, 10468632061, 10567589849, 10665946000, 10763700529, 10860853444, 10957404748,
  11053354438, 11148702503, 11243448924, 11337593676, 11431136724, 11524078027, 11616417534, 11708155187, 11799290917, 11889824648,
  11979756293, 12069085756, 12157812931, 12245937702, 12333459942, 12420379515, 12506696272, 12592410053, 12677520685, 12762027984,
  12845931754, 12929231783, 13011927849, 13094019714, 13175507126, 13256389819, 13336667511, 13416339905, 13495406688, 13573867529,
  13651722081, 13728969977, 13805610834, 13881644248, 13957069795, 14031887032, 14106095494, 14179694694, 14252684121, 14325063241,
  14396831493, 14467988291, 14538533022, 14608465043, 14677783682, 14746488235, 14814577966, 14882052104, 14948909841, 15015150331,
  15080772686, 15145775975, 15210159220, 15273921394, 15337061417, 15399578150, 15461470394, 15522736881, 15583376267, 15643387125,
  15702767935, 15761517069, 15819632769, 15877116482, 15933969635, 15990193638, 16045790242, 16100761348, 16155108292, 16208832393,
  16261934926, 16314417174, 16366280400, 16417525849, 16468154748, 16518168280, 16567567635, 16616353984, 16664528482, 16712092263,
  16759046417, 16805391989, 16851130059, 16896261742, 16940788026, 16984709854, 17028028259, 17070744228, 17112858758, 17154372966,
  17195287754, 17235603976, 17275322497, 17314444219, 17352969967, 17390900549, 17428236752, 17464979345, 17501129077, 17536686707,
  17571652977, 17606028577, 17639814179, 17673010465, 17705618097, 17737637781, 17769070140, 17799915682, 17830174959, 17859848502,
  17888937370, 17917441596, 17945361683, 17972698113, 17999451347, 18025621825, 18051209967, 18076216172, 18100640817, 18124484223,
  18147746725, 18170428635, 18192530245, 18214051824, 18234993619, 18255355818, 18275138624, 18294342216, 18312966750, 18331012361,
  18348479120, 18365367115, 18381676408, 18397407039, 18412559022, 18427132347, 18441126980, 18454542861, 18467379865, 18479637882,
  18491316775, 18502416381, 18512936512, 18522876952, 18532237971, 18541020237, 18549223354, 18556846985, 18563890675, 18570353941,
  18576236359, 18581537385, 18586256443, 18590393482, 18593947860, 18596918903, 18599305902, 18601108117, 18602324772, 18602955058,
  18602998230, 18602453406, 18601319668, 18599596060, 18597281693, 18594375534, 18590876510, 18586783616, 18582095697, 18576811890,
  18570931065, 18564451933, 18557373159, 18549693362, 18541411113, 18532525057, 18523033666, 18512935360, 18502228507, 18490911420,
  18478982490, 18466439917, 18453281841, 18439506344, 18425111645, 18410095802, 18394456503, 18378191686, 18361299147, 18343776477,
  18325621432, 18306831429, 18287404108, 18267336687, 18246626524, 18225270825, 18203266689, 18180611139, 18157301074, 18133333261,
  18108704376, 18083410975, 18057449492, 18030816241, 18003507371, 17975519027, 17946847053, 17917487132, 17887434776, 17856685312,
  17825233871, 17793075380, 17760204541, 17726615819, 17692303424, 17657261355, 17621483226, 17584962326, 17547691591, 17509663565,
  17470870364, 17431303631, 17390954480, 17349813456, 17307870392, 17265114351, 17221533507, 17177114991, 17131844697, 17085707002,
  17038684412, 16990757035, 16941900933, 16892658762, 16843028790, 16793009277, 16742660062, 16692008391, 16640959842, 16589512613,
  16537660615, 16485406274, 16432747730, 16379683102, 16326210491, 16272323588, 16218024845, 16163312302, 16108183976, 16052637866,
  15996667427, 15940266028, 15883440713, 15826198608, 15768519101, 15710395335, 15651843856, 15592857773, 15533439624, 15473611100,
  15413336425, 15352608455, 15291429682, 15229807533, 15167729803, 15105194062, 15042197842, 14978738665, 14914814011, 14850426434,
  14785573386, 14720247113, 14654444959, 14588169512, 14521418083, 14454198593, 14386497659, 14318296295, 14249602439, 14180413208,
  14110819294, 14040646394, 13969974792, 13898801472, 13827123378, 13754937413, 13682240435, 13609029259, 13535300656, 13461045447,
  13386266217, 13310959593, 13235122156, 13158750434, 13081840904, 13004383801, 12926381693, 12847830895, 12768727678, 12689068230,
  12608842224, 12528052216, 12446694238, 12364764229, 12282258077, 12199171602, 12115500557, 12031240621, 11946380474, 11860922586,
  11774862412, 11688195330, 11600916634, 11513021537, 11424592940, 11335699216, 11246159020, 11155981960, 11065147750, 10973650884,
  10881501143, 10788677433, 10695173954, 10601079816, 10506293820, 10410809778, 10314621407, 10217722262, 10120105780, 10021765275,
  9922711038, 9822918897, 9722381723, 9621092191, 9519060847, 9416262002, 9312687856, 9208349107, 9103218808, 8997346142,
  8890684238, 8783204831, 8674898903, 8565757165, 8455770109, 8344948832, 8233262409, 8120700546, 8007252689, 7892907942,
  7777677602, 7661527639, 7544446181, 7426421023, 7307473889, 7187575610, 7066660785, 6944769942, 6821876588, 6697943586,
  6572996773, 6446975964, 6319916559, 6191744137, 6062479870, 5932094939, 5800568489, 5667884579, 5534018901, 5398945942,
  5262646766, 5125097698, 4986274195, 4846152487, 4704700213, 4561913284, 4417736312, 4272137407, 4125082945, 3976537120,
  3826461660, 3674816700, 3521558592, 3366641808, 3210016896, 3051642284, 2891445969, 2729365993, 2565335150, 2399279712,
  2231118755, 2060763577, 1888115291, 1713067946, 1535489971, 1355239803, 1172154572, 986043670, 796683143, 603799183,
  407056429, 206027253, 0]

private def c172_m0 : List Nat :=
[0, 147012560, 293430859, 439254913, 584484746, 729120385, 873161864, 1016609221, 1159462500, 1301721748,
  1443387017, 1584458364, 1724935850, 1864819538, 2004109497, 2142805799, 2280908518, 2418417734, 2555333529, 2691655988,
  2827385200, 2962521256, 3097064250, 3231014279, 3364371444, 3497135846, 3629307590, 3760886782, 3891873533, 4022267954,
  4152070157, 4281280257, 4409898369, 4537924611, 4665359101, 4792201959, 4918453307, 5044113266, 5169181959, 5293659509,
  5417546041, 5540841679, 5663546547, 5785660771, 5907184476, 6028117786, 6148460827, 6268213723, 6387376598, 6505949575,
  6623932776, 6741326324, 6858130339, 6974344941, 7089970249, 7205006379, 7319453447, 7433311567, 7546580851, 7659261409,
  7771353349, 7882856777, 7993771800, 8104098527, 8213837064, 8322987514, 8431549977, 8539524550, 8646911325, 8753710391,
  8859921832, 8965545732, 9070582170, 9175031221, 9278892954, 9382167434, 9484854721, 9586954868, 9688467925, 9789393936,
  9889732938, 9989484963, 10088650037, 10187228179, 10285219403, 10382623716, 10479441118, 10575671603, 10671315160, 10766371769,
  10860841402, 10954724023, 11048019589, 11140728047, 11232849337, 11324383390, 11415330126, 11505689457, 11595461285, 11684645503,
  11773241992, 11861250624, 11948671260, 12035503751, 12121747936, 12207403641, 12292470680, 12376948856, 12460837958, 12544137762,
  12626848032, 12708968515, 12790498946, 12871439044, 12951788512, 13031547039, 13110714297, 13189289941, 13267273608, 13344664917,
  13421463469, 13497668846, 13573280609, 13648298299, 13722721436, 13796549518, 13869782019, 13942418389, 14014458052, 14085900408,
  14156744827, 14226990653, 14296637198, 14365683744, 14434129539, 14501973799, 14569215700, 14635854383, 14701888945, 14767318442,
  14832141882, 14896358226, 14959966380, 15022965195, 15085353458, 15147129890, 15208293136, 15268841760, 15328774233, 15388088918,
  15446784050, 15504860997, 15562321108, 15619165715, 15675396132, 15731014012, 15786021159, 15840418815, 15894208207, 15947390517,
  15999966936, 16051938636, 16103306773, 16154072483, 16204236860, 16253801006, 16302766005, 16351132923, 16398902808, 16446076664,
  16492655451, 16538640164, 16584031833, 16628831364, 16673039616, 16716657540, 16759686042, 16802126037, 16843978560, 16885244433,
  16925924431, 16966019339, 17005529981, 17044457106, 17082801443, 17120563703, 17157744579, 17194344745, 17230364886, 17265805667,
  17300667706, 17334951600, 17368657960, 17401787375, 17434340479, 17466317823, 17497719846, 17528547028, 17558799832, 17588479245,
  17617585233, 17646118232, 17674078655, 17701466897, 17728283332, 17754528313, 17780202174, 17805305226, 17829837726, 17853799945,
  17877192132, 17900014515, 17922267301, 17943950674, 17965064762, 17985609705, 18005585623, 18024992612, 18043830746, 18062100038,
  18079800517, 18096932187, 18113495030, 18129489003, 18144914039, 18159770048, 18174056914, 18187774456, 18200922510, 18213500884,
  18225509362, 18236947702, 18247815634, 18258113374, 18267841532, 18276999661, 18285587372, 18293604161, 18301049495, 18307922900,
  18314223784, 18319951522, 18325106013, 18329686567, 18333692463, 18337122947, 18339977232, 18342254497, 18343953887, 18345074613,
  18345615749, 18345576333, 18344955366, 18343751916, 18341964908, 18339593227, 18336635827, 18333091511, 18328959375, 18324238249,
  18318926803, 18313023665, 18306527415, 18299436587, 18291749787, 18283465451, 18274581963, 18265097655, 18255010806, 18244319770,
  18233022713, 18221117743, 18208602908, 18195476393, 18181736225, 18167380061, 18152405808, 18136811231, 18120593892, 18103751517,
  18086281497, 18068181442, 18049448544, 18030080134, 18010073392, 17989425392, 17968133133, 17946193490, 17923603208, 17900358940,
  17876457222, 17851894466, 17826666969, 17800770859, 17774202263, 17746957010, 17719030767, 17690419031, 17661117116, 17631120142,
  17600423025, 17569020457, 17536906895, 17504076543, 17470523395, 17436241062, 17401222832, 17365461641, 17328950038, 17291680145,
  17253643613, 17214831567, 17175234568, 17134842466, 17093644348, 17051628418, 17008781839, 16965090547, 16920538969, 16875109671,
  16828782835, 16781534621, 16733902042, 16685883394, 16637476945, 16588680955, 16539555263, 16490127114, 16440302088, 16390078382,
  16339449907, 16288419089, 16236984068, 16185142963, 16132893875, 16080230495, 16027155275, 15973666255, 15919761452, 15865438865,
  15810691949, 15755514073, 15699912281, 15643893699, 15587437715, 15530537471, 15473209515, 15415446954, 15357252328, 15298647327,
  15239596175, 15180091728, 15120136477, 15059737851, 14998883644, 14937571426, 14875798728, 14813563073, 14750861942, 14687697888,
  14624068363, 14559965613, 14495386982, 14430335058, 14364807152, 14298811185, 14232333774, 14165355933, 14097885600, 14029919892,
  13961549501, 13892600124, 13823152044, 13753202247, 13682747676, 13611785234, 13540311779, 13468324126, 13395819046, 13322787360,
  13249231652, 13175148551, 13100534637, 13025386438, 12949700431, 12873466851, 12796688266, 12719360991, 12641481297, 12563045372,
  12484042889, 12404476404, 12324341948, 12243635462, 12162352833, 12080489881, 11998042359, 11915005946, 11831369322, 11747134956,
  11662298305, 11576854745, 11490799571, 11404127997, 11316922923, 11229252722, 11140936049, 11051982511, 10962371824, 10872098481,
  10781172263, 10689572076, 10597292120, 10504421505, 10410859032, 10316598513, 10221633665, 10125958043, 10029565084, 9932448102,
  9834617388, 9736048770, 9636735119, 9536669110, 9435861289, 9334285966, 9231935343, 9128820117, 9024913341, 8920264198,
  8814825817, 8708569933, 8601487528, 8493569313, 8384805780, 8275208026, 8164745126, 8053406786, 7941182452, 7828061228,
  7714054411, 7599127971, 7483270036, 7366468401, 7248744790, 7130070034, 7010378732, 6889711412, 6768041580, 6645332101,
  6521608810, 6396811524, 6270975642, 6144026742, 6015985998, 5886824589, 5756521662, 5625061275, 5492419120, 5358569684,
  5223494031, 5087168486, 4949568506, 4810670321, 4670441570, 4528878164, 4385924715, 4241549333, 4095718394, 3948396092,
  3799544155, 3649122718, 3497088133, 3343394872, 3187993483, 3030842394, 2871869602, 2711013149, 2548205829, 2383373914,
  2216436480, 2047304824, 1875880061, 1702056239, 1525701787, 1346675142, 1164813434, 979926055, 791789051, 600128614,
  404609383, 204803730, 0]

private def c172_out : List Nat :=
[0, 147012080, 293429901, 439253480, 584482840, 729118009, 873159020, 1016605911, 1159458727, 1301717514,
  1443382325, 1584453217, 1724930249, 1864813487, 2004102998, 2142798854, 2280901130, 2418409906, 2555325263, 2691647287,
  2827376066, 2962511691, 3097054257, 3231003861, 3364360603, 3497124585, 3629295911, 3760874688, 3891861027, 4022255038,
  4152056834, 4281266529, 4409884239, 4537910082, 4665344176, 4792186641, 4918437598, 5044097168, 5169165475, 5293642642,
  5417528793, 5540824052, 5663528545, 5785642396, 5907165731, 6028098674, 6148441350, 6268193884, 6387356399, 6505929019,
  6623911866, 6741305062, 6858108728, 6974322984, 7089947948, 7204983738, 7319430469, 7433288254, 7546557206, 7659237434,
  7771329047, 7882832151, 7993746852, 8104073260, 8213811480, 8322961617, 8431523769, 8539498033, 8646884502, 8753683265,
  8859894406, 8965518009, 9070554153, 9175002912, 9278864356, 9382138550, 9484825553, 9586925419, 9688438198, 9789363933,
  9889702662, 9989454417, 10088619223, 10187197101, 10285188063, 10382592117, 10479409262, 10575639494, 10671282800, 10766339160,
  10860808547, 10954690925, 11047986250, 11140694471, 11232815526, 11324349346, 11415295852, 11505654956, 11595426560, 11684610556,
  11773206826, 11861215242, 11948635665, 12035467945, 12121711921, 12207367420, 12292434257, 12376912233, 12460801138, 12544100748,
  12626810825, 12708931118, 12790461362, 12871401275, 12951750562, 13031508910, 13110675992, 13189251462, 13267234958, 13344626099,
  13421424485, 13497629698, 13573241300, 13648258832, 13722681814, 13796509743, 13869742094, 13942378316, 14014417834, 14085860047,
  14156704326, 14226950014, 14296596424, 14365642837, 14434088503, 14501932636, 14569174413, 14635812974, 14701847417, 14767276797,
  14832100123, 14896316355, 14959924400, 15022923108, 15085311267, 15147087597, 15208250744, 15268799272, 15328731651, 15388046244,
  15446741287, 15504818148, 15562278175, 15619122701, 15675353039, 15730970842, 15785977914, 15840375498, 15894164820, 15947347063,
  15999923417, 16051895055, 16103263131, 16154028783, 16204193105, 16253757198, 16302722146, 16351089015, 16398858853, 16446032665,
  16492611410, 16538596083, 16583987715, 16628787211, 16672995430, 16716613323, 16759641796, 16802081764, 16843934262, 16885200112,
  16925880089, 16965974979, 17005485605, 17044412716, 17082757041, 17120519292, 17157700160, 17194300320, 17230320457, 17265761236,
  17300623275, 17334907171, 17368613535, 17401742956, 17434296068, 17466273422, 17497675456, 17528502652, 17558755472, 17588434902,
  17617540910, 17646073930, 17674034376, 17701422643, 17728239105, 17754484115, 17780158006, 17805261090, 17829793624, 17853755878,
  17877148102, 17899970524, 17922223351, 17943906767, 17965020899, 17985565889, 18005541855, 18024948894, 18043787079, 18062056424,
  18079756957, 18096888683, 18113451583, 18129445615, 18144870712, 18159726783, 18174013713, 18187731321, 18200879442, 18213457885,
  18225466434, 18236904846, 18247772852, 18258070667, 18267798901, 18276957108, 18285544899, 18293561770, 18301007187, 18307880677,
  18314181646, 18319909472, 18325064052, 18329644697, 18333650685, 18337081262, 18339935641, 18342213002, 18343912490, 18345033315,
  18345574551, 18345535237, 18344914373, 18343711028, 18341924126, 18339552552, 18336595260, 18333051054, 18328919029, 18324198015,
  18318886683, 18312983660, 18306487526, 18299396815, 18291710134, 18283425918, 18274542551, 18265058366, 18254971641, 18244280730,
  18232983800, 18221078958, 18208564252, 18195437867, 18181697830, 18167341798, 18152367679, 18136773237, 18120556034, 18103713797,
  18086243915, 18068143999, 18049411241, 18030042973, 18010036374, 17989388518, 17968096404, 17946156907, 17923566772, 17900322653,
  17876421085, 17851858480, 17826631135, 17800735178, 17774166737, 17746921640, 17718995554, 17690383975, 17661082219, 17631085405,
  17600388449, 17568986042, 17536872643, 17504042455, 17470489472, 17436207305, 17401189242, 17365428219, 17328916785, 17291647061,
  17253610699, 17214798824, 17175201997, 17134810069, 17093612126, 17051596371, 17008749969, 16965058855, 16920507455, 16875078336,
  16828751680, 16781503647, 16733871249, 16685852782, 16637446514, 16588650705, 16539525194, 16490097227, 16440272382, 16390048857,
  16339420564, 16288389927, 16236955087, 16185114163, 16132865256, 16080202057, 16027127018, 15973638179, 15919733557, 15865411151,
  15810664416, 15755486721, 15699885110, 15643866709, 15587410906, 15530510844, 15473183069, 15415420690, 15357226245, 15298621425,
  15239570454, 15180066188, 15120111119, 15059712674, 14998858648, 14937546611, 14875774095, 14813538622, 14750837672, 14687673799,
  14624044455, 14559941886, 14495363436, 14430311693, 14364783968, 14298788182, 14232310952, 14165333292, 14097863140, 14029897613,
  13961527403, 13892578207, 13823130309, 13753180693, 13682726303, 13611764042, 13540290768, 13468303296, 13395798397, 13322766892,
  13249211366, 13175128446, 13100514713, 13025366695, 12949680869, 12873447470, 12796669066, 12719341972, 12641462459, 12563026715,
  12484024413, 12404458109, 12324323835, 12243617530, 12162335082, 12080472311, 11998024970, 11914988738, 11831352295, 11747118111,
  11662281642, 11576838264, 11490783272, 11404111879, 11316906986, 11229236966, 11140920474, 11051967118, 10962356612, 10872083450,
  10781157413, 10689557407, 10597277632, 10504407198, 10410844906, 10316584568, 10221619901, 10125944460, 10029551682, 9932434881,
  9834604348, 9736035911, 9636722441, 9536656613, 9435848973, 9334273832, 9231923390, 9128808345, 9024901750, 8920252788,
  8814814588, 8708558885, 8601476661, 8493558627, 8384795275, 8275197702, 8164734983, 8053396825, 7941172672, 7828051629,
  7714044993, 7599118734, 7483260980, 7366459526, 7248736096, 7130061521, 7010370400, 6889703261, 6768033611, 6645324313,
  6521601204, 6396804099, 6270968398, 6144019680, 6015979117, 5886817890, 5756515144, 5625054938, 5492412964, 5358563709,
  5223488237, 5087162873, 4949563074, 4810665070, 4670436500, 4528873275, 4385920007, 4241544806, 4095714048, 3948391927,
  3799540171, 3649118915, 3497084511, 3343391431, 3187990223, 3030839316, 2871866705, 2711010433, 2548203294, 2383371560,
  2216434307, 2047302833, 1875878251, 1702054610, 1525700339, 1346673875, 1164812348, 979925150, 791788327, 600128071,
  404609021, 204803549, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 492 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 362 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 90752661 91456170 1000000 tailC_130_1024 362 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 227023792425 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    227023792425 * 703509 ^ 80 ≤ 1 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 492, (runPrimalTours 492 130 1024 80 (gsInitList180 492)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 492) (b := 130) (epsP := 1024) (s_sub_b := 362) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 90752661) (bp := 91456170) (p := 703509) (q := 1000000)
    (D := 1000000000) (A := 227023792425) (B := 1) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c171_all : runPrimalTours 492 171 44000 5 u130 = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 321) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 492 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 320) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 492 172 44000 10 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 320) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 492 172 44000 24 c171_out = c172_out := by
  have ha0 : runPrimalTours 492 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 492 172 44000 24 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 492 172 44000 t c171_out) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 492 172 44000 14 10 c171_out).trans
        ((congrArg (runPrimalTours 492 172 44000 10) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 492 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 492 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 147012079 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 492 W14_D_FIN W14_EPS_172 (runCone 492 w14OuterCone c172_out) = 147012079 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 147012079 D24 (799425 * 799425) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 492 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 492 492 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 492 492 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 492, (gsSchedUQ24_180 492 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 492 w14OuterStages = (runPrimalTours 492 172 W14_EPS_172 24 (runPrimalTours 492 171 W14_EPS_172 5 (runPrimalTours 492 130 W14_EPS_PRE 80 (gsInitList180 492)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 492 w14OuterStages = (runPrimalTours 492 172 44000 24 (runPrimalTours 492 171 44000 5 (runPrimalTours 492 130 1024 80 (gsInitList180 492)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 492, (runPrimalTours 492 171 44000 5 (runPrimalTours 492 130 1024 80 (gsInitList180 492))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 492 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 492) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 492) (le_refl 492)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 492) (le_refl 492)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 147012079 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 492 W14_D_FIN W14_EPS_172
            (runCone 492 w14OuterCone (gsSchedUQ24_180 492 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 492 W14_D_FIN W14_EPS_172 (runCone 492 w14OuterCone c172_out) := hmono_n
      _ = 147012079 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((147012079 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((799425 * 799425 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
