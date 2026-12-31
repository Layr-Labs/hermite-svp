import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 506` Hermite Multiplier (`gamma = 904058 / 10000 = 90.405800`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 171x5 -> 172x24` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `151139499` (`gamma_exact = 90.405768 <= 90.405800`).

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
def W14_GAMMA_NUM : Nat := 904058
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
[0, 1275573440, 2546095104, 3811564992, 5071983104, 6327349440, 7577664000, 8822926784, 10063137792, 11298297024,
  12528404480, 13753460160, 14973464064, 16188416192, 17398316544, 18603165120, 19802961920, 20997706944, 22187400192, 23372041664,
  24551631360, 25726169280, 26895655424, 28060089792, 29219472384, 30373803200, 31523082240, 32667309504, 33806484992, 34940608704,
  36069680640, 37193700800, 38312669184, 39426585792, 40535450624, 41639263680, 42738024960, 43831734464, 44920392192, 46003998144,
  47082552320, 48156054720, 49224505344, 50287904192, 51346251264, 52399546560, 53447790080, 54490981824, 55529121792, 56562209984,
  57590246400, 58613231040, 59631163904, 60644044992, 61651874304, 62654651840, 63652377600, 64645051584, 65632673792, 66615244224,
  67592762880, 68565229760, 69532644864, 70495008192, 71452319744, 72404579520, 73351787520, 74293943744, 75231048192, 76163100864,
  77090101760, 78012050880, 78928948224, 79840793792, 80747587584, 81649329600, 82546019840, 83437658304, 84324244992, 85205779904,
  86082263040, 86953694400, 87820073984, 88681401792, 89537677824, 90388902080, 91235074560, 92076195264, 92912264192, 93743281344,
  94569246720, 95390160320, 96206022144, 97016832192, 97822590464, 98623296960, 99418951680, 100209554624, 100995105792, 101775605184,
  102551052800, 103321448640, 104086792704, 104847084992, 105602325504, 106352514240, 107097651200, 107837736384, 108572769792, 109302751424,
  110027681280, 110747559360, 111462385664, 112172160192, 112876882944, 113576553920, 114271173120, 114960740544, 115645256192, 116324720064,
  116999132160, 117668492480, 118332801024, 118992057792, 119646262784, 120295416000, 120939517440, 121578567104, 122212564992, 122841511104,
  123465405440, 124084248000, 124698038784, 125306777792, 125910465024, 126509100480, 127102684160, 127691216064, 128274696192, 128853124544,
  129426501120, 129994825920, 130558098944, 131116320192, 131669489664, 132217607360, 132760673280, 133298687424, 133831649792, 134359560384,
  134882419200, 135400226240, 135912981504, 136420684992, 136923336704, 137420936640, 137913484800, 138400981184, 138883425792, 139360818624,
  139833159680, 140300448960, 140762686464, 141219872192, 141672006144, 142119088320, 142561118720, 142998097344, 143430024192, 143856899264,
  144278722560, 144695494080, 145107213824, 145513881792, 145915497984, 146312062400, 146703575040, 147090035904, 147471444992, 147847802304,
  148219107840, 148585361600, 148946563584, 149302713792, 149653812224, 149999858880, 150340853760, 150676796864, 151007688192, 151333527744,
  151654315520, 151970051520, 152280735744, 152586368192, 152886948864, 153182477760, 153472954880, 153758380224, 154038753792, 154314075584,
  154584345600, 154849563840, 155109730304, 155364844992, 155614907904, 155859919040, 156099878400, 156334785984, 156564641792, 156789445824,
  157009198080, 157223898560, 157433547264, 157638144192, 157837689344, 158032182720, 158221624320, 158406014144, 158585352192, 158759638464,
  158928872960, 159093055680, 159252186624, 159406265792, 159555293184, 159699268800, 159838192640, 159972064704, 160100884992, 160224653504,
  160343370240, 160457035200, 160565648384, 160669209792, 160767719424, 160861177280, 160949583360, 161032937664, 161111240192, 161184490944,
  161252689920, 161315837120, 161373932544, 161426976192, 161474968064, 161517908160, 161555796480, 161588633024, 161616417792, 161639150784,
  161656832000, 161669461440, 161677039104, 161679564992, 161677039104, 161669461440, 161656832000, 161639150784, 161616417792, 161588633024,
  161555796480, 161517908160, 161474968064, 161426976192, 161373932544, 161315837120, 161252689920, 161184490944, 161111240192, 161032937664,
  160949583360, 160861177280, 160767719424, 160669209792, 160565648384, 160457035200, 160343370240, 160224653504, 160100884992, 159972064704,
  159838192640, 159699268800, 159555293184, 159406265792, 159252186624, 159093055680, 158928872960, 158759638464, 158585352192, 158406014144,
  158221624320, 158032182720, 157837689344, 157638144192, 157433547264, 157223898560, 157009198080, 156789445824, 156564641792, 156334785984,
  156099878400, 155859919040, 155614907904, 155364844992, 155109730304, 154849563840, 154584345600, 154314075584, 154038753792, 153758380224,
  153472954880, 153182477760, 152886948864, 152586368192, 152280735744, 151970051520, 151654315520, 151333527744, 151007688192, 150676796864,
  150340853760, 149999858880, 149653812224, 149302713792, 148946563584, 148585361600, 148219107840, 147847802304, 147471444992, 147090035904,
  146703575040, 146312062400, 145915497984, 145513881792, 145107213824, 144695494080, 144278722560, 143856899264, 143430024192, 142998097344,
  142561118720, 142119088320, 141672006144, 141219872192, 140762686464, 140300448960, 139833159680, 139360818624, 138883425792, 138400981184,
  137913484800, 137420936640, 136923336704, 136420684992, 135912981504, 135400226240, 134882419200, 134359560384, 133831649792, 133298687424,
  132760673280, 132217607360, 131669489664, 131116320192, 130558098944, 129994825920, 129426501120, 128853124544, 128274696192, 127691216064,
  127102684160, 126509100480, 125910465024, 125306777792, 124698038784, 124084248000, 123465405440, 122841511104, 122212564992, 121578567104,
  120939517440, 120295416000, 119646262784, 118992057792, 118332801024, 117668492480, 116999132160, 116324720064, 115645256192, 114960740544,
  114271173120, 113576553920, 112876882944, 112172160192, 111462385664, 110747559360, 110027681280, 109302751424, 108572769792, 107837736384,
  107097651200, 106352514240, 105602325504, 104847084992, 104086792704, 103321448640, 102551052800, 101775605184, 100995105792, 100209554624,
  99418951680, 98623296960, 97822590464, 97016832192, 96206022144, 95390160320, 94569246720, 93743281344, 92912264192, 92076195264,
  91235074560, 90388902080, 89537677824, 88681401792, 87820073984, 86953694400, 86082263040, 85205779904, 84324244992, 83437658304,
  82546019840, 81649329600, 80747587584, 79840793792, 78928948224, 78012050880, 77090101760, 76163100864, 75231048192, 74293943744,
  73351787520, 72404579520, 71452319744, 70495008192, 69532644864, 68565229760, 67592762880, 66615244224, 65632673792, 64645051584,
  63652377600, 62654651840, 61651874304, 60644044992, 59631163904, 58613231040, 57590246400, 56562209984, 55529121792, 54490981824,
  53447790080, 52399546560, 51346251264, 50287904192, 49224505344, 48156054720, 47082552320, 46003998144, 44920392192, 43831734464,
  42738024960, 41639263680, 40535450624, 39426585792, 38312669184, 37193700800, 36069680640, 34940608704, 33806484992, 32667309504,
  31523082240, 30373803200, 29219472384, 28060089792, 26895655424, 25726169280, 24551631360, 23372041664, 22187400192, 20997706944,
  19802961920, 18603165120, 17398316544, 16188416192, 14973464064, 13753460160, 12528404480, 11298297024, 10063137792, 8822926784,
  7577664000, 6327349440, 5071983104, 3811564992, 2546095104, 1275573440, 0]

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
[0, 182807772, 364895974, 546264583, 726913577, 906842933, 1086052629, 1264542644, 1442312955, 1619363542,
  1795694384, 1971305461, 2146196754, 2320368244, 2493819913, 2666551745, 2838563723, 3009855832, 3180428059, 3350280390,
  3519412813, 3687825318, 3855517895, 4022490536, 4188743234, 4354275984, 4519088780, 4683181620, 4846554502, 5009207426,
  5171140393, 5332353405, 5492846467, 5652619584, 5811672763, 5970006013, 6127619344, 6284512767, 6440686296, 6596139946,
  6750873733, 6904887674, 7058181788, 7210756096, 7362610620, 7513745383, 7664160410, 7813855726, 7962831359, 8111087337,
  8258623689, 8405440446, 8551537639, 8696915301, 8841573465, 8985512167, 9128731441, 9271231323, 9413011850, 9554073060,
  9694414991, 9834037681, 9972941170, 10111125497, 10248590701, 10385336823, 10521363902, 10656671978, 10791261091, 10925131280,
  11058282585, 11190715045, 11322428698, 11453423582, 11583699735, 11713257192, 11842095988, 11970216158, 12097617735, 12224300750,
  12350265233, 12475511213, 12600038715, 12723847765, 12846938385, 12969310595, 13090964413, 13211899854, 13332116930, 13451615650,
  13570396020, 13688458043, 13805801718, 13922427039, 14038333998, 14153522582, 14267992773, 14381744548, 14494777879, 14607092733,
  14718689072, 14829566851, 14939726018, 15049166516, 15157888280, 15265891238, 15373175310, 15479740407, 15585586433, 15690713281,
  15795120835, 15898808969, 16001777546, 16104026417, 16205555421, 16306364383, 16406453114, 16505821410, 16604469051, 16702395798,
  16799601432, 16896085750, 16991848568, 17086889717, 17181209045, 17274806415, 17367681711, 17459834828, 17551265675, 17641974176,
  17731960269, 17821223905, 17909765049, 17997583679, 18084679785, 18171053369, 18256704444, 18341633036, 18425839180, 18509322924,
  18592084324, 18674123446, 18755440367, 18836035171, 18915907952, 18995058812, 19073487861, 19151195216, 19228181002, 19304445351,
  19379988402, 19454810299, 19528911192, 19602291237, 19674950596, 19746889434, 19818107921, 19888606231, 19958384542, 20027443036,
  20095781902, 20163401343, 20230301562, 20296482763, 20361945152, 20426688935, 20490714318, 20554021508, 20616610709, 20678482131,
  20739635982, 20800072468, 20859791792, 20918794156, 20977079756, 21034648788, 21091501443, 21147637908, 21203058366, 21257762995,
  21311751969, 21365025456, 21417583618, 21469426612, 21520554587, 21570967689, 21620666057, 21669649822, 21717919107, 21765474025,
  21812314680, 21858441168, 21903853574, 21948551972, 21992536424, 22035806982, 22078363687, 22120206566, 22161335633, 22201750888,
  22241452320, 22280439904, 22318713596, 22356273339, 22393119059, 22429250663, 22464668044, 22499371073, 22533359606, 22566633476,
  22599192497, 22631036463, 22662165144, 22692578288, 22722275620, 22751256840, 22779521622, 22807069614, 22833900437, 22860013682,
  22885408911, 22910085657, 22934043419, 22957281664, 22979799822, 23001597287, 23022673414, 23043027518, 23062658873, 23081566708,
  23099750205, 23117208499, 23133940673, 23149945757, 23165222721, 23179770477, 23193587871, 23206673680, 23219026608, 23230645281,
  23241528240, 23251673933, 23261080709, 23269746808, 23277670347, 23284849310, 23291281527, 23296964655, 23301896138, 23306078099,
  23309512706, 23312202007, 23314147889, 23315352284, 23315817088, 23315544880, 23314536879, 23312794910, 23310320763, 23307116191,
  23303182907, 23298522590, 23293136879, 23287027377, 23280195604, 23272643087, 23264371317, 23255381747, 23245675791, 23235254826,
  23224120142, 23212273041, 23199714785, 23186446599, 23172469668, 23157785089, 23142393970, 23126297380, 23109496349, 23091991867,
  23073784885, 23054876313, 23035267022, 23014957789, 22993949403, 22972242612, 22949838124, 22926736605, 22902938679, 22878445603,
  22853259150, 22827379684, 22800807641, 22773543298, 22745586887, 22716938713, 22687598917, 22657567594, 22626845524, 22595432703,
  22563329079, 22530534552, 22497048974, 22462872147, 22428003823, 22392443836, 22356191835, 22319247416, 22281610124, 22243279586,
  22204255236, 22164536453, 22124122701, 22083013243, 22041207725, 21998705435, 21955505450, 21911606785, 21867008390, 21821709151,
  21775708047, 21729003829, 21681595176, 21633480698, 21584658932, 21535128512, 21484887822, 21433935166, 21382268768, 21329887034,
  21276788156, 21222969838, 21168430114, 21113166829, 21057177559, 21000460097, 20943011792, 20884830284, 20825912660, 20766256191,
  20705857950, 20644714870, 20582823787, 20520181373, 20456784131, 20392628445, 20327710544, 20262026500, 20195572230, 20128343436,
  20060335820, 19991544693, 19921965157, 19851592094, 19780420149, 19708443715, 19635656923, 19562053613, 19487627323, 19412371262,
  19336278372, 19259341097, 19181551462, 19102901040, 19023380902, 18942981567, 18861692947, 18779504274, 18696404050, 18612379857,
  18527418288, 18441504793, 18354623476, 18266756850, 18177885474, 18087987504, 17997038029, 17905007352, 17812501027, 17719526976,
  17626071820, 17532116575, 17437669182, 17342726760, 17247380005, 17151454616, 17055030880, 16958105784, 16860676276, 16762739260,
  16664291599, 16565330110, 16465851568, 16365846797, 16265318385, 16164262963, 16062677115, 15960557373, 15857900218, 15754695887,
  15650946953, 15546649735, 15441800507, 15336395460, 15230424273, 15123889505, 15016787192, 14909113279, 14800863657, 14692034150,
  14582620516, 14472618438, 14362016603, 14250817483, 14139016540, 14026609155, 13913590628, 13799956178, 13685788711, 13571156605,
  13455878522, 13339964074, 13223392982, 13106159745, 12988274151, 12869715112, 12750476835, 12630648436, 12510128723, 12388911515,
  12266990536, 12144359348, 12021011396, 11896940003, 11772155466, 11646633622, 11520367350, 11393349334, 11265590129, 11137064054,
  11007763320, 10877698635, 10746843061, 10615245791, 10482859966, 10349657330, 10215628878, 10080765332, 9945057196, 9808515580,
  9671109573, 9532828893, 9393663000, 9253601013, 9112654244, 8970788679, 8827992461, 8684253402, 8539593244, 8393982837,
  8247356798, 8099755675, 7951152996, 7801511646, 7650857484, 7499130350, 7346365668, 7192489043, 7037521675, 6881434774,
  6724207516, 6565823991, 6406259926, 6245489844, 6083494847, 5920251301, 5755734707, 5589921340, 5422778889, 5254303318,
  5084439296, 4913154994, 4740416854, 4566189142, 4390433663, 4213110637, 4034176509, 3853585854, 3671289333, 3487245500,
  3301382491, 3113638508, 2923946522, 2732233011, 2538417286, 2342410922, 2144115357, 1943425031, 1740208849, 1534325846,
  1325613920, 1113883485, 898912020, 680427865, 458099242, 231505684, 0]

private def eVec130 : List Nat :=
[0, 9196091, 18360172, 27491974, 36591231, 45657681, 54691064, 63691119, 72657591, 81590227,
  90488774, 99352984, 108182609, 116977405, 125737130, 134461543, 143150408, 151803489, 160420554, 169001371,
  177545714, 186053356, 194524075, 202957648, 211353859, 219712490, 228033328, 236316162, 244560783, 252766983,
  260934560, 269063311, 277153037, 285203540, 293214626, 301186104, 309117782, 317009473, 324860992, 332672157,
  340442786, 348172703, 355861730, 363509695, 371116427, 378681756, 386205517, 393687546, 401127680, 408525760,
  415881630, 423195135, 430466121, 437694439, 444879942, 452022482, 459121918, 466178107, 473190912, 480160195,
  487085822, 493967662, 500805584, 507599460, 514349166, 521054578, 527715574, 534332037, 540903850, 547430897,
  553913068, 560350251, 566742338, 573089224, 579390804, 585646978, 591857646, 598022709, 604142074, 610215645,
  616243333, 622225048, 628160703, 634050212, 639893493, 645690464, 651441047, 657145164, 662802740, 668413702,
  673977979, 679495502, 684966202, 690390016, 695766879, 701096729, 706379508, 711615157, 716803620, 721944844,
  727038775, 732085364, 737084562, 742036322, 746940599, 751797351, 756606535, 761368112, 766082043, 770748294,
  775366829, 779937616, 784460624, 788935823, 793363185, 797742686, 802074299, 806358004, 810593778, 814781603,
  818921462, 823013341, 827057231, 831053125, 835001018, 838900909, 842752800, 846556694, 850312600, 854020527,
  857680487, 861292496, 864856572, 868372734, 871841006, 875261414, 878633985, 881958749, 885235739, 888464989,
  891646538, 894780425, 897866690, 900905379, 903896536, 906840211, 909736453, 912585315, 915386850, 918141115,
  920848169, 923508071, 926120882, 928686668, 931205493, 933677424, 936102532, 938480885, 940812558, 943097624,
  945336158, 947528239, 949673945, 951773356, 953826554, 955833624, 957794648, 959709715, 961578912, 963402327,
  965180051, 966912175, 968598794, 970240001, 971835891, 973386561, 974892110, 976352636, 977768239, 979139021,
  980465085, 981746534, 982983472, 984176005, 985324240, 986428284, 987488247, 988504236, 989476364, 990404741,
  991289480, 992130693, 992928494, 993682999, 994394323, 995062582, 995687894, 996270375, 996810146, 997307324,
  997762031, 998174386, 998544512, 998872529, 999158561, 999402731, 999605163, 999765980, 999885309, 999963273,
  1000000000, 999995616, 999950247, 999864022, 999737067, 999569512, 999361486, 999113117, 998824535, 998495870,
  998127253, 997718814, 997270685, 996782996, 996255880, 995689469, 995083896, 994439292, 993755791, 993033526,
  992272631, 991473239, 990635485, 989759501, 988845424, 987893387, 986903525, 985875973, 984810866, 983708340,
  982568529, 981391570, 980177598, 978926748, 977639156, 976314959, 974954293, 973557293, 972124096, 970654980,
  969150221, 967610094, 966034871, 964424821, 962780213, 961101312, 959388383, 957641686, 955861482, 954048029,
  952201581, 950322394, 948410718, 946466805, 944490901, 942483252, 940444104, 938373698, 936272275, 934140073,
  931977329, 929784279, 927561154, 925308187, 923025607, 920713642, 918372518, 916002459, 913603688, 911176425,
  908720890, 906237301, 903725873, 901186819, 898620354, 896026687, 893406028, 890758584, 888084562, 885384166,
  882657599, 879905062, 877126755, 874322876, 871493621, 868639187, 865759767, 862855552, 859926734, 856973502,
  853996044, 850994546, 847969193, 844920168, 841847654, 838751831, 835632879, 832490975, 829326297, 826139018,
  822929314, 819697356, 816443316, 813167364, 809869667, 806550395, 803209711, 799847782, 796464770, 793060838,
  789636147, 786190856, 782725124, 779239108, 775732963, 772206846, 768660910, 765095306, 761510186, 757905701,
  754282000, 750639229, 746977536, 743297067, 739597966, 735880375, 732144439, 728390296, 724618089, 720827954,
  717020032, 713194457, 709351367, 705490895, 701613176, 697718342, 693806525, 689877855, 685932462, 681970475,
  677992022, 673997228, 669986220, 665959123, 661916060, 657857154, 653782526, 649692299, 645586592, 641465523,
  637329211, 633177774, 629011328, 624829987, 620633868, 616423082, 612197744, 607957965, 603703857, 599435529,
  595153090, 590856650, 586546316, 582222195, 577884393, 573533016, 569168167, 564789951, 560411735, 556033519,
  551655303, 547277087, 542898871, 538520655, 534142439, 529764223, 525386007, 521007791, 516629575, 512251359,
  507873143, 503494927, 499116711, 494738495, 490360279, 485982063, 481603847, 477225631, 472847415, 468469199,
  464090983, 459712767, 455334551, 450956335, 446578119, 442199903, 437821687, 433443471, 429065255, 424687039,
  420308823, 415930607, 411552391, 407174175, 402795959, 398417743, 394039527, 389661311, 385283095, 380904879,
  376526662, 372148445, 367770228, 363392011, 359013794, 354635577, 350257360, 345879143, 341500926, 337122709,
  332744492, 328366275, 323988058, 319609841, 315231624, 310853407, 306475190, 302096973, 297718756, 293340539,
  288962322, 284584105, 280205888, 275827671, 271449454, 267071237, 262693020, 258314803, 253936586, 249558369,
  245180152, 240801935, 236423718, 232045501, 227667284, 223289067, 218910850, 214532633, 210154416, 205776199,
  201397982, 197019765, 192641548, 188263331, 183885114, 179506897, 175128680, 170750463, 166372246, 161994029,
  157615812, 153237595, 148859378, 144481161, 140102944, 135724727, 131346510, 126968293, 122590076, 118211859,
  113833642, 109455425, 105077208, 100698991, 96320774, 91942557, 87564340, 83186123, 78807906, 74429689,
  70051472, 65673255, 61295038, 56916821, 52538604, 48160387, 43782170, 39403953, 35025736, 30647519,
  26269302, 21891085, 17512868, 13134651, 8756434, 4378217, 0]

private def u130 : List Nat :=
[0, 182807773, 364895975, 546264584, 726913578, 906842934, 1086052630, 1264542645, 1442312956, 1619363543,
  1795694385, 1971305462, 2146196755, 2320368245, 2493819914, 2666551746, 2838563724, 3009855833, 3180428060, 3350280391,
  3519412814, 3687825319, 3855517896, 4022490537, 4188743235, 4354275985, 4519088781, 4683181621, 4846554503, 5009207427,
  5171140394, 5332353406, 5492846468, 5652619585, 5811672764, 5970006014, 6127619345, 6284512768, 6440686297, 6596139947,
  6750873734, 6904887675, 7058181789, 7210756097, 7362610621, 7513745384, 7664160411, 7813855727, 7962831360, 8111087338,
  8258623690, 8405440447, 8551537640, 8696915302, 8841573466, 8985512168, 9128731442, 9271231324, 9413011851, 9554073061,
  9694414992, 9834037682, 9972941171, 10111125498, 10248590702, 10385336824, 10521363903, 10656671979, 10791261092, 10925131281,
  11058282586, 11190715046, 11322428699, 11453423583, 11583699736, 11713257193, 11842095989, 11970216159, 12097617736, 12224300751,
  12350265234, 12475511214, 12600038716, 12723847766, 12846938386, 12969310596, 13090964414, 13211899855, 13332116931, 13451615651,
  13570396021, 13688458044, 13805801719, 13922427040, 14038333999, 14153522583, 14267992774, 14381744549, 14494777880, 14607092734,
  14718689073, 14829566852, 14939726019, 15049166517, 15157888281, 15265891239, 15373175311, 15479740408, 15585586434, 15690713282,
  15795120836, 15898808970, 16001777547, 16104026418, 16205555422, 16306364384, 16406453115, 16505821411, 16604469052, 16702395799,
  16799601433, 16896085751, 16991848569, 17086889718, 17181209046, 17274806416, 17367681712, 17459834829, 17551265676, 17641974177,
  17731960270, 17821223906, 17909765050, 17997583680, 18084679786, 18171053370, 18256704445, 18341633037, 18425839181, 18509322925,
  18592084325, 18674123447, 18755440368, 18836035172, 18915907953, 18995058813, 19073487862, 19151195217, 19228181003, 19304445352,
  19379988403, 19454810300, 19528911193, 19602291238, 19674950597, 19746889435, 19818107922, 19888606232, 19958384543, 20027443037,
  20095781903, 20163401344, 20230301563, 20296482764, 20361945153, 20426688936, 20490714319, 20554021509, 20616610710, 20678482132,
  20739635983, 20800072469, 20859791793, 20918794157, 20977079757, 21034648789, 21091501444, 21147637909, 21203058367, 21257762996,
  21311751970, 21365025457, 21417583619, 21469426613, 21520554588, 21570967690, 21620666058, 21669649823, 21717919108, 21765474026,
  21812314681, 21858441169, 21903853575, 21948551973, 21992536425, 22035806983, 22078363688, 22120206567, 22161335634, 22201750889,
  22241452321, 22280439905, 22318713597, 22356273340, 22393119060, 22429250664, 22464668045, 22499371074, 22533359607, 22566633477,
  22599192498, 22631036464, 22662165145, 22692578289, 22722275621, 22751256841, 22779521623, 22807069615, 22833900438, 22860013683,
  22885408912, 22910085658, 22934043420, 22957281665, 22979799823, 23001597288, 23022673415, 23043027519, 23062658874, 23081566709,
  23099750206, 23117208500, 23133940674, 23149945758, 23165222722, 23179770478, 23193587872, 23206673681, 23219026609, 23230645282,
  23241528241, 23251673934, 23261080710, 23269746809, 23277670348, 23284849311, 23291281528, 23296964656, 23301896139, 23306078100,
  23309512707, 23312202008, 23314147890, 23315352285, 23315817089, 23315544881, 23314536880, 23312794911, 23310320764, 23307116192,
  23303182908, 23298522591, 23293136880, 23287027378, 23280195605, 23272643088, 23264371318, 23255381748, 23245675792, 23235254827,
  23224120143, 23212273042, 23199714786, 23186446600, 23172469669, 23157785090, 23142393971, 23126297381, 23109496350, 23091991868,
  23073784886, 23054876314, 23035267023, 23014957790, 22993949404, 22972242613, 22949838125, 22926736606, 22902938680, 22878445604,
  22853259151, 22827379685, 22800807642, 22773543299, 22745586888, 22716938714, 22687598918, 22657567595, 22626845525, 22595432704,
  22563329080, 22530534553, 22497048975, 22462872148, 22428003824, 22392443837, 22356191836, 22319247417, 22281610125, 22243279587,
  22204255237, 22164536454, 22124122702, 22083013244, 22041207726, 21998705436, 21955505451, 21911606786, 21867008391, 21821709152,
  21775708048, 21729003830, 21681595177, 21633480699, 21584658933, 21535128513, 21484887823, 21433935167, 21382268769, 21329887035,
  21276788157, 21222969839, 21168430115, 21113166830, 21057177560, 21000460098, 20943011793, 20884830285, 20825912661, 20766256192,
  20705857951, 20644714871, 20582823788, 20520181374, 20456784132, 20392628446, 20327710545, 20262026501, 20195572231, 20128343437,
  20060335821, 19991544694, 19921965158, 19851592095, 19780420150, 19708443716, 19635656924, 19562053614, 19487627324, 19412371263,
  19336278373, 19259341098, 19181551463, 19102901041, 19023380903, 18942981568, 18861692948, 18779504275, 18696404051, 18612379858,
  18527418289, 18441504794, 18354623477, 18266756851, 18177885475, 18087987505, 17997038030, 17905007353, 17812501028, 17719526977,
  17626071821, 17532116576, 17437669183, 17342726761, 17247380006, 17151454617, 17055030881, 16958105785, 16860676277, 16762739261,
  16664291600, 16565330111, 16465851569, 16365846798, 16265318386, 16164262964, 16062677116, 15960557374, 15857900219, 15754695888,
  15650946954, 15546649736, 15441800508, 15336395461, 15230424274, 15123889506, 15016787193, 14909113280, 14800863658, 14692034151,
  14582620517, 14472618439, 14362016604, 14250817484, 14139016541, 14026609156, 13913590629, 13799956179, 13685788712, 13571156606,
  13455878523, 13339964075, 13223392983, 13106159746, 12988274152, 12869715113, 12750476836, 12630648437, 12510128724, 12388911516,
  12266990537, 12144359349, 12021011397, 11896940004, 11772155467, 11646633623, 11520367351, 11393349335, 11265590130, 11137064055,
  11007763321, 10877698636, 10746843062, 10615245792, 10482859967, 10349657331, 10215628879, 10080765333, 9945057197, 9808515581,
  9671109574, 9532828894, 9393663001, 9253601014, 9112654245, 8970788680, 8827992462, 8684253403, 8539593245, 8393982838,
  8247356799, 8099755676, 7951152997, 7801511647, 7650857485, 7499130351, 7346365669, 7192489044, 7037521676, 6881434775,
  6724207517, 6565823992, 6406259927, 6245489845, 6083494848, 5920251302, 5755734708, 5589921341, 5422778890, 5254303319,
  5084439297, 4913154995, 4740416855, 4566189143, 4390433664, 4213110638, 4034176510, 3853585855, 3671289334, 3487245501,
  3301382492, 3113638509, 2923946523, 2732233012, 2538417287, 2342410923, 2144115358, 1943425032, 1740208850, 1534325847,
  1325613921, 1113883486, 898912021, 680427866, 458099243, 231505685, 0]

private def c171_out : List Nat :=
[0, 154376814, 308145220, 461305066, 613856211, 765798521, 917131872, 1067856146, 1217971236, 1367477041,
  1516373469, 1664660436, 1812337864, 1959405684, 2105863833, 2251712256, 2396950904, 2541579736, 2685598717, 2829007818,
  2971807016, 3113996296, 3255575647, 3396545067, 3536904558, 3676654129, 3815793793, 3954323568, 4092243479, 4229553555,
  4366253829, 4502344340, 4637825130, 4772696247, 4906957742, 5040609671, 5173652094, 5306085074, 5437908679, 5569122981,
  5699728054, 5829723977, 5959110830, 6087888697, 6216057668, 6343617834, 6470569286, 6596912120, 6722646434, 6847772327,
  6972289902, 7096199262, 7219500514, 7342193765, 7464279125, 7585756704, 7706626614, 7826888969, 7946543882, 8065591469,
  8184031845, 8301865127, 8419091432, 8535710877, 8651723580, 8767129658, 8881929228, 8996122407, 9109709313, 9222690062,
  9335064769, 9446833549, 9557996517, 9668553785, 9778505465, 9887851667, 9996592499, 10104728069, 10212258485, 10319183859,
  10425504301, 10531219916, 10636330809, 10740837080, 10844738827, 10948036144, 11050729122, 11152817850, 11254302415, 11355182898,
  11455459376, 11555131922, 11654200604, 11752665485, 11850526624, 11947784075, 12044437885, 12140488096, 12235934745, 12330777864,
  12425017477, 12518653603, 12611686254, 12704115438, 12795941156, 12887163401, 12977782160, 13067797410, 13157209122, 13246017259,
  13334221775, 13421822616, 13508819718, 13595213008, 13681002404, 13766187815, 13850769140, 13934746266, 14018119072, 14100887426,
  14183051183, 14264610188, 14345564273, 14425913258, 14505656950, 14584795144, 14663327622, 14741254150, 14818574481, 14895288353,
  14971395489, 15046895597, 15121788368, 15196073476, 15269750578, 15342819312, 15415279299, 15487130141, 15558371418, 15629002692,
  15699023502, 15768433366, 15837231777, 15905418206, 15972992097, 16039952869, 16106299912, 16172032589, 16237150233, 16301652144,
  16365537591, 16428805808, 16491455991, 16553487298, 16614898847, 16675689710, 16735858915, 16795405440, 16854328209, 16912626089,
  16970297884, 17027342331, 17083758091, 17139543742, 17194697768, 17249218546, 17303104322, 17356356553, 17408976675, 17460966107,
  17512326609, 17563060091, 17613167898, 17662651357, 17711511753, 17759750377, 17807368500, 17854367377, 17900748243, 17946512290,
  17991660716, 18036194702, 18080115409, 18123423980, 18166121514, 18208209064, 18249687718, 18290558599, 18330822704, 18370480983,
  18409534477, 18447984182, 18485831102, 18523076363, 18559720873, 18595765495, 18631211101, 18666058601, 18700308829, 18733962599,
  18767020706, 18799483926, 18831353016, 18862628743, 18893311855, 18923403051, 18952903009, 18981812418, 19010131949, 19037862314,
  19065004143, 19091557951, 19117524297, 19142903719, 19167697283, 19191905030, 19215527469, 19238565088, 19261018356, 19282887720,
  19304173606, 19324876419, 19344996543, 19364534307, 19383490051, 19401864095, 19419656736, 19436868250, 19453498890, 19469548851,
  19485018342, 19499907549, 19514216634, 19527945737, 19541094937, 19553664326, 19565653974, 19577063926, 19587894203, 19598144801,
  19607815691, 19616906820, 19625418068, 19633349331, 19640700478, 19647471353, 19653661772, 19659271525, 19664300888, 19668750535,
  19672620075, 19675909177, 19678617392, 19680744242, 19682289308, 19683252052, 19683631903, 19683428817, 19682642156, 19681271251,
  19679315400, 19676773866, 19673645880, 19669930638, 19665627399, 19660735287, 19655253389, 19649180754, 19642516499, 19635259595,
  19627408974, 19618963637, 19609922433, 19600284504, 19590048726, 19579213813, 19567778436, 19555741218, 19543100736, 19529855639,
  19516004404, 19501545455, 19486477165, 19470797853, 19454505913, 19437599550, 19420076909, 19401936076, 19383175274, 19363792567,
  19343785646, 19323152455, 19301890793, 19279998255, 19257472602, 19234311256, 19210511861, 19186071639, 19160987953, 19135258012,
  19108878920, 19081847704, 19054161266, 19025816379, 18996809722, 18967137856, 18936797218, 18905784127, 18874094735, 18841725191,
  18808671344, 18774928881, 18740493316, 18705359981, 18669524012, 18632980339, 18595723667, 18557748466, 18519048949, 18479619119,
  18439452594, 18398542667, 18356882276, 18314463971, 18271279870, 18227321621, 18182580340, 18137046577, 18090710167, 18043560178,
  17995584787, 17946771128, 17897105099, 17846571080, 17795151581, 17742826714, 17689572544, 17635932304, 17581904263, 17527486681,
  17472739397, 17417689657, 17362243040, 17306397743, 17250147677, 17193495267, 17136438654, 17078975958, 17021105278, 16962820307,
  16904123496, 16845012884, 16785486490, 16725542312, 16665173804, 16604374337, 16543150954, 16481510780, 16419433205, 16356911370,
  16293961823, 16230577671, 16166761454, 16102534862, 16037862119, 15972736081, 15907159239, 15841139022, 15774663224, 15707729415,
  15640335126, 15572477880, 15504155157, 15435369512, 15366118396, 15296394055, 15226193833, 15155520318, 15084370821, 15012753262,
  14940654260, 14868054827, 14794962903, 14721375604, 14647383622, 14572812654, 14497742983, 14422171595, 14346095433, 14269511400,
  14192416354, 14114807110, 14036680438, 13958027161, 13878849862, 13799145170, 13718909664, 13638139874, 13556832276, 13474977105,
  13392576929, 13309628063, 13226126778, 13142069262, 13057445188, 12972257112, 12886501065, 12800172988, 12713268768, 12625784225,
  12537715112, 12449057107, 12359798892, 12269942935, 12179484693, 12088419542, 11996742777, 11904449612, 11811622947, 11718331154,
  11624392890, 11529817761, 11434585483, 11338690549, 11242142740, 11144920962, 11047019415, 10948527209, 10849343144, 10749461034,
  10648874594, 10547577381, 10445562830, 10342824257, 10239371951, 10135181742, 10030246500, 9924558900, 9818129488, 9710932574,
  9602960359, 9494223542, 9384695175, 9274424440, 9163364468, 9051486992, 8938782996, 8825243190, 8710858065, 8595638719,
  8479554228, 8362594297, 8244748371, 8126005556, 8006377148, 7885829117, 7764349591, 7641926365, 7518581163, 7394284816,
  7268971923, 7142683012, 7015391589, 6887060519, 6757715637, 6627296760, 6495839287, 6363268796, 6229606461, 6094823461,
  5958898943, 5821816965, 5683553219, 5544082192, 5403384948, 5261437812, 5118216241, 4973696464, 4827846122, 4680661125,
  4532086085, 4382089112, 4230636582, 4077692689, 3923219161, 3767176133, 3609519957, 3450205105, 3289182125, 3126409445,
  2961815062, 2795337018, 2626908106, 2456454600, 2283895574, 2109142327, 1932095973, 1752650560, 1570674516, 1386026280,
  1198542981, 1008034011, 814275416, 616993387, 415852565, 210425321, 0]

private def c172_m0 : List Nat :=
[0, 151140402, 301686916, 451639471, 600998006, 749762464, 897932797, 1045508963, 1192490927, 1338878660,
  1484672139, 1629871349, 1774476279, 1918486924, 2061903286, 2204725372, 2346953194, 2488586770, 2629626122, 2770071279,
  2909922273, 3049179143, 3187841933, 3325910690, 3463385466, 3600266318, 3736553306, 3872246495, 4007345952, 4141851750,
  4275763963, 4409082671, 4541807956, 4673939903, 4805478600, 4936424139, 5066776614, 5196536122, 5325702763, 5454276640,
  5582257856, 5709646518, 5836442737, 5962646624, 6088258291, 6213277852, 6337705423, 6461541122, 6584785067, 6707437378,
  6829498176, 6950967583, 7071845722, 7192132716, 7311828689, 7430933766, 7549448071, 7667371730, 7784704867, 7901447608,
  8017600077, 8133162399, 8248134697, 8362517095, 8476309716, 8589512681, 8702126111, 8814150126, 8925584844, 9036430383,
  9146686858, 9256354382, 9365433068, 9473923026, 9581824364, 9689137187, 9795861603, 9901997720, 10007545645, 10112505481,
  10216877328, 10320661282, 10423857436, 10526465879, 10628486695, 10729919968, 10830765777, 10931024197, 11030695297, 11129779142,
  11228275791, 11326185298, 11423507713, 11520243079, 11616391434, 11711952810, 11806927233, 11901314722, 11995115291, 12088328947,
  12180955689, 12272995513, 12364448406, 12455314349, 12545593314, 12635285265, 12724390158, 12812907942, 12900838556, 12988181930,
  13074937985, 13161106633, 13246687776, 13331681306, 13416087105, 13499905045, 13583134987, 13665776782, 13747830268, 13829295272,
  13910171609, 13990459081, 14070157477, 14149266573, 14227786132, 14305715902, 14383055618, 14459804999, 14535963748, 14611531554,
  14686508089, 14760893007, 14834685946, 14907886526, 14980494347, 15052508990, 15123930017, 15194756969, 15264989366, 15334626706,
  15403668463, 15472114087, 15539963002, 15607214608, 15673868275, 15739923346, 15805379134, 15870234921, 15934489956, 15998143453,
  16061194590, 16123642506, 16185486300, 16246725026, 16307357694, 16367383264, 16426800642, 16485608678, 16543806161, 16601391810,
  16658364272, 16714722110, 16770463795, 16825587690, 16880092030, 16933978183, 16987247498, 17039901307, 17091940924, 17143368003,
  17194184346, 17244391197, 17293989781, 17342981282, 17391366890, 17439147778, 17486325100, 17532899994, 17578873553, 17624246879,
  17669021056, 17713197150, 17756776209, 17799759238, 17842147196, 17883941078, 17925141915, 17965750612, 18005768029, 18045195116,
  18084032779, 18122281933, 18159943614, 18197018643, 18233507795, 18269411856, 18304731650, 18339467925, 18373621410, 18407192817,
  18440182838, 18472592147, 18504421429, 18535671350, 18566342527, 18596435558, 18625951053, 18654889602, 18683251839, 18711038314,
  18738249466, 18764885776, 18790947707, 18816436245, 18841351357, 18865693478, 18889463022, 18912660384, 18935285937, 18957340035,
  18978823010, 18999735175, 19020076787, 19039848117, 19059049413, 19077680904, 19095742797, 19113235276, 19130158468, 19146512514,
  19162297533, 19177513622, 19192160855, 19206239245, 19219748820, 19232689585, 19245061521, 19256864586, 19268098713, 19278763811,
  19288859765, 19298386395, 19307343535, 19315730994, 19323548556, 19330795978, 19337472991, 19343579810, 19349117046, 19354084252,
  19358481039, 19362306903, 19365561311, 19368243789, 19370353744, 19371890553, 19372854114, 19373243737, 19373058700, 19372298250,
  19370961599, 19369047928, 19366556381, 19363486169, 19359836365, 19355606008, 19350794099, 19345399707, 19339421755, 19332859129,
  19325710783, 19317975520, 19309652436, 19300740360, 19291237964, 19281143875, 19270456673, 19259174892, 19247297138, 19234821847,
  19221747403, 19208072138, 19193794331, 19178912336, 19163424319, 19147328388, 19130622591, 19113305113, 19095373981, 19076826852,
  19057661633, 19037876089, 19017467782, 18996434439, 18974773449, 18952482423, 18929558553, 18905999171, 18881801455, 18856962481,
  18831479247, 18805348628, 18778567369, 18751132123, 18723039426, 18694285691, 18664867214, 18634780123, 18604020546, 18572584311,
  18540467085, 18507664365, 18474171465, 18439983505, 18405095401, 18369501845, 18333197295, 18296175954, 18258431816, 18219958492,
  18180749271, 18140797088, 18100094492, 18058633605, 18016406078, 17973403036, 17929615040, 17885031941, 17839642826, 17793435898,
  17746398320, 17698516029, 17649773450, 17600153151, 17549635313, 17498196096, 17446372514, 17394162863, 17341565411, 17288578418,
  17235261723, 17181642572, 17127626543, 17073211834, 17018392357, 16963170536, 16907544512, 16851512404, 16795072313, 16738217930,
  16680951707, 16623271684, 16565175878, 16506662288, 16447724369, 16388355491, 16328562696, 16268353111, 16207706125, 16146614879,
  16085095920, 16023142357, 15960756728, 15897960724, 15834718569, 15771023119, 15706876866, 15642287237, 15577242027, 15511738806,
  15445775106, 15379348449, 15312456315, 15245101258, 15177280730, 15108986977, 15040217343, 14970974416, 14901255507, 14831068537,
  14760400123, 14689231279, 14617569943, 14545413232, 14472851838, 14399711458, 14326072376, 14251931576, 14177286003, 14102132558,
  14026468100, 13950289444, 13873593361, 13796370672, 13718623962, 13640349859, 13561544942, 13482205740, 13402328731, 13321904148,
  13240934560, 13159416283, 13077345586, 12994718658, 12911525172, 12827767684, 12743442226, 12658544737, 12573071105, 12487017151,
  12400378626, 12313151210, 12225323583, 12136898215, 12047870562, 11958236000, 11867989824, 11777127247, 11685731170, 11593869966,
  11501362290, 11408217750, 11314416060, 11219951714, 11124834493, 11029043303, 10932572344, 10835510726, 10737757250, 10639305728,
  10540149877, 10440283252, 10339699290, 10238391305, 10136369588, 10033609968, 9930105314, 9825848302, 9720849478, 9615083153,
  9508541527, 9401235298, 9293137519, 9184297373, 9074667990, 8964221103, 8852947695, 8740838477, 8627883941, 8514095184,
  8399441282, 8283911940, 8167496603, 8050184376, 7931986556, 7812869113, 7692820175, 7571827537, 7449912923, 7327047164,
  7203164859, 7078306536, 6952445702, 6825545220, 6697630927, 6568642638, 6438615753, 6307475851, 6175244104, 6041891693,
  5907397763, 5771746373, 5634913215, 5496872776, 5357606120, 5217089572, 5075298589, 4932209401, 4787789647, 4642035238,
  4494890786, 4346324402, 4196302460, 4044789156, 3891746216, 3737133776, 3580908188, 3423023924, 3263431533, 3102089442,
  2938925647, 2773878192, 2606879869, 2437856952, 2266728515, 2093405857, 1917790091, 1739775266, 1559229811, 1376012163,
  1189959452, 1000881070, 808553063, 612701623, 412991389, 208994733, 0]

private def c172_out : List Nat :=
[0, 151139501, 301685118, 451636781, 600994427, 749758001, 897927454, 1045502745, 1192483838, 1338870704,
  1484663321, 1629861673, 1774465750, 1918475547, 2061891065, 2204712311, 2346939298, 2488572043, 2629610569, 2770054904,
  2909905081, 3049161138, 3187823119, 3325891072, 3463365049, 3600245106, 3736531304, 3872223707, 4007322384, 4141827406,
  4275738848, 4409056789, 4541781312, 4673912502, 4805450447, 4936395238, 5066746970, 5196505740, 5325671648, 5454244796,
  5582225288, 5709613231, 5836408736, 5962611913, 6088222875, 6213241736, 6337668612, 6461503620, 6584746879, 6707398509,
  6829458631, 6950927367, 7071804840, 7192091173, 7311786490, 7430890915, 7549404574, 7667327591, 7784660091, 7901402200,
  8017554042, 8133115741, 8248087422, 8362469207, 8476261220, 8589463582, 8702076414, 8814099836, 8925533966, 9036378921,
  9146634817, 9256301768, 9365379885, 9473869279, 9581770058, 9689082327, 9795806194, 9901941767, 10007489153, 10112448455,
  10216819773, 10320603203, 10423798838, 10526406766, 10628427072, 10729859840, 10830705149, 10930963074, 11030633684, 11129717043,
  11228213211, 11326122243, 11423444187, 11520179087, 11616326981, 11711887901, 11806861873, 11901248916, 11995049044, 12088262263,
  12180888574, 12272927971, 12364380442, 12455245967, 12545524519, 12635216062, 12724320553, 12812837939, 12900768159, 12988111144,
  13074866815, 13161035084, 13246615853, 13331609014, 13416014449, 13499832030, 13583061618, 13665703064, 13747756205, 13829220869,
  13910096871, 13990384012, 14070082082, 14149190857, 14227710099, 14305639558, 14382978967, 14459728045, 14535886497, 14611454010,
  14686430257, 14760814892, 14834607553, 14907807859, 14980415410, 15052429788, 15123850555, 15194677252, 15264909399, 15334546493,
  15403588008, 15472033395, 15539882078, 15607133456, 15673786900, 15739841753, 15805297328, 15870152906, 15934407737, 15998061034,
  16061111976, 16123559701, 16185403309, 16246641854, 16307274345, 16367299742, 16426716952, 16485524825, 16543722149, 16601307644,
  16658279956, 16714637648, 16770379191, 16825502949, 16880007157, 16933893182, 16987162374, 17039816064, 17091855566, 17143282534,
  17194098771, 17244305520, 17293904007, 17342895415, 17391280934, 17439061737, 17486238978, 17532813795, 17578787281, 17624160538,
  17668934650, 17713110684, 17756689687, 17799672663, 17842060572, 17883854410, 17925055206, 17965663866, 18005681250, 18045108308,
  18083945946, 18122195079, 18159856742, 18196931757, 18233420899, 18269324953, 18304644744, 18339381019, 18373534509, 18407105924,
  18440095957, 18472505282, 18504334583, 18535584527, 18566255730, 18596348791, 18625864319, 18654802905, 18683165181, 18710951700,
  18738162899, 18764799259, 18790861243, 18816349837, 18841265009, 18865607193, 18889376804, 18912574236, 18935199862, 18957254036,
  18978737091, 18999649339, 19019991037, 19039762456, 19058963845, 19077595432, 19095657423, 19113150003, 19130073300, 19146427454,
  19162212584, 19177428787, 19192076137, 19206154646, 19219664344, 19232605235, 19244977300, 19256780496, 19268014758, 19278679994,
  19288776088, 19298302860, 19307260145, 19315647752, 19323465465, 19330713041, 19337390211, 19343497190, 19349034589, 19354001960,
  19358398915, 19362224950, 19365479531, 19368162185, 19370272319, 19371809309, 19372773053, 19373162862, 19372978014, 19372217755,
  19370881298, 19368967823, 19366476475, 19363406464, 19359756864, 19355526714, 19350715014, 19345320833, 19339343095, 19332780685,
  19325632557, 19317897515, 19309574654, 19300662804, 19291160636, 19281066777, 19270379807, 19259098260, 19247220743, 19234745691,
  19221671488, 19207996467, 19193718906, 19178837159, 19163349393, 19147253715, 19130548173, 19113230953, 19095300080, 19076753213,
  19057588258, 19037802980, 19017394941, 18996361868, 18974701150, 18952410398, 18929486804, 18905927700, 18881730265, 18856891573,
  18831408623, 18805278290, 18778497319, 18751062364, 18722969960, 18694216519, 18664798338, 18634711545, 18603952268, 18572516335,
  18540399413, 18507596999, 18474104407, 18439916757, 18405028965, 18369435722, 18333131487, 18296110463, 18258366644, 18219893641,
  18180684742, 18140732883, 18100030613, 18058570053, 18016342855, 17973340144, 17929552481, 17884969717, 17839580938, 17793374347,
  17746337109, 17698455159, 17649712923, 17600092968, 17549575476, 17498136607, 17446313373, 17394104070, 17341506966, 17288520321,
  17235203974, 17181585171, 17127569490, 17073155129, 17018335999, 16963114526, 16907488850, 16851457090, 16795017347, 16738163312,
  16680897437, 16623217762, 16565122304, 16506609062, 16447671491, 16388302960, 16328510513, 16268301276, 16207654637, 16146563739,
  16085045128, 16023091913, 15960706632, 15897910976, 15834669169, 15770974067, 15706828162, 15642238881, 15577194019, 15511691146,
  15445727794, 15379301485, 15312409699, 15245054990, 15177234810, 15108941405, 15040172119, 14970929540, 14901210979, 14831024357,
  14760356291, 14689187795, 14617526807, 14545370444, 14472809398, 14399669366, 14326030632, 14251890180, 14177244954, 14102091857,
  14026427747, 13950249439, 13873553704, 13796331363, 13718585001, 13640311245, 13561506676, 13482167822, 13402291160, 13321866925,
  13240897685, 13159379755, 13077309406, 12994682826, 12911489688, 12827732548, 12743407438, 12658510297, 12573037013, 12486983406,
  12400345229, 12313118161, 12225290882, 12136865862, 12047838556, 11958204342, 11867958514, 11777096285, 11685700556, 11593839700,
  11501332372, 11408188180, 11314386838, 11219922840, 11124805967, 11029015125, 10932544514, 10835483244, 10737730116, 10639278942,
  10540123439, 10440257162, 10339673548, 10238365911, 10136344542, 10033585269, 9930080963, 9825824299, 9720825823, 9615059846,
  9508518568, 9401212687, 9293115256, 9184275458, 9074646422, 8964199883, 8852926823, 8740817953, 8627863765, 8514075356,
  8399421801, 8283892806, 8167477817, 8050165938, 7931968466, 7812851371, 7692802781, 7571810491, 7449896225, 7327030814,
  7203148857, 7078290882, 6952430396, 6825530262, 6697616317, 6568628376, 6438601839, 6307462285, 6175230886, 6041878823,
  5907385241, 5771734199, 5634901389, 5496861298, 5357594990, 5217078790, 5075288155, 4932199315, 4787779909, 4642025848,
  4494881744, 4346315707, 4196294113, 4044781156, 3891738564, 3737126472, 3580901232, 3423017316, 3263425272, 3102083528,
  2938920081, 2773872973, 2606874998, 2437852428, 2266724339, 2093402029, 1917786611, 1739772134, 1559227027, 1376009727,
  1189957364, 1000879330, 808551671, 612700579, 412990693, 208994385, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 506 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 376 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 92551566 93269020 1000000 tailC_130_1024 376 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 238468709066 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    238468709066 * 717454 ^ 80 ≤ 1 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 506, (runPrimalTours 506 130 1024 80 (gsInitList180 506)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 506) (b := 130) (epsP := 1024) (s_sub_b := 376) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 92551566) (bp := 93269020) (p := 717454) (q := 1000000)
    (D := 1000000000) (A := 238468709066) (B := 1) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c171_all : runPrimalTours 506 171 44000 5 u130 = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 335) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 506 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 334) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 506 172 44000 10 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 334) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 506 172 44000 24 c171_out = c172_out := by
  have ha0 : runPrimalTours 506 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 506 172 44000 24 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 506 172 44000 t c171_out) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 506 172 44000 14 10 c171_out).trans
        ((congrArg (runPrimalTours 506 172 44000 10) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 506 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 506 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 151139499 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 506 W14_D_FIN W14_EPS_172 (runCone 506 w14OuterCone c172_out) = 151139499 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 151139499 D24 (904058 * 904058) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 506 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 506 506 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 506 506 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 506, (gsSchedUQ24_180 506 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 506 w14OuterStages = (runPrimalTours 506 172 W14_EPS_172 24 (runPrimalTours 506 171 W14_EPS_172 5 (runPrimalTours 506 130 W14_EPS_PRE 80 (gsInitList180 506)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 506 w14OuterStages = (runPrimalTours 506 172 44000 24 (runPrimalTours 506 171 44000 5 (runPrimalTours 506 130 1024 80 (gsInitList180 506)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 506, (runPrimalTours 506 171 44000 5 (runPrimalTours 506 130 1024 80 (gsInitList180 506))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 506 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 506) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 506) (le_refl 506)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 506) (le_refl 506)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 151139499 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 506 W14_D_FIN W14_EPS_172
            (runCone 506 w14OuterCone (gsSchedUQ24_180 506 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 506 W14_D_FIN W14_EPS_172 (runCone 506 w14OuterCone c172_out) := hmono_n
      _ = 151139499 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((151139499 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((904058 * 904058 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
