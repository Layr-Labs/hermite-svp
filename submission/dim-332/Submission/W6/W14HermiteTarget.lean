import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 332` Hermite Multiplier (`gamma = 19789499 / 1000000 = 19.789499`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x12` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `100164178` (`gamma_exact = 19.788978 <= 19.789499`).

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
def W14_GAMMA_NUM : Nat := 19789499
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 12 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  []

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
[0, 836068928, 1667086080, 2493051456, 3313965056, 4129826880, 4940636928, 5746395200, 6547101696, 7342756416,
  8133359360, 8918910528, 9699409920, 10474857536, 11245253376, 12010597440, 12770889728, 13526130240, 14276318976, 15021455936,
  15761541120, 16496574528, 17226556160, 17951486016, 18671364096, 19386190400, 20095964928, 20800687680, 21500358656, 22194977856,
  22884545280, 23569060928, 24248524800, 24922936896, 25592297216, 26256605760, 26915862528, 27570067520, 28219220736, 28863322176,
  29502371840, 30136369728, 30765315840, 31389210176, 32008052736, 32621843520, 33230582528, 33834269760, 34432905216, 35026488896,
  35615020800, 36198500928, 36776929280, 37350305856, 37918630656, 38481903680, 39040124928, 39593294400, 40141412096, 40684478016,
  41222492160, 41755454528, 42283365120, 42806223936, 43324030976, 43836786240, 44344489728, 44847141440, 45344741376, 45837289536,
  46324785920, 46807230528, 47284623360, 47756964416, 48224253696, 48686491200, 49143676928, 49595810880, 50042893056, 50484923456,
  50921902080, 51353828928, 51780704000, 52202527296, 52619298816, 53031018560, 53437686528, 53839302720, 54235867136, 54627379776,
  55013840640, 55395249728, 55771607040, 56142912576, 56509166336, 56870368320, 57226518528, 57577616960, 57923663616, 58264658496,
  58600601600, 58931492928, 59257332480, 59578120256, 59893856256, 60204540480, 60510172928, 60810753600, 61106282496, 61396759616,
  61682184960, 61962558528, 62237880320, 62508150336, 62773368576, 63033535040, 63288649728, 63538712640, 63783723776, 64023683136,
  64258590720, 64488446528, 64713250560, 64933002816, 65147703296, 65357352000, 65561948928, 65761494080, 65955987456, 66145429056,
  66329818880, 66509156928, 66683443200, 66852677696, 67016860416, 67175991360, 67330070528, 67479097920, 67623073536, 67761997376,
  67895869440, 68024689728, 68148458240, 68267174976, 68380839936, 68489453120, 68593014528, 68691524160, 68784982016, 68873388096,
  68956742400, 69035044928, 69108295680, 69176494656, 69239641856, 69297737280, 69350780928, 69398772800, 69441712896, 69479601216,
  69512437760, 69540222528, 69562955520, 69580636736, 69593266176, 69600843840, 69603369728, 69600843840, 69593266176, 69580636736,
  69562955520, 69540222528, 69512437760, 69479601216, 69441712896, 69398772800, 69350780928, 69297737280, 69239641856, 69176494656,
  69108295680, 69035044928, 68956742400, 68873388096, 68784982016, 68691524160, 68593014528, 68489453120, 68380839936, 68267174976,
  68148458240, 68024689728, 67895869440, 67761997376, 67623073536, 67479097920, 67330070528, 67175991360, 67016860416, 66852677696,
  66683443200, 66509156928, 66329818880, 66145429056, 65955987456, 65761494080, 65561948928, 65357352000, 65147703296, 64933002816,
  64713250560, 64488446528, 64258590720, 64023683136, 63783723776, 63538712640, 63288649728, 63033535040, 62773368576, 62508150336,
  62237880320, 61962558528, 61682184960, 61396759616, 61106282496, 60810753600, 60510172928, 60204540480, 59893856256, 59578120256,
  59257332480, 58931492928, 58600601600, 58264658496, 57923663616, 57577616960, 57226518528, 56870368320, 56509166336, 56142912576,
  55771607040, 55395249728, 55013840640, 54627379776, 54235867136, 53839302720, 53437686528, 53031018560, 52619298816, 52202527296,
  51780704000, 51353828928, 50921902080, 50484923456, 50042893056, 49595810880, 49143676928, 48686491200, 48224253696, 47756964416,
  47284623360, 46807230528, 46324785920, 45837289536, 45344741376, 44847141440, 44344489728, 43836786240, 43324030976, 42806223936,
  42283365120, 41755454528, 41222492160, 40684478016, 40141412096, 39593294400, 39040124928, 38481903680, 37918630656, 37350305856,
  36776929280, 36198500928, 35615020800, 35026488896, 34432905216, 33834269760, 33230582528, 32621843520, 32008052736, 31389210176,
  30765315840, 30136369728, 29502371840, 28863322176, 28219220736, 27570067520, 26915862528, 26256605760, 25592297216, 24922936896,
  24248524800, 23569060928, 22884545280, 22194977856, 21500358656, 20800687680, 20095964928, 19386190400, 18671364096, 17951486016,
  17226556160, 16496574528, 15761541120, 15021455936, 14276318976, 13526130240, 12770889728, 12010597440, 11245253376, 10474857536,
  9699409920, 8918910528, 8133359360, 7342756416, 6547101696, 5746395200, 4940636928, 4129826880, 3313965056, 2493051456,
  1667086080, 836068928, 0]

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
[0, 120753007, 240789637, 360110077, 478714511, 596603116, 713776066, 830233528, 945975665, 1061002634,
  1175314584, 1288911661, 1401794004, 1513961744, 1625415004, 1736153897, 1846178528, 1955488991, 2064085372, 2171967745,
  2279136173, 2385590707, 2491331387, 2596358241, 2700671283, 2804270514, 2907155922, 3009327481, 3110785149, 3211528867,
  3311558562, 3410874142, 3509475498, 3607362503, 3704535011, 3800992856, 3896735853, 3991763794, 4086076450, 4179673569,
  4272554876, 4364720071, 4456168828, 4546900795, 4636915593, 4726212813, 4814792018, 4902652739, 4989794477, 5076216697,
  5161918830, 5246900270, 5331160372, 5414698452, 5497513782, 5579605592, 5660973064, 5741615333, 5821531483, 5900720542,
  5979181481, 6056913212, 6133914581, 6210184365, 6285721268, 6360523916, 6434590850, 6507920518, 6580511270, 6652361344,
  6723468859, 6793831797, 6863447990, 6932315093, 7000430551, 7067796487, 7134415069, 7200288346, 7265418203, 7329806573,
  7393455352, 7456367119, 7518543093, 7579985099, 7640694928, 7700674331, 7759925023, 7818448681, 7876246945, 7933321418,
  7989673620, 8045305079, 8100217285, 8154411690, 8207889709, 8260652719, 8312702011, 8364038885, 8414664604, 8464580393,
  8513787437, 8562286833, 8610079689, 8657167074, 8703550018, 8749229511, 8794206504, 8838481908, 8882056592, 8924931334,
  8967106923, 9008584107, 9049363595, 9089446052, 9128832101, 9167523000, 9205520522, 9242825031, 9279436964, 9315356596,
  9350584160, 9385119961, 9418964140, 9452116792, 9484578697, 9516349851, 9547430202, 9577819650, 9607518047, 9636525195,
  9664840847, 9692464835, 9719396809, 9745636366, 9771183049, 9796036486, 9820196111, 9843661303, 9866431526, 9888506043,
  9909884500, 9930566185, 9950550175, 9969835485, 9988421065, 10006305801, 10023488672, 10039968429, 10055743751, 10070813248,
  10085175457, 10098829012, 10111772297, 10124003616, 10135521194, 10146323435, 10156408532, 10165774190, 10174418441, 10182339131,
  10189533836, 10196000350, 10201736020, 10206738487, 10211004838, 10214532345, 10217318079, 10219358974, 10220651866, 10221193427,
  10220980160, 10220008449, 10218274524, 10215774455, 10212504160, 10208459341, 10203635700, 10198028549, 10191632989, 10184443901,
  10176455931, 10167663472, 10158060655, 10147641320, 10136399005, 10124326919, 10111418004, 10097664704, 10083059044, 10067592597,
  10051256434, 10034041074, 10015936429, 9996931731, 9977015482, 9956175264, 9934397670, 9911668151, 9887970809, 9863288158,
  9837600757, 9810886762, 9783121262, 9754274561, 9724952211, 9695162135, 9664890954, 9634119684, 9602856266, 9571097819,
  9538935039, 9506193625, 9472953864, 9439212743, 9404967210, 9370214170, 9334950484, 9299172970, 9262878403, 9226057607,
  9188713170, 9150841724, 9112439851, 9073504084, 9034030904, 8994010548, 8953445589, 8912332346, 8870667093, 8828446022,
  8785658810, 8742308018, 8698389680, 8653899742, 8608834095, 8563188564, 8516958905, 8470140803, 8422722943, 8374707798,
  8326090830, 8276867420, 8227032868, 8176582393, 8125598901, 8074150770, 8022056662, 7969326189, 7915939072, 7861889811,
  7807188192, 7751813128, 7695758826, 7639114402, 7581778664, 7523745431, 7465008427, 7405561214, 7345397237, 7284509819,
  7222909257, 7160571388, 7097489091, 7033655050, 6969079820, 6903737721, 6837620962, 6770740252, 6703068653, 6634655358,
  6565453508, 6495434847, 6424590370, 6352910799, 6280386638, 6207028997, 6132806965, 6057710260, 5981728342, 5904850330,
  5827087536, 5748405946, 5668793703, 5588238619, 5506762436, 5424336004, 5340893940, 5256476792, 5171058088, 5084600713,
  4997130526, 4908587367, 4819006660, 4728314010, 4636530618, 4543627692, 4449584409, 4354384860, 4258004770, 4160418663,
  4061607642, 3961548072, 3860215453, 3757586061, 3653627585, 3548335989, 3441655942, 3333555615, 3224001450, 3112957713,
  3000386209, 2886247158, 2770497006, 2653090326, 2533977780, 2413117922, 2290438888, 2165878880, 2039370869, 1910841334,
  1780209584, 1647387195, 1512275605, 1374769254, 1234737047, 1092038019, 946510068, 797963608, 646176119, 490875939,
  331731291, 168321708, 0]

private def eVec130 : List Nat :=
[0, 16947133, 33753796, 50419477, 66943680, 83325926, 99565751, 115662705, 131616357, 147426287,
  163092093, 178613387, 193989794, 209220955, 224306524, 239246169, 254039574, 268686434, 283186456, 297539365,
  311744894, 325802792, 339712819, 353474748, 367088364, 380553464, 393869858, 407037366, 420055821, 432925067,
  445644957, 458215360, 470636151, 482907218, 495028459, 506999784, 518821110, 530492368, 542013496, 553384444,
  564605169, 575675639, 586595833, 597365737, 607985347, 618454666, 628773710, 638942500, 648961067, 658829450,
  668547697, 678115863, 687534012, 696802216, 705920554, 714889113, 723707987, 732377278, 740897097, 749267558,
  757488786, 765560911, 773484070, 781258407, 788884073, 796361224, 803690025, 810870644, 817903258, 824788048,
  831525203, 838114915, 844557385, 850852818, 857001425, 863004334, 868862666, 874577535, 880150042, 885581284,
  890872347, 896024309, 901038241, 905915203, 910656251, 915262428, 919734773, 924074315, 928282076, 932359070,
  936306301, 940124769, 943815464, 947379369, 950817459, 954130702, 957320059, 960386481, 963330915, 966154300,
  968857566, 971441638, 973907432, 976255858, 978487819, 980604211, 982605922, 984493836, 986268827, 987931764,
  989483509, 990924918, 992256838, 993480112, 994595577, 995604061, 996506387, 997303372, 997995826, 998584553,
  999070351, 999454013, 999736322, 999918060, 1000000000, 999982909, 999867550, 999654677, 999345042, 998939389,
  998438455, 997842975, 997153675, 996371278, 995496498, 994530047, 993472631, 992324948, 991087693, 989761556,
  988347219, 986845361, 985256656, 983581772, 981821371, 979976112, 978046646, 976033623, 973937683, 971759467,
  969499605, 967158727, 964737456, 962236409, 959656202, 956997441, 954260733, 951446675, 948555865, 945588890,
  942546339, 939428792, 936236825, 932971012, 929631921, 926220114, 922736152, 919180589, 915553977, 911856861,
  908089785, 904253286, 900347898, 896374152, 892332572, 888223681, 884047997, 879806034, 875498301, 871125303,
  866687545, 862185522, 857619730, 852990660, 848298797, 843544626, 838728625, 833851269, 828913032, 823914381,
  818855781, 813737693, 808560575, 803324880, 798031060, 792679561, 787270828, 781805299, 776283414, 770705604,
  765072300, 759383929, 753640914, 747843677, 742046440, 736249203, 730451966, 724654729, 718857492, 713060255,
  707263018, 701465781, 695668544, 689871307, 684074070, 678276833, 672479596, 666682359, 660885122, 655087885,
  649290648, 643493411, 637696174, 631898937, 626101700, 620304463, 614507226, 608709989, 602912752, 597115514,
  591318276, 585521038, 579723800, 573926562, 568129324, 562332086, 556534848, 550737610, 544940372, 539143134,
  533345896, 527548658, 521751420, 515954182, 510156944, 504359706, 498562468, 492765230, 486967992, 481170754,
  475373516, 469576278, 463779040, 457981802, 452184564, 446387326, 440590088, 434792850, 428995612, 423198374,
  417401136, 411603898, 405806660, 400009422, 394212184, 388414946, 382617708, 376820470, 371023232, 365225994,
  359428756, 353631518, 347834280, 342037042, 336239804, 330442566, 324645328, 318848090, 313050852, 307253614,
  301456376, 295659138, 289861900, 284064662, 278267424, 272470186, 266672948, 260875710, 255078472, 249281234,
  243483996, 237686758, 231889520, 226092282, 220295044, 214497806, 208700568, 202903330, 197106092, 191308854,
  185511616, 179714378, 173917140, 168119902, 162322664, 156525426, 150728188, 144930950, 139133712, 133336474,
  127539236, 121741998, 115944760, 110147522, 104350284, 98553046, 92755808, 86958570, 81161332, 75364094,
  69566856, 63769618, 57972380, 52175142, 46377904, 40580666, 34783428, 28986190, 23188952, 17391714,
  11594476, 5797238, 0]

private def u130 : List Nat :=
[0, 120753008, 240789638, 360110078, 478714512, 596603117, 713776067, 830233529, 945975666, 1061002635,
  1175314585, 1288911662, 1401794005, 1513961745, 1625415005, 1736153898, 1846178529, 1955488992, 2064085373, 2171967746,
  2279136174, 2385590708, 2491331388, 2596358242, 2700671284, 2804270515, 2907155923, 3009327482, 3110785150, 3211528868,
  3311558563, 3410874143, 3509475499, 3607362504, 3704535012, 3800992857, 3896735854, 3991763795, 4086076451, 4179673570,
  4272554877, 4364720072, 4456168829, 4546900796, 4636915594, 4726212814, 4814792019, 4902652740, 4989794478, 5076216698,
  5161918831, 5246900271, 5331160373, 5414698453, 5497513783, 5579605593, 5660973065, 5741615334, 5821531484, 5900720543,
  5979181482, 6056913213, 6133914582, 6210184366, 6285721269, 6360523917, 6434590851, 6507920519, 6580511271, 6652361345,
  6723468860, 6793831798, 6863447991, 6932315094, 7000430552, 7067796488, 7134415070, 7200288347, 7265418204, 7329806574,
  7393455353, 7456367120, 7518543094, 7579985100, 7640694929, 7700674332, 7759925024, 7818448682, 7876246946, 7933321419,
  7989673621, 8045305080, 8100217286, 8154411691, 8207889710, 8260652720, 8312702012, 8364038886, 8414664605, 8464580394,
  8513787438, 8562286834, 8610079690, 8657167075, 8703550019, 8749229512, 8794206505, 8838481909, 8882056593, 8924931335,
  8967106924, 9008584108, 9049363596, 9089446053, 9128832102, 9167523001, 9205520523, 9242825032, 9279436965, 9315356597,
  9350584161, 9385119962, 9418964141, 9452116793, 9484578698, 9516349852, 9547430203, 9577819651, 9607518048, 9636525196,
  9664840848, 9692464836, 9719396810, 9745636367, 9771183050, 9796036487, 9820196112, 9843661304, 9866431527, 9888506044,
  9909884501, 9930566186, 9950550176, 9969835486, 9988421066, 10006305802, 10023488673, 10039968430, 10055743752, 10070813249,
  10085175458, 10098829013, 10111772298, 10124003617, 10135521195, 10146323436, 10156408533, 10165774191, 10174418442, 10182339132,
  10189533837, 10196000351, 10201736021, 10206738488, 10211004839, 10214532346, 10217318080, 10219358975, 10220651867, 10221193428,
  10220980161, 10220008450, 10218274525, 10215774456, 10212504161, 10208459342, 10203635701, 10198028550, 10191632990, 10184443902,
  10176455932, 10167663473, 10158060656, 10147641321, 10136399006, 10124326920, 10111418005, 10097664705, 10083059045, 10067592598,
  10051256435, 10034041075, 10015936430, 9996931732, 9977015483, 9956175265, 9934397671, 9911668152, 9887970810, 9863288159,
  9837600758, 9810886763, 9783121263, 9754274562, 9724952212, 9695162136, 9664890955, 9634119685, 9602856267, 9571097820,
  9538935040, 9506193626, 9472953865, 9439212744, 9404967211, 9370214171, 9334950485, 9299172971, 9262878404, 9226057608,
  9188713171, 9150841725, 9112439852, 9073504085, 9034030905, 8994010549, 8953445590, 8912332347, 8870667094, 8828446023,
  8785658811, 8742308019, 8698389681, 8653899743, 8608834096, 8563188565, 8516958906, 8470140804, 8422722944, 8374707799,
  8326090831, 8276867421, 8227032869, 8176582394, 8125598902, 8074150771, 8022056663, 7969326190, 7915939073, 7861889812,
  7807188193, 7751813129, 7695758827, 7639114403, 7581778665, 7523745432, 7465008428, 7405561215, 7345397238, 7284509820,
  7222909258, 7160571389, 7097489092, 7033655051, 6969079821, 6903737722, 6837620963, 6770740253, 6703068654, 6634655359,
  6565453509, 6495434848, 6424590371, 6352910800, 6280386639, 6207028998, 6132806966, 6057710261, 5981728343, 5904850331,
  5827087537, 5748405947, 5668793704, 5588238620, 5506762437, 5424336005, 5340893941, 5256476793, 5171058089, 5084600714,
  4997130527, 4908587368, 4819006661, 4728314011, 4636530619, 4543627693, 4449584410, 4354384861, 4258004771, 4160418664,
  4061607643, 3961548073, 3860215454, 3757586062, 3653627586, 3548335990, 3441655943, 3333555616, 3224001451, 3112957714,
  3000386210, 2886247159, 2770497007, 2653090327, 2533977781, 2413117923, 2290438889, 2165878881, 2039370870, 1910841335,
  1780209585, 1647387196, 1512275606, 1374769255, 1234737048, 1092038020, 946510069, 797963609, 646176120, 490875940,
  331731292, 168321709, 0]

private def c172_out : List Nat :=
[0, 100164180, 199724798, 298682992, 397039855, 494796489, 591953978, 688513389, 784475769, 879842122,
  974613408, 1068790622, 1162374795, 1255366832, 1347767593, 1439578028, 1530799043, 1621431552, 1711476592, 1800934984,
  1889807503, 1978094934, 2065798102, 2152917754, 2239454621, 2325409413, 2410782823, 2495575524, 2579788202, 2663421523,
  2746476103, 2828952541, 2910851446, 2992173409, 3072919062, 3153088957, 3232683533, 3311703270, 3390148631, 3468020602,
  3545319151, 3622044712, 3698197700, 3773778508, 3848787511, 3923225062, 3997091494, 4070387119, 4143112194, 4215266990,
  4286851755, 4357866718, 4428312086, 4498188043, 4567494716, 4636232246, 4704400753, 4772000333, 4839031059, 4905492945,
  4971386019, 5036710286, 5101465727, 5165652300, 5229269938, 5292318550, 5354798021, 5416708170, 5478048832, 5538819816,
  5599020906, 5658651859, 5717712406, 5776202762, 5834123537, 5891474285, 5948254617, 6004464028, 6060101986, 6115168017,
  6169661527, 6223581893, 6276929014, 6329702199, 6381900727, 6433523845, 6484570765, 6535040666, 6584932694, 6634246059,
  6682979836, 6731133062, 6778704739, 6825693934, 6872099572, 6917920539, 6963155788, 7007804122, 7051864638, 7095336164,
  7138217372, 7180506889, 7222203296, 7263305126, 7303810986, 7343719311, 7383028485, 7421736840, 7459842655, 7497344285,
  7534239895, 7570527594, 7606205428, 7641271584, 7675724088, 7709560597, 7742779018, 7775377116, 7807352453, 7838702756,
  7869425414, 7899518039, 7928977822, 7957802094, 7985988035, 8013532719, 8040433146, 8066686190, 8092288595, 8117237016,
  8141527988, 8165157924, 8188123119, 8210419702, 8232043801, 8252991244, 8273257698, 8292838660, 8311729444, 8329925170,
  8347420754, 8364210888, 8380290029, 8395652381, 8410291938, 8424202311, 8437376788, 8449808305, 8461489411, 8472412227,
  8482568405, 8491949070, 8500544783, 8508345395, 8515339992, 8521516778, 8526862916, 8531364342, 8535005482, 8537768903,
  8539634787, 8540579294, 8541139436, 8541313509, 8541099781, 8540496512, 8539563541, 8538328114, 8536695809, 8534664824,
  8532229071, 8529390974, 8526148674, 8522500290, 8518443923, 8513973264, 8509090765, 8503794466, 8498082384, 8491952518,
  8485398323, 8478413169, 8471004098, 8463178237, 8454914975, 8446207453, 8437072218, 8427502379, 8417500474, 8407088194,
  8396229763, 8384918037, 8373155508, 8360949603, 8348288117, 8335168620, 8321588644, 8307545711, 8293037301, 8278065968,
  8262629164, 8246719135, 8230333225, 8213474022, 8196138837, 8178335591, 8160050901, 8141265781, 8121988169, 8102215182,
  8082037512, 8061280856, 8040025498, 8018268422, 7996006573, 7973236852, 7949956118, 7926161186, 7901848827, 7877009862,
  7851646876, 7825756497, 7799335304, 7772379826, 7744886541, 7716845682, 7688259818, 7659125264, 7629438291, 7599195087,
  7568385325, 7537011561, 7505069827, 7472556062, 7439466154, 7405795924, 7371541123, 7336697431, 7301253528, 7265211884,
  7228567955, 7191317117, 7153454665, 7114975812, 7075963459, 7036485979, 6996362027, 6955601211, 6914183245, 6872102623,
  6829369126, 6785961660, 6741874425, 6697196531, 6651826779, 6605758981, 6558986854, 6511503953, 6463303715, 6414379454,
  6364741461, 6314365565, 6263244635, 6211371347, 6158756247, 6105373646, 6051215744, 5996293239, 5940579184, 5884122762,
  5826877102, 5768813939, 5709924255, 5650198761, 5589627949, 5528222916, 5465952738, 5402807120, 5338775507, 5273847004,
  5208032908, 5141299189, 5073633975, 5005025061, 4935494171, 4865012136, 4793513555, 4721038956, 4647561846, 4573045088,
  4497514519, 4420909954, 4343266793, 4264510615, 4184662592, 4103693905, 4021583699, 3938316033, 3853866599, 3768209884,
  3681326952, 3593194128, 3503786869, 3413081405, 3321045375, 3227674690, 3132913962, 3036731302, 2939093084, 2839963504,
  2739304288, 2637075572, 2533233708, 2427733168, 2320524501, 2211566134, 2100786063, 1988122332, 1873507733, 1756868540,
  1638123827, 1517184893, 1393952851, 1268321750, 1140160019, 1009326095, 875657108, 738962450, 599018167, 455550451,
  308223941, 156611009, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 332 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 202 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 58464993 58918210 1000000 tailC_130_1024 202 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 115183682299 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    115183682299 * 453217 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 332, (runPrimalTours 332 130 1024 40 (gsInitList180 332)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 332) (b := 130) (epsP := 1024) (s_sub_b := 202) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 58464993) (bp := 58918210) (p := 453217) (q := 1000000)
    (D := 1000000000) (A := 115183682299) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 332 172 44000 12 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 160) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 332 W14_D_FIN W14_EPS_172 (runCone 332 w14OuterCone c172_out) = 100164178 := by
  change gsClosingVal 332 172 44000 c172_out = 100164178
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 100164178 D24 (19789499 * 19789499) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 332 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 332 332 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 332 332 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 332, (gsSchedUQ24_180 332 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 332 w14OuterStages = (runPrimalTours 332 172 W14_EPS_172 12 (runPrimalTours 332 130 W14_EPS_PRE 40 (gsInitList180 332))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 332 w14OuterStages = (runPrimalTours 332 172 44000 12 (runPrimalTours 332 130 1024 40 (gsInitList180 332))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 12 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 332 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 332) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 332) (le_refl 332)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 332) (le_refl 332)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 100164178 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 332 W14_D_FIN W14_EPS_172
            (runCone 332 w14OuterCone (gsSchedUQ24_180 332 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 332 W14_D_FIN W14_EPS_172 (runCone 332 w14OuterCone c172_out) := hmono_n
      _ = 100164178 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((100164178 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((19789499 * 19789499 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
