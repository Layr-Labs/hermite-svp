import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 337` Hermite Multiplier (`gamma = 20707464 / 1000000 = 20.707464`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x12` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `101686511` (`gamma_exact = 20.707463 <= 20.707464`).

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
def W14_GAMMA_NUM : Nat := 20707464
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
[0, 848698368, 1692344960, 2530939776, 3364482816, 4192974080, 5016413568, 5834801280, 6648137216, 7456421376,
  8259653760, 9057834368, 9850963200, 10639040256, 11422065536, 12200039040, 12972960768, 13740830720, 14503648896, 15261415296,
  16014129920, 16761792768, 17504403840, 18241963136, 18974470656, 19701926400, 20424330368, 21141682560, 21853982976, 22561231616,
  23263428480, 23960573568, 24652666880, 25339708416, 26021698176, 26698636160, 27370522368, 28037356800, 28699139456, 29355870336,
  30007549440, 30654176768, 31295752320, 31932276096, 32563748096, 33190168320, 33811536768, 34427853440, 35039118336, 35645331456,
  36246492800, 36842602368, 37433660160, 38019666176, 38600620416, 39176522880, 39747373568, 40313172480, 40873919616, 41429614976,
  41980258560, 42525850368, 43066390400, 43601878656, 44132315136, 44657699840, 45178032768, 45693313920, 46203543296, 46708720896,
  47208846720, 47703920768, 48193943040, 48678913536, 49158832256, 49633699200, 50103514368, 50568277760, 51027989376, 51482649216,
  51932257280, 52376813568, 52816318080, 53250770816, 53680171776, 54104520960, 54523818368, 54938064000, 55347257856, 55751399936,
  56150490240, 56544528768, 56933515520, 57317450496, 57696333696, 58070165120, 58438944768, 58802672640, 59161348736, 59514973056,
  59863545600, 60207066368, 60545535360, 60878952576, 61207318016, 61530631680, 61848893568, 62162103680, 62470262016, 62773368576,
  63071423360, 63364426368, 63652377600, 63935277056, 64213124736, 64485920640, 64753664768, 65016357120, 65273997696, 65526586496,
  65774123520, 66016608768, 66254042240, 66486423936, 66713753856, 66936032000, 67153258368, 67365432960, 67572555776, 67774626816,
  67971646080, 68163613568, 68350529280, 68532393216, 68709205376, 68880965760, 69047674368, 69209331200, 69365936256, 69517489536,
  69663991040, 69805440768, 69941838720, 70073184896, 70199479296, 70320721920, 70436912768, 70548051840, 70654139136, 70755174656,
  70851158400, 70942090368, 71027970560, 71108798976, 71184575616, 71255300480, 71320973568, 71381594880, 71437164416, 71487682176,
  71533148160, 71573562368, 71608924800, 71639235456, 71664494336, 71684701440, 71699856768, 71709960320, 71715012096, 71715012096,
  71709960320, 71699856768, 71684701440, 71664494336, 71639235456, 71608924800, 71573562368, 71533148160, 71487682176, 71437164416,
  71381594880, 71320973568, 71255300480, 71184575616, 71108798976, 71027970560, 70942090368, 70851158400, 70755174656, 70654139136,
  70548051840, 70436912768, 70320721920, 70199479296, 70073184896, 69941838720, 69805440768, 69663991040, 69517489536, 69365936256,
  69209331200, 69047674368, 68880965760, 68709205376, 68532393216, 68350529280, 68163613568, 67971646080, 67774626816, 67572555776,
  67365432960, 67153258368, 66936032000, 66713753856, 66486423936, 66254042240, 66016608768, 65774123520, 65526586496, 65273997696,
  65016357120, 64753664768, 64485920640, 64213124736, 63935277056, 63652377600, 63364426368, 63071423360, 62773368576, 62470262016,
  62162103680, 61848893568, 61530631680, 61207318016, 60878952576, 60545535360, 60207066368, 59863545600, 59514973056, 59161348736,
  58802672640, 58438944768, 58070165120, 57696333696, 57317450496, 56933515520, 56544528768, 56150490240, 55751399936, 55347257856,
  54938064000, 54523818368, 54104520960, 53680171776, 53250770816, 52816318080, 52376813568, 51932257280, 51482649216, 51027989376,
  50568277760, 50103514368, 49633699200, 49158832256, 48678913536, 48193943040, 47703920768, 47208846720, 46708720896, 46203543296,
  45693313920, 45178032768, 44657699840, 44132315136, 43601878656, 43066390400, 42525850368, 41980258560, 41429614976, 40873919616,
  40313172480, 39747373568, 39176522880, 38600620416, 38019666176, 37433660160, 36842602368, 36246492800, 35645331456, 35039118336,
  34427853440, 33811536768, 33190168320, 32563748096, 31932276096, 31295752320, 30654176768, 30007549440, 29355870336, 28699139456,
  28037356800, 27370522368, 26698636160, 26021698176, 25339708416, 24652666880, 23960573568, 23263428480, 22561231616, 21853982976,
  21141682560, 20424330368, 19701926400, 18974470656, 18241963136, 17504403840, 16761792768, 16014129920, 15261415296, 14503648896,
  13740830720, 12972960768, 12200039040, 11422065536, 10639040256, 9850963200, 9057834368, 8259653760, 7456421376, 6648137216,
  5834801280, 5016413568, 4192974080, 3364482816, 2530939776, 1692344960, 848698368, 0]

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
[0, 122514332, 244311299, 365391104, 485753949, 605400031, 724329544, 842542680, 960039626, 1076820565,
  1192885676, 1308235131, 1422869099, 1536787742, 1649991217, 1762479673, 1874253256, 1985312105, 2095656351, 2205286117,
  2314201516, 2422402653, 2529889622, 2636662509, 2742721388, 2848066321, 2952697360, 3056614546, 3159817906, 3262307454,
  3364083191, 3465145105, 3565493170, 3665127343, 3764047567, 3862253768, 3959745854, 4056523716, 4152587227, 4247936241,
  4342570592, 4436490095, 4529694542, 4622183704, 4713957329, 4805015142, 4895356843, 4984982106, 5073890579, 5162081883,
  5249555609, 5336311320, 5422348547, 5507666791, 5592265517, 5676144156, 5759302102, 5841738710, 5923453296, 6004445132,
  6084713448, 6164257426, 6243076201, 6321168857, 6398534422, 6475171867, 6551080104, 6626257979, 6700704269, 6774417678,
  6847396832, 6919640272, 6991146446, 7061913704, 7131940284, 7201224304, 7269763748, 7337556447, 7404600056, 7470892020,
  7536434462, 7601229550, 7665279333, 7728585696, 7791150572, 7852975857, 7914064130, 7974416610, 8034035122, 8092921457,
  8151077366, 8208504564, 8265204728, 8321179498, 8376430477, 8430959185, 8484767150, 8537855861, 8590226772, 8641881297,
  8692820813, 8743046610, 8792559990, 8841362215, 8889454510, 8936838060, 8983513962, 9029483324, 9074747215, 9119306665,
  9163162664, 9206316163, 9248768073, 9290519263, 9331570511, 9371922606, 9411576296, 9450532290, 9488791252, 9526353807,
  9563221212, 9599395240, 9634876255, 9669664693, 9703760831, 9737164901, 9769877208, 9801897893, 9833227051, 9863865462,
  9893813122, 9923069979, 9951635933, 9979510836, 10006694490, 10033186647, 10058987141, 10084095621, 10108511684, 10132234873,
  10155264816, 10177600947, 10199242645, 10220189374, 10240440397, 10259995360, 10278853551, 10297014047, 10314475863, 10331237949,
  10347299191, 10362658568, 10377314831, 10391266659, 10404512662, 10417051377, 10428881438, 10440001229, 10450409054, 10460103137,
  10469081884, 10477343487, 10484885650, 10491706407, 10497803603, 10503174814, 10507817834, 10511730010, 10514908983, 10517351840,
  10519055853, 10520018093, 10520235494, 10519704892, 10518422959, 10516386198, 10513590993, 10510033574, 10505710011, 10500616222,
  10494747909, 10488100774, 10480670129, 10472451074, 10463438492, 10453627028, 10443011075, 10431584764, 10419341935, 10406276126,
  10392380546, 10377648137, 10362071343, 10345642189, 10328352248, 10310192591, 10291153737, 10271225598, 10250397406, 10228657663,
  10205993951, 10182392863, 10157839849, 10132319013, 10105812868, 10078301973, 10049764484, 10020175490, 9989505294, 9958359450,
  9926745880, 9894651205, 9862056441, 9828969529, 9795387588, 9761401314, 9726836406, 9691773151, 9656208536, 9620139509,
  9583562974, 9546475794, 9508874786, 9470756725, 9432112435, 9392944504, 9353249564, 9313024197, 9272264936, 9230968262,
  9189124412, 9146735959, 9103799222, 9060310475, 9016265910, 8971655204, 8926480918, 8880739086, 8834425654, 8787536513,
  8740067488, 8692014335, 8643372738, 8594131384, 8544292745, 8493852283, 8442805379, 8391147333, 8338873364, 8286066378,
  8232794753, 8178877151, 8124323184, 8069112573, 8013239818, 7956714705, 7899516147, 7841638351, 7783170433, 7724011201,
  7664154474, 7603593976, 7542323269, 7480335798, 7417624886, 7354200830, 7290039467, 7225133676, 7159476141, 7093077417,
  7025911823, 6957971570, 6889267366, 6819772273, 6749535484, 6678510140, 6606667985, 6534000014, 6460496949, 6386149294,
  6310968159, 6234922633, 6158002434, 6080197022, 6001495516, 5921909228, 5841404144, 5759968407, 5677589829, 5594290152,
  5510040226, 5424774668, 5338534026, 5251291828, 5163010959, 5073717278, 4983350625, 4891946424, 4799430280, 4705823394,
  4611096974, 4515230197, 4418207153, 4320003569, 4220593968, 4119959453, 4018076389, 3914920276, 3810467390, 3704685420,
  3597570330, 3489066789, 3379142968, 3267765309, 3154898078, 3040503080, 2924540535, 2806966888, 2687736714, 2566800674,
  2444117322, 2319614794, 2193231292, 2064899787, 1934546757, 1802091513, 1667445630, 1530510546, 1391180701, 1249325000,
  1104802478, 957451033, 807081079, 653470095, 496346421, 335378279, 170145202, 0]

private def eVec130 : List Nat :=
[0, 16559812, 32986275, 49278883, 65437147, 81460592, 97348761, 113101208, 128717505, 144197238,
  159540007, 174745427, 189813125, 204742743, 219533938, 234186380, 248699750, 263073744, 277308071, 291402453,
  305356623, 319170327, 332843324, 346375385, 359766291, 373015838, 386123830, 399090084, 411914429, 424596703,
  437136757, 449534452, 461789658, 473902257, 485872142, 497699214, 509383386, 520924579, 532322724, 543577763,
  554689646, 565658333, 576483792, 587166000, 597704945, 608100622, 618353033, 628462192, 638428118, 648250841,
  657930396, 667466828, 676860191, 686110542, 695217951, 704182491, 713004246, 721683305, 730219763, 738613725,
  746865301, 754974608, 762941769, 770766915, 778450182, 785991713, 793391658, 800650171, 807767413, 814743552,
  821578761, 828273218, 834827106, 841240617, 847513944, 853647288, 859640855, 865494856, 871209505, 876785024,
  882222482, 887522943, 892687459, 897717076, 902612833, 907375758, 912006874, 916507195, 920877726, 925119466,
  929233406, 933220528, 937081809, 940818216, 944430710, 947920244, 951287764, 954534208, 957660508, 960667588,
  963556365, 966327749, 968982643, 971521944, 973946540, 976257313, 978455140, 980540889, 982515422, 984379595,
  986134256, 987780249, 989318409, 990749564, 992074540, 993294152, 994409211, 995420520, 996328879, 997135079,
  997839906, 998444140, 998948554, 999353916, 999660989, 999870528, 999983283, 1000000000, 999921417, 999748266,
  999481276, 999121168, 998668659, 998124459, 997489273, 996763802, 995948740, 995044776, 994052594, 992972873,
  991806286, 990553501, 989215181, 987791984, 986284564, 984693568, 983019638, 981263413, 979425526, 977506605,
  975507274, 973428150, 971269849, 969032977, 966718141, 964325940, 961856969, 959311819, 956691075, 953995319,
  951225128, 948381074, 945463727, 942473649, 939411400, 936277535, 933072606, 929797158, 926451734, 923036873,
  919553108, 916000970, 912380985, 908693674, 904939555, 901119143, 897232947, 893281473, 889265224, 885184697,
  881040388, 876832786, 872562379, 868229649, 863835077, 859379137, 854862303, 850285042, 845647819, 840951095,
  836195328, 831380973, 826508480, 821578295, 816590864, 811546626, 806446018, 801289474, 796077425, 790810296,
  785488513, 780112494, 774682658, 769199419, 763663186, 758074369, 752433370, 746740593, 740996435, 735252277,
  729508119, 723763961, 718019803, 712275645, 706531487, 700787329, 695043171, 689299013, 683554855, 677810697,
  672066539, 666322381, 660578223, 654834065, 649089907, 643345749, 637601591, 631857433, 626113275, 620369117,
  614624959, 608880801, 603136643, 597392485, 591648327, 585904169, 580160011, 574415853, 568671695, 562927537,
  557183379, 551439221, 545695063, 539950905, 534206747, 528462589, 522718431, 516974273, 511230115, 505485957,
  499741799, 493997641, 488253483, 482509325, 476765167, 471021009, 465276851, 459532693, 453788535, 448044377,
  442300219, 436556061, 430811903, 425067745, 419323587, 413579429, 407835271, 402091113, 396346955, 390602797,
  384858639, 379114481, 373370323, 367626165, 361882007, 356137849, 350393691, 344649533, 338905375, 333161217,
  327417059, 321672901, 315928743, 310184585, 304440427, 298696268, 292952109, 287207950, 281463791, 275719632,
  269975473, 264231314, 258487155, 252742996, 246998837, 241254678, 235510519, 229766360, 224022201, 218278042,
  212533883, 206789724, 201045565, 195301406, 189557247, 183813088, 178068929, 172324770, 166580611, 160836452,
  155092293, 149348134, 143603975, 137859816, 132115657, 126371498, 120627339, 114883180, 109139021, 103394862,
  97650703, 91906544, 86162385, 80418226, 74674067, 68929908, 63185749, 57441590, 51697431, 45953272,
  40209113, 34464954, 28720795, 22976636, 17232477, 11488318, 5744159, 0]

private def u130 : List Nat :=
[0, 122514333, 244311300, 365391105, 485753950, 605400032, 724329545, 842542681, 960039627, 1076820566,
  1192885677, 1308235132, 1422869100, 1536787743, 1649991218, 1762479674, 1874253257, 1985312106, 2095656352, 2205286118,
  2314201517, 2422402654, 2529889623, 2636662510, 2742721389, 2848066322, 2952697361, 3056614547, 3159817907, 3262307455,
  3364083192, 3465145106, 3565493171, 3665127344, 3764047568, 3862253769, 3959745855, 4056523717, 4152587228, 4247936242,
  4342570593, 4436490096, 4529694543, 4622183705, 4713957330, 4805015143, 4895356844, 4984982107, 5073890580, 5162081884,
  5249555610, 5336311321, 5422348548, 5507666792, 5592265518, 5676144157, 5759302103, 5841738711, 5923453297, 6004445133,
  6084713449, 6164257427, 6243076202, 6321168858, 6398534423, 6475171868, 6551080105, 6626257980, 6700704270, 6774417679,
  6847396833, 6919640273, 6991146447, 7061913705, 7131940285, 7201224305, 7269763749, 7337556448, 7404600057, 7470892021,
  7536434463, 7601229551, 7665279334, 7728585697, 7791150573, 7852975858, 7914064131, 7974416611, 8034035123, 8092921458,
  8151077367, 8208504565, 8265204729, 8321179499, 8376430478, 8430959186, 8484767151, 8537855862, 8590226773, 8641881298,
  8692820814, 8743046611, 8792559991, 8841362216, 8889454511, 8936838061, 8983513963, 9029483325, 9074747216, 9119306666,
  9163162665, 9206316164, 9248768074, 9290519264, 9331570512, 9371922607, 9411576297, 9450532291, 9488791253, 9526353808,
  9563221213, 9599395241, 9634876256, 9669664694, 9703760832, 9737164902, 9769877209, 9801897894, 9833227052, 9863865463,
  9893813123, 9923069980, 9951635934, 9979510837, 10006694491, 10033186648, 10058987142, 10084095622, 10108511685, 10132234874,
  10155264817, 10177600948, 10199242646, 10220189375, 10240440398, 10259995361, 10278853552, 10297014048, 10314475864, 10331237950,
  10347299192, 10362658569, 10377314832, 10391266660, 10404512663, 10417051378, 10428881439, 10440001230, 10450409055, 10460103138,
  10469081885, 10477343488, 10484885651, 10491706408, 10497803604, 10503174815, 10507817835, 10511730011, 10514908984, 10517351841,
  10519055854, 10520018094, 10520235495, 10519704893, 10518422960, 10516386199, 10513590994, 10510033575, 10505710012, 10500616223,
  10494747910, 10488100775, 10480670130, 10472451075, 10463438493, 10453627029, 10443011076, 10431584765, 10419341936, 10406276127,
  10392380547, 10377648138, 10362071344, 10345642190, 10328352249, 10310192592, 10291153738, 10271225599, 10250397407, 10228657664,
  10205993952, 10182392864, 10157839850, 10132319014, 10105812869, 10078301974, 10049764485, 10020175491, 9989505295, 9958359451,
  9926745881, 9894651206, 9862056442, 9828969530, 9795387589, 9761401315, 9726836407, 9691773152, 9656208537, 9620139510,
  9583562975, 9546475795, 9508874787, 9470756726, 9432112436, 9392944505, 9353249565, 9313024198, 9272264937, 9230968263,
  9189124413, 9146735960, 9103799223, 9060310476, 9016265911, 8971655205, 8926480919, 8880739087, 8834425655, 8787536514,
  8740067489, 8692014336, 8643372739, 8594131385, 8544292746, 8493852284, 8442805380, 8391147334, 8338873365, 8286066379,
  8232794754, 8178877152, 8124323185, 8069112574, 8013239819, 7956714706, 7899516148, 7841638352, 7783170434, 7724011202,
  7664154475, 7603593977, 7542323270, 7480335799, 7417624887, 7354200831, 7290039468, 7225133677, 7159476142, 7093077418,
  7025911824, 6957971571, 6889267367, 6819772274, 6749535485, 6678510141, 6606667986, 6534000015, 6460496950, 6386149295,
  6310968160, 6234922634, 6158002435, 6080197023, 6001495517, 5921909229, 5841404145, 5759968408, 5677589830, 5594290153,
  5510040227, 5424774669, 5338534027, 5251291829, 5163010960, 5073717279, 4983350626, 4891946425, 4799430281, 4705823395,
  4611096975, 4515230198, 4418207154, 4320003570, 4220593969, 4119959454, 4018076390, 3914920277, 3810467391, 3704685421,
  3597570331, 3489066790, 3379142969, 3267765310, 3154898079, 3040503081, 2924540536, 2806966889, 2687736715, 2566800675,
  2444117323, 2319614795, 2193231293, 2064899788, 1934546758, 1802091514, 1667445631, 1530510547, 1391180702, 1249325001,
  1104802479, 957451034, 807081080, 653470096, 496346422, 335378280, 170145203, 0]

private def c172_out : List Nat :=
[0, 101686514, 202763540, 303232303, 403093987, 502349782, 601000861, 699048379, 796493472, 893337235,
  989580769, 1085225158, 1180271468, 1274720747, 1368574000, 1461832186, 1554496300, 1646567373, 1738046309, 1828933969,
  1919231303, 2008939217, 2098058626, 2186590565, 2274535856, 2361895274, 2448669604, 2534859671, 2620466222, 2705489988,
  2789931679, 2873791988, 2957071589, 3039771166, 3121891386, 3203432865, 3284396202, 3364782006, 3444590868, 3523823420,
  3602480214, 3680561688, 3758068324, 3835000584, 3911359454, 3987144902, 4062357362, 4136997248, 4211064955, 4284560857,
  4357485307, 4429838638, 4501621162, 4572833136, 4643474830, 4713546494, 4783048356, 4851980623, 4920343479, 4988137051,
  5055361480, 5122016885, 5188103363, 5253620988, 5318569773, 5382949746, 5446760912, 5510003252, 5572676724, 5634781261,
  5696316772, 5757283142, 5817680190, 5877507750, 5936765633, 5995453621, 6053571472, 6111118917, 6168096171, 6224503845,
  6280341491, 6335608721, 6390305031, 6444429887, 6497982816, 6550963225, 6603370490, 6655204509, 6706464593, 6757150020,
  6807260036, 6856793854, 6905750654, 6954129581, 7001929845, 7049150520, 7095790645, 7141849220, 7187325314, 7232217851,
  7276525716, 7320247863, 7363383096, 7405930510, 7447888935, 7489257042, 7530033458, 7570216763, 7609805491, 7648798249,
  7687193472, 7724989544, 7762184797, 7798777511, 7834766039, 7870148548, 7904923145, 7939087878, 7972640932, 8005580334,
  8037903741, 8069609060, 8100694056, 8131156292, 8160993493, 8190203050, 8218782573, 8246729254, 8274040424, 8300713263,
  8326744845, 8352132170, 8376872112, 8400961416, 8424396735, 8447174605, 8469291439, 8490743532, 8511527013, 8531638010,
  8551072351, 8569825703, 8587893563, 8605271245, 8621953869, 8637936351, 8653213383, 8667779422, 8681628672, 8694755127,
  8707152398, 8718813773, 8729732188, 8739900192, 8749309906, 8757952982, 8765820545, 8772903156, 8779190666, 8784672161,
  8789335845, 8793168881, 8796157205, 8798285243, 8799535562, 8799888344, 8799319749, 8798366789, 8797027760, 8795300930,
  8793184559, 8790738486, 8787989957, 8784844550, 8781300463, 8777351608, 8773000409, 8768245007, 8763083521, 8757514052,
  8751530291, 8745134690, 8738325289, 8731100105, 8723457137, 8715389840, 8706891583, 8697969410, 8688630447, 8678854082,
  8668633458, 8657985121, 8646902180, 8635387173, 8623461791, 8611090258, 8598265430, 8584989799, 8571270792, 8557096204,
  8542463605, 8527370527, 8511814492, 8495792980, 8479308545, 8462358639, 8444935508, 8427036496, 8408664191, 8389815904,
  8370499556, 8350701764, 8330403542, 8309612828, 8288326739, 8266635967, 8244366209, 8221597749, 8198327571, 8174552619,
  8150269796, 8125475960, 8100167926, 8074342465, 8047990398, 8021114310, 7993710828, 7965776533, 7937307953, 7908301565,
  7878747604, 7848648638, 7818000982, 7786800907, 7755044601, 7722721737, 7689834871, 7656380035, 7622353168, 7587750158,
  7552566825, 7516798922, 7480442128, 7443485123, 7405930377, 7367773346, 7329009406, 7289633852, 7249641897, 7209116442,
  7168125860, 7126488806, 7084214888, 7041283820, 6997690096, 6953443497, 6908522929, 6862922592, 6816731596, 6769848742,
  6722267842, 6673982613, 6624986610, 6575273270, 6524835907, 6473684812, 6421795813, 6369161781, 6315775391, 6261647189,
  6206751486, 6151080482, 6094644875, 6037417718, 5979448194, 5920689432, 5861113167, 5800710381, 5739471785, 5677387871,
  5614469736, 5550686455, 5486027735, 5420483020, 5354041415, 5286714217, 5218467396, 5149289080, 5079167064, 5008123072,
  4936127935, 4863116252, 4789128551, 4714138339, 4638108479, 4561064808, 4482947141, 4403790878, 4323521598, 4242160473,
  4159678684, 4076055376, 3991274608, 3905312072, 3818142255, 3729746221, 3640100295, 3549179934, 3456961368, 3363412236,
  3268528449, 3172254619, 3074558856, 2975407536, 2874764853, 2772592535, 2668850717, 2563495751, 2456482109, 2347760339,
  2237288870, 2124995697, 2010818863, 1894691162, 1776538866, 1656281051, 1533829015, 1409083871, 1281939668, 1152264835,
  1019917809, 884735720, 746527960, 605070575, 460089757, 311250145, 158124111, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 337 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 207 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 59894829 60359130 1000000 tailC_130_1024 207 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 118129245030 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    118129245030 * 464301 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 337, (runPrimalTours 337 130 1024 40 (gsInitList180 337)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 337) (b := 130) (epsP := 1024) (s_sub_b := 207) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 59894829) (bp := 60359130) (p := 464301) (q := 1000000)
    (D := 1000000000) (A := 118129245030) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 337 172 44000 12 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 165) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 337 W14_D_FIN W14_EPS_172 (runCone 337 w14OuterCone c172_out) = 101686511 := by
  change gsClosingVal 337 172 44000 c172_out = 101686511
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 101686511 D24 (20707464 * 20707464) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 337 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 337 337 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 337 337 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 337, (gsSchedUQ24_180 337 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 337 w14OuterStages = (runPrimalTours 337 172 W14_EPS_172 12 (runPrimalTours 337 130 W14_EPS_PRE 40 (gsInitList180 337))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 337 w14OuterStages = (runPrimalTours 337 172 44000 12 (runPrimalTours 337 130 1024 40 (gsInitList180 337))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 12 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 337 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 337) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 337) (le_refl 337)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 337) (le_refl 337)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 101686511 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 337 W14_D_FIN W14_EPS_172
            (runCone 337 w14OuterCone (gsSchedUQ24_180 337 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 337 W14_D_FIN W14_EPS_172 (runCone 337 w14OuterCone c172_out) := hmono_n
      _ = 101686511 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((101686511 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((20707464 * 20707464 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
