import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 306` Hermite Multiplier (`gamma = 15828528 / 1000000 = 15.828528`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x11` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `92671075` (`gamma_exact = 15.828518 <= 15.828528`).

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
def W14_GAMMA_NUM : Nat := 15828528
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 11 W14_EPS_172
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
[0, 770395840, 1535739904, 2296032192, 3051272704, 3801461440, 4546598400, 5286683584, 6021716992, 6751698624,
  7476628480, 8196506560, 8911332864, 9621107392, 10325830144, 11025501120, 11720120320, 12409687744, 13094203392, 13773667264,
  14448079360, 15117439680, 15781748224, 16441004992, 17095209984, 17744363200, 18388464640, 19027514304, 19661512192, 20290458304,
  20914352640, 21533195200, 22146985984, 22755724992, 23359412224, 23958047680, 24551631360, 25140163264, 25723643392, 26302071744,
  26875448320, 27443773120, 28007046144, 28565267392, 29118436864, 29666554560, 30209620480, 30747634624, 31280596992, 31808507584,
  32331366400, 32849173440, 33361928704, 33869632192, 34372283904, 34869883840, 35362432000, 35849928384, 36332372992, 36809765824,
  37282106880, 37749396160, 38211633664, 38668819392, 39120953344, 39568035520, 40010065920, 40447044544, 40878971392, 41305846464,
  41727669760, 42144441280, 42556161024, 42962828992, 43364445184, 43761009600, 44152522240, 44538983104, 44920392192, 45296749504,
  45668055040, 46034308800, 46395510784, 46751660992, 47102759424, 47448806080, 47789800960, 48125744064, 48456635392, 48782474944,
  49103262720, 49418998720, 49729682944, 50035315392, 50335896064, 50631424960, 50921902080, 51207327424, 51487700992, 51763022784,
  52033292800, 52298511040, 52558677504, 52813792192, 53063855104, 53308866240, 53548825600, 53783733184, 54013588992, 54238393024,
  54458145280, 54672845760, 54882494464, 55087091392, 55286636544, 55481129920, 55670571520, 55854961344, 56034299392, 56208585664,
  56377820160, 56542002880, 56701133824, 56855212992, 57004240384, 57148216000, 57287139840, 57421011904, 57549832192, 57673600704,
  57792317440, 57905982400, 58014595584, 58118156992, 58216666624, 58310124480, 58398530560, 58481884864, 58560187392, 58633438144,
  58701637120, 58764784320, 58822879744, 58875923392, 58923915264, 58966855360, 59004743680, 59037580224, 59065364992, 59088097984,
  59105779200, 59118408640, 59125986304, 59128512192, 59125986304, 59118408640, 59105779200, 59088097984, 59065364992, 59037580224,
  59004743680, 58966855360, 58923915264, 58875923392, 58822879744, 58764784320, 58701637120, 58633438144, 58560187392, 58481884864,
  58398530560, 58310124480, 58216666624, 58118156992, 58014595584, 57905982400, 57792317440, 57673600704, 57549832192, 57421011904,
  57287139840, 57148216000, 57004240384, 56855212992, 56701133824, 56542002880, 56377820160, 56208585664, 56034299392, 55854961344,
  55670571520, 55481129920, 55286636544, 55087091392, 54882494464, 54672845760, 54458145280, 54238393024, 54013588992, 53783733184,
  53548825600, 53308866240, 53063855104, 52813792192, 52558677504, 52298511040, 52033292800, 51763022784, 51487700992, 51207327424,
  50921902080, 50631424960, 50335896064, 50035315392, 49729682944, 49418998720, 49103262720, 48782474944, 48456635392, 48125744064,
  47789800960, 47448806080, 47102759424, 46751660992, 46395510784, 46034308800, 45668055040, 45296749504, 44920392192, 44538983104,
  44152522240, 43761009600, 43364445184, 42962828992, 42556161024, 42144441280, 41727669760, 41305846464, 40878971392, 40447044544,
  40010065920, 39568035520, 39120953344, 38668819392, 38211633664, 37749396160, 37282106880, 36809765824, 36332372992, 35849928384,
  35362432000, 34869883840, 34372283904, 33869632192, 33361928704, 32849173440, 32331366400, 31808507584, 31280596992, 30747634624,
  30209620480, 29666554560, 29118436864, 28565267392, 28007046144, 27443773120, 26875448320, 26302071744, 25723643392, 25140163264,
  24551631360, 23958047680, 23359412224, 22755724992, 22146985984, 21533195200, 20914352640, 20290458304, 19661512192, 19027514304,
  18388464640, 17744363200, 17095209984, 16441004992, 15781748224, 15117439680, 14448079360, 13773667264, 13094203392, 12409687744,
  11720120320, 11025501120, 10325830144, 9621107392, 8911332864, 8196506560, 7476628480, 6751698624, 6021716992, 5286683584,
  4546598400, 3801461440, 3051272704, 2296032192, 1535739904, 770395840, 0]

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
[0, 111672069, 222630246, 332874474, 442404678, 551220767, 659322633, 766710147, 873383165, 979341520,
  1084585026, 1189113476, 1292926641, 1396024270, 1498406087, 1600071792, 1701021059, 1801253536, 1900768843, 1999566573,
  2097646287, 2195007518, 2291649765, 2387572494, 2482775136, 2577257085, 2671017697, 2764056286, 2856372126, 2947964445,
  3038832427, 3128975206, 3218391865, 3307081433, 3395042882, 3482275123, 3568777001, 3654547295, 3739584708, 3823887866,
  3907455310, 3990285488, 4072376749, 4153727332, 4234335356, 4314198804, 4393315506, 4471683118, 4549299086, 4626165532,
  4702284624, 4777658410, 4852288777, 4926177657, 4999326946, 5071739223, 5143415706, 5214358222, 5284568560, 5354048472,
  5422799673, 5490823840, 5558122614, 5624697597, 5690550309, 5755682277, 5820094992, 5883789906, 5946768435, 6009031954,
  6070581755, 6131419139, 6191545368, 6250961666, 6309669219, 6367669124, 6424962489, 6481550384, 6537433838, 6592613841,
  6647091344, 6700867257, 6753942451, 6806317702, 6857993800, 6908971494, 6959251491, 7008834457, 7057721016, 7105912425,
  7153410456, 7200215475, 7246327917, 7291748059, 7336476132, 7380512442, 7423857130, 7466510292, 7508472707, 7549744371,
  7590325232, 7630215190, 7669414097, 7707921755, 7745737916, 7782862414, 7819294898, 7855034964, 7890082156, 7924436103,
  7958096238, 7991061939, 8023332672, 8054907698, 8085786664, 8115968859, 8145453359, 8174239178, 8202325267, 8229710512,
  8256393893, 8282374159, 8307649991, 8332219998, 8356082716, 8379236781, 8401680575, 8423412404, 8444430491, 8464733241,
  8484318848, 8503185015, 8521329776, 8538750976, 8555446191, 8571413214, 8586649394, 8601152371, 8614919231, 8627947247,
  8640233491, 8651774896, 8662568298, 8672610369, 8681897612, 8690426410, 8698192994, 8705193434, 8711423649, 8716879339,
  8721556208, 8725449566, 8728554515, 8730865936, 8732378475, 8733086526, 8732984218, 8732065392, 8730323587, 8727752011,
  8724343606, 8720090815, 8714985665, 8709019728, 8702184075, 8694469225, 8685865090, 8676360901, 8665945161, 8654605452,
  8642328368, 8629099358, 8614902526, 8599720385, 8583533493, 8566320007, 8548055017, 8528708825, 8508886985, 8488597419,
  8467826748, 8446555987, 8424793079, 8402535142, 8379872872, 8356631968, 8332892716, 8308652105, 8283907082, 8258654551,
  8232891374, 8206614370, 8179820312, 8152500026, 8124656099, 8096285162, 8067383799, 8037948542, 8007975871, 7977456025,
  7946391576, 7914778842, 7882614098, 7849893536, 7816606834, 7782756551, 7748338723, 7713349294, 7677784156, 7641639134,
  7604909985, 7567592392, 7529675041, 7491160406, 7452043948, 7412321048, 7371987006, 7331037041, 7289554059, 7247606438,
  7205012839, 7161782875, 7117896267, 7073347515, 7028146406, 6982271852, 6935718059, 6888574145, 6840738916, 6792206193,
  6742969698, 6693022995, 6642359528, 6590972619, 6538872566, 6486035207, 6432453420, 6378119889, 6323045168, 6267203578,
  6210587329, 6153207128, 6095036038, 6036123252, 5976421911, 5915903760, 5854559793, 5792380732, 5729357081, 5665499950,
  5600778428, 5535182233, 5468700825, 5401323323, 5333061039, 5263879958, 5193768225, 5122713651, 5050737978, 4977812056,
  4903870502, 4828953864, 4753035670, 4676078805, 4598109128, 4519066479, 4438986282, 4357794141, 4275511258, 4192108841,
  4107566068, 4021867028, 3934987448, 3846901851, 3757591339, 3667032278, 3575200169, 3482071286, 3387613320, 3291822233,
  3194642695, 3096042878, 2995989222, 2894445994, 2791374999, 2686736458, 2580486815, 2472580645, 2362968609, 2251609261,
  2138430737, 2023371238, 1906363737, 1787334711, 1666203471, 1542881591, 1417270511, 1289264669, 1158732971, 1025534453,
  889507011, 750461061, 608174081, 462374411, 312730272, 158821199, 0]

private def eVec130 : List Nat :=
[0, 19290433, 38392168, 57304617, 76027213, 94559408, 112900673, 131050501, 149008401, 166773902,
  184346553, 201725920, 218911586, 235903155, 252700245, 269302494, 285709556, 301921102, 317936819, 333756412,
  349379600, 364806120, 380035723, 395068176, 409903262, 424540779, 438980537, 453222365, 467266103, 481111607,
  494758745, 508207401, 521457472, 534508867, 547361509, 560015334, 572470291, 584726341, 596783457, 608641626,
  620300845, 631761124, 643022484, 654084958, 664948589, 675613433, 686079555, 696347032, 706415951, 716287841,
  725964216, 735446580, 744736425, 753835234, 762744474, 771465605, 780000074, 788349315, 796514755, 804497806,
  812299873, 819922346, 827366608, 834634030, 841725971, 848643782, 855388801, 861962359, 868365775, 874600356,
  880667402, 886568201, 892304032, 897876165, 903285858, 908534361, 913622914, 918552747, 923325081, 927941128,
  932402090, 936709160, 940863522, 944866350, 948718810, 952422058, 955977243, 959385504, 962647970, 965765763,
  968739996, 971571774, 974262191, 976812336, 979223287, 981496116, 983631884, 985631647, 987496449, 989227330,
  990825319, 992291439, 993626704, 994832121, 995908689, 996857398, 997679233, 998375168, 998946173, 999393209,
  999717229, 999919180, 1000000000, 999960621, 999801969, 999524959, 999130504, 998619506, 997992861, 997251460,
  996396185, 995427912, 994347510, 993155842, 991853764, 990442124, 988921767, 987293527, 985558235, 983716715,
  981769783, 979718251, 977562922, 975304596, 972944065, 970482114, 967919525, 965257071, 962495520, 959635635,
  956678172, 953623882, 950473509, 947227793, 943887467, 940453259, 936925891, 933306079, 929594535, 925791964,
  921899067, 917916538, 913845067, 909685338, 905438030, 901103816, 896683366, 892177342, 887586403, 882911201,
  878152386, 873310600, 868386481, 863380664, 858293775, 853126439, 847879276, 842552897, 837147914, 831664931,
  826104548, 820467360, 814753957, 808964927, 803100851, 797162306, 791149866, 785064098, 778978330, 772892562,
  766806794, 760721026, 754635258, 748549490, 742463722, 736377954, 730292186, 724206418, 718120650, 712034882,
  705949114, 699863346, 693777578, 687691810, 681606042, 675520274, 669434506, 663348738, 657262970, 651177202,
  645091434, 639005666, 632919898, 626834130, 620748362, 614662594, 608576826, 602491058, 596405290, 590319522,
  584233754, 578147986, 572062218, 565976450, 559890682, 553804914, 547719146, 541633378, 535547610, 529461842,
  523376074, 517290306, 511204538, 505118770, 499033002, 492947234, 486861466, 480775698, 474689930, 468604162,
  462518394, 456432626, 450346858, 444261090, 438175322, 432089554, 426003786, 419918018, 413832250, 407746482,
  401660714, 395574946, 389489178, 383403410, 377317642, 371231874, 365146106, 359060338, 352974570, 346888802,
  340803034, 334717266, 328631498, 322545730, 316459962, 310374194, 304288426, 298202658, 292116890, 286031122,
  279945354, 273859586, 267773818, 261688050, 255602282, 249516514, 243430746, 237344978, 231259210, 225173442,
  219087674, 213001906, 206916138, 200830370, 194744602, 188658834, 182573066, 176487298, 170401530, 164315762,
  158229994, 152144225, 146058456, 139972687, 133886918, 127801149, 121715380, 115629611, 109543842, 103458073,
  97372304, 91286535, 85200766, 79114997, 73029228, 66943459, 60857690, 54771921, 48686152, 42600383,
  36514614, 30428845, 24343076, 18257307, 12171538, 6085769, 0]

private def u130 : List Nat :=
[0, 111672070, 222630247, 332874475, 442404679, 551220768, 659322634, 766710148, 873383166, 979341521,
  1084585027, 1189113477, 1292926642, 1396024271, 1498406088, 1600071793, 1701021060, 1801253537, 1900768844, 1999566574,
  2097646288, 2195007519, 2291649766, 2387572495, 2482775137, 2577257086, 2671017698, 2764056287, 2856372127, 2947964446,
  3038832428, 3128975207, 3218391866, 3307081434, 3395042883, 3482275124, 3568777002, 3654547296, 3739584709, 3823887867,
  3907455311, 3990285489, 4072376750, 4153727333, 4234335357, 4314198805, 4393315507, 4471683119, 4549299087, 4626165533,
  4702284625, 4777658411, 4852288778, 4926177658, 4999326947, 5071739224, 5143415707, 5214358223, 5284568561, 5354048473,
  5422799674, 5490823841, 5558122615, 5624697598, 5690550310, 5755682278, 5820094993, 5883789907, 5946768436, 6009031955,
  6070581756, 6131419140, 6191545369, 6250961667, 6309669220, 6367669125, 6424962490, 6481550385, 6537433839, 6592613842,
  6647091345, 6700867258, 6753942452, 6806317703, 6857993801, 6908971495, 6959251492, 7008834458, 7057721017, 7105912426,
  7153410457, 7200215476, 7246327918, 7291748060, 7336476133, 7380512443, 7423857131, 7466510293, 7508472708, 7549744372,
  7590325233, 7630215191, 7669414098, 7707921756, 7745737917, 7782862415, 7819294899, 7855034965, 7890082157, 7924436104,
  7958096239, 7991061940, 8023332673, 8054907699, 8085786665, 8115968860, 8145453360, 8174239179, 8202325268, 8229710513,
  8256393894, 8282374160, 8307649992, 8332219999, 8356082717, 8379236782, 8401680576, 8423412405, 8444430492, 8464733242,
  8484318849, 8503185016, 8521329777, 8538750977, 8555446192, 8571413215, 8586649395, 8601152372, 8614919232, 8627947248,
  8640233492, 8651774897, 8662568299, 8672610370, 8681897613, 8690426411, 8698192995, 8705193435, 8711423650, 8716879340,
  8721556209, 8725449567, 8728554516, 8730865937, 8732378476, 8733086527, 8732984219, 8732065393, 8730323588, 8727752012,
  8724343607, 8720090816, 8714985666, 8709019729, 8702184076, 8694469226, 8685865091, 8676360902, 8665945162, 8654605453,
  8642328369, 8629099359, 8614902527, 8599720386, 8583533494, 8566320008, 8548055018, 8528708826, 8508886986, 8488597420,
  8467826749, 8446555988, 8424793080, 8402535143, 8379872873, 8356631969, 8332892717, 8308652106, 8283907083, 8258654552,
  8232891375, 8206614371, 8179820313, 8152500027, 8124656100, 8096285163, 8067383800, 8037948543, 8007975872, 7977456026,
  7946391577, 7914778843, 7882614099, 7849893537, 7816606835, 7782756552, 7748338724, 7713349295, 7677784157, 7641639135,
  7604909986, 7567592393, 7529675042, 7491160407, 7452043949, 7412321049, 7371987007, 7331037042, 7289554060, 7247606439,
  7205012840, 7161782876, 7117896268, 7073347516, 7028146407, 6982271853, 6935718060, 6888574146, 6840738917, 6792206194,
  6742969699, 6693022996, 6642359529, 6590972620, 6538872567, 6486035208, 6432453421, 6378119890, 6323045169, 6267203579,
  6210587330, 6153207129, 6095036039, 6036123253, 5976421912, 5915903761, 5854559794, 5792380733, 5729357082, 5665499951,
  5600778429, 5535182234, 5468700826, 5401323324, 5333061040, 5263879959, 5193768226, 5122713652, 5050737979, 4977812057,
  4903870503, 4828953865, 4753035671, 4676078806, 4598109129, 4519066480, 4438986283, 4357794142, 4275511259, 4192108842,
  4107566069, 4021867029, 3934987449, 3846901852, 3757591340, 3667032279, 3575200170, 3482071287, 3387613321, 3291822234,
  3194642696, 3096042879, 2995989223, 2894445995, 2791375000, 2686736459, 2580486816, 2472580646, 2362968610, 2251609262,
  2138430738, 2023371239, 1906363738, 1787334712, 1666203472, 1542881592, 1417270512, 1289264670, 1158732972, 1025534454,
  889507012, 750461062, 608174082, 462374412, 312730273, 158821200, 0]

private def c172_out : List Nat :=
[0, 92671076, 184762128, 276273823, 367206778, 457561590, 547338869, 636539206, 725163234, 813211504,
  900684454, 987582566, 1073906301, 1159656647, 1244833570, 1329437506, 1413468868, 1496928051, 1579815428, 1662131353,
  1743876159, 1825050158, 1905653608, 1985686778, 2065149918, 2144043256, 2222366998, 2300121330, 2377306378, 2453922283,
  2529969164, 2605447118, 2680356219, 2754696480, 2828467929, 2901670571, 2974304387, 3046369335, 3117865348, 3188792335,
  3259150181, 3328938705, 3398157742, 3466807101, 3534886565, 3602395893, 3669334815, 3735703545, 3801502695, 3866731818,
  3931390524, 3995478310, 4058994642, 4121939047, 4184310932, 4246109673, 4307335168, 4367986728, 4428063631, 4487565124,
  4546490419, 4604838695, 4662609098, 4719800838, 4776412990, 4832444591, 4887894643, 4942762213, 4997046226, 5050745568,
  5103859192, 5156385901, 5208324792, 5259674693, 5310434277, 5360602169, 5410176951, 5459157156, 5507541391, 5555328091,
  5602515640, 5649102370, 5695086560, 5740466565, 5785240550, 5829406624, 5872962834, 5915907365, 5958238244, 5999953128,
  6041049924, 6081526397, 6121380110, 6160608788, 6199209822, 6237180822, 6274518980, 6311221627, 6347285943, 6382709003,
  6417487805, 6451619224, 6485100005, 6517926801, 6550096148, 6581604459, 6612448029, 6642622987, 6672125461, 6700951279,
  6729096108, 6756555445, 6783324604, 6809398705, 6834772664, 6859441173, 6883398690, 6906639417, 6929157349, 6950946097,
  6971998949, 6992308842, 7011868324, 7030669516, 7048704070, 7065963111, 7082437200, 7098116187, 7112989160, 7127044321,
  7140268834, 7152648635, 7164168151, 7174809948, 7184554208, 7193377090, 7201815608, 7209868056, 7217532703, 7224807809,
  7231753213, 7238396161, 7244642232, 7250489623, 7255932245, 7260972523, 7265608598, 7269838590, 7273660598, 7277068315,
  7280064192, 7282646268, 7284812562, 7286561072, 7287885252, 7288778473, 7289247777, 7289300291, 7288915404, 7288086257,
  7286829397, 7285137933, 7283014404, 7280480500, 7277500444, 7274067093, 7270182939, 7265855409, 7261072298, 7255831177,
  7250129576, 7243965018, 7237334983, 7230242026, 7222683597, 7214651944, 7206144410, 7197163582, 7187706773, 7177781902,
  7167375588, 7156468843, 7145069607, 7133174995, 7120875701, 7107997421, 7094620438, 7080741738, 7066358264, 7051466918,
  7036064559, 7020148003, 7003714019, 6986753430, 6969268819, 6951256815, 6932713997, 6913636895, 6894021985, 6873859502,
  6853152014, 6831895836, 6810087239, 6787722410, 6764791024, 6741295636, 6717232277, 6692596888, 6667385356, 6641593501,
  6615217075, 6588251758, 6560686231, 6532522962, 6503757408, 6474384945, 6444400868, 6413800390, 6382666413, 6351067308,
  6318821732, 6285939291, 6252399701, 6218197455, 6183342334, 6147813244, 6111604385, 6074804867, 6037313490, 5999124067,
  5960230315, 5920625789, 5880303926, 5839258041, 5797498423, 5755000902, 5711758348, 5667763436, 5623026711, 5577522485,
  5531242958, 5484198829, 5436363150, 5387785103, 5338417819, 5288233031, 5237221723, 5185374605, 5132682168, 5079155510,
  5024763707, 4969496464, 4913343226, 4856293099, 4798357379, 4739502036, 4679715198, 4618984660, 4557332145, 4494728486,
  4431108281, 4366512058, 4300913323, 4234274940, 4166622746, 4097896557, 4028131772, 3957253969, 3885284322, 3812194010,
  3737962180, 3662572890, 3586001832, 3508223492, 3429218936, 3348964488, 3267435605, 3184608516, 3100450862, 3014958553,
  2928076201, 2839771916, 2750012074, 2658760869, 2565980029, 2471629689, 2375666201, 2278044036, 2178713744, 2077633752,
  1974732056, 1869946700, 1763210476, 1654449658, 1543583320, 1430522761, 1315169095, 1197416370, 1077133014, 954177466,
  828386855, 699570573, 567504666, 431915325, 292467190, 148732633, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 306 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 176 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 50505951 50897470 1000000 tailC_130_1024 176 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 100492582121 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    100492582121 * 391519 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 306, (runPrimalTours 306 130 1024 40 (gsInitList180 306)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 306) (b := 130) (epsP := 1024) (s_sub_b := 176) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 50505951) (bp := 50897470) (p := 391519) (q := 1000000)
    (D := 1000000000) (A := 100492582121) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 306 172 44000 11 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 134) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 306 W14_D_FIN W14_EPS_172 (runCone 306 w14OuterCone c172_out) = 92671075 := by
  change gsClosingVal 306 172 44000 c172_out = 92671075
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 92671075 D24 (15828528 * 15828528) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 306 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 306 306 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 306 306 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 306, (gsSchedUQ24_180 306 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 306 w14OuterStages = (runPrimalTours 306 172 W14_EPS_172 11 (runPrimalTours 306 130 W14_EPS_PRE 40 (gsInitList180 306))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 306 w14OuterStages = (runPrimalTours 306 172 44000 11 (runPrimalTours 306 130 1024 40 (gsInitList180 306))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 11 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 306 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 306) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 306) (le_refl 306)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 306) (le_refl 306)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 92671075 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 306 W14_D_FIN W14_EPS_172
            (runCone 306 w14OuterCone (gsSchedUQ24_180 306 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 306 W14_D_FIN W14_EPS_172 (runCone 306 w14OuterCone c172_out) := hmono_n
      _ = 92671075 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((92671075 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((15828528 * 15828528 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
