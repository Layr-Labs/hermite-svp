import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 334` Hermite Multiplier (`gamma = 20149249 / 1000000 = 20.149249`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x14` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `100769562` (`gamma_exact = 20.149248 <= 20.149249`).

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
def W14_GAMMA_NUM : Nat := 20149249
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 14 W14_EPS_172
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
[0, 841120704, 1677189632, 2508206784, 3334172160, 4155085760, 4970947584, 5781757632, 6587515904, 7388222400,
  8183877120, 8974480064, 9760031232, 10540530624, 11315978240, 12086374080, 12851718144, 13612010432, 14367250944, 15117439680,
  15862576640, 16602661824, 17337695232, 18067676864, 18792606720, 19512484800, 20227311104, 20937085632, 21641808384, 22341479360,
  23036098560, 23725665984, 24410181632, 25089645504, 25764057600, 26433417920, 27097726464, 27756983232, 28411188224, 29060341440,
  29704442880, 30343492544, 30977490432, 31606436544, 32230330880, 32849173440, 33462964224, 34071703232, 34675390464, 35274025920,
  35867609600, 36456141504, 37039621632, 37618049984, 38191426560, 38759751360, 39323024384, 39881245632, 40434415104, 40982532800,
  41525598720, 42063612864, 42596575232, 43124485824, 43647344640, 44165151680, 44677906944, 45185610432, 45688262144, 46185862080,
  46678410240, 47165906624, 47648351232, 48125744064, 48598085120, 49065374400, 49527611904, 49984797632, 50436931584, 50884013760,
  51326044160, 51763022784, 52194949632, 52621824704, 53043648000, 53460419520, 53872139264, 54278807232, 54680423424, 55076987840,
  55468500480, 55854961344, 56236370432, 56612727744, 56984033280, 57350287040, 57711489024, 58067639232, 58418737664, 58764784320,
  59105779200, 59441722304, 59772613632, 60098453184, 60419240960, 60734976960, 61045661184, 61351293632, 61651874304, 61947403200,
  62237880320, 62523305664, 62803679232, 63079001024, 63349271040, 63614489280, 63874655744, 64129770432, 64379833344, 64624844480,
  64864803840, 65099711424, 65329567232, 65554371264, 65774123520, 65988824000, 66198472704, 66403069632, 66602614784, 66797108160,
  66986549760, 67170939584, 67350277632, 67524563904, 67693798400, 67857981120, 68017112064, 68171191232, 68320218624, 68464194240,
  68603118080, 68736990144, 68865810432, 68989578944, 69108295680, 69221960640, 69330573824, 69434135232, 69532644864, 69626102720,
  69714508800, 69797863104, 69876165632, 69949416384, 70017615360, 70080762560, 70138857984, 70191901632, 70239893504, 70282833600,
  70320721920, 70353558464, 70381343232, 70404076224, 70421757440, 70434386880, 70441964544, 70444490432, 70441964544, 70434386880,
  70421757440, 70404076224, 70381343232, 70353558464, 70320721920, 70282833600, 70239893504, 70191901632, 70138857984, 70080762560,
  70017615360, 69949416384, 69876165632, 69797863104, 69714508800, 69626102720, 69532644864, 69434135232, 69330573824, 69221960640,
  69108295680, 68989578944, 68865810432, 68736990144, 68603118080, 68464194240, 68320218624, 68171191232, 68017112064, 67857981120,
  67693798400, 67524563904, 67350277632, 67170939584, 66986549760, 66797108160, 66602614784, 66403069632, 66198472704, 65988824000,
  65774123520, 65554371264, 65329567232, 65099711424, 64864803840, 64624844480, 64379833344, 64129770432, 63874655744, 63614489280,
  63349271040, 63079001024, 62803679232, 62523305664, 62237880320, 61947403200, 61651874304, 61351293632, 61045661184, 60734976960,
  60419240960, 60098453184, 59772613632, 59441722304, 59105779200, 58764784320, 58418737664, 58067639232, 57711489024, 57350287040,
  56984033280, 56612727744, 56236370432, 55854961344, 55468500480, 55076987840, 54680423424, 54278807232, 53872139264, 53460419520,
  53043648000, 52621824704, 52194949632, 51763022784, 51326044160, 50884013760, 50436931584, 49984797632, 49527611904, 49065374400,
  48598085120, 48125744064, 47648351232, 47165906624, 46678410240, 46185862080, 45688262144, 45185610432, 44677906944, 44165151680,
  43647344640, 43124485824, 42596575232, 42063612864, 41525598720, 40982532800, 40434415104, 39881245632, 39323024384, 38759751360,
  38191426560, 37618049984, 37039621632, 36456141504, 35867609600, 35274025920, 34675390464, 34071703232, 33462964224, 32849173440,
  32230330880, 31606436544, 30977490432, 30343492544, 29704442880, 29060341440, 28411188224, 27756983232, 27097726464, 26433417920,
  25764057600, 25089645504, 24410181632, 23725665984, 23036098560, 22341479360, 21641808384, 20937085632, 20227311104, 19512484800,
  18792606720, 18067676864, 17337695232, 16602661824, 15862576640, 15117439680, 14367250944, 13612010432, 12851718144, 12086374080,
  11315978240, 10540530624, 9760031232, 8974480064, 8183877120, 7388222400, 6587515904, 5781757632, 4970947584, 4155085760,
  3334172160, 2508206784, 1677189632, 841120704, 0]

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
[0, 121456830, 242196897, 362220395, 481527516, 600118448, 717993373, 835152469, 951595910, 1067323864,
  1182336493, 1296633953, 1410216394, 1523083962, 1635236796, 1746675028, 1857398779, 1967408164, 2076703286, 2185284240,
  2293151112, 2400303976, 2506742895, 2612467920, 2717479091, 2821776436, 2925359969, 3028229691, 3130385590, 3231827640,
  3332555799, 3432570008, 3531870194, 3630456265, 3728328112, 3825485608, 3921928607, 4017656944, 4112670432, 4206968864,
  4300552011, 4393419621, 4485571419, 4577007105, 4667726354, 4757728813, 4847014102, 4935581814, 5023431510, 5110562722,
  5196974951, 5282667662, 5367640286, 5451892217, 5535422810, 5618231381, 5700317203, 5781679504, 5862317468, 5942230229,
  6021416870, 6099876420, 6177607851, 6254610073, 6330881933, 6406422208, 6481229603, 6555302743, 6628640168, 6701240328,
  6773101571, 6844222136, 6914600142, 6984233572, 7053120256, 7121257850, 7188643799, 7255280227, 7321169301, 7386313069,
  7450713417, 7514372279, 7577291550, 7639473809, 7700920274, 7761632772, 7821613092, 7880862986, 7939384169, 7997178318,
  8054247074, 8110592039, 8166214732, 8221116682, 8275299379, 8328764275, 8381512785, 8433546286, 8484866069, 8535473434,
  8585369645, 8634555925, 8683033460, 8730803347, 8777866694, 8824224570, 8869878005, 8914827990, 8959075475, 9002621370,
  9045466546, 9087611779, 9129057859, 9169805535, 9209855514, 9249208462, 9287865003, 9325826393, 9363094406, 9399669407,
  9435551831, 9470741954, 9505240009, 9539046301, 9572160971, 9604584114, 9636316511, 9667358156, 9697708998, 9727368938,
  9756337826, 9784615465, 9812201608, 9839096088, 9865298553, 9890808601, 9915625775, 9939749704, 9963179821, 9985915504,
  10007956219, 10029301227, 10049950175, 10069902351, 10089156833, 10107712634, 10125568705, 10142723932, 10159177295, 10174927543,
  10189973357, 10204313346, 10217946046, 10230870092, 10243083868, 10254585678, 10265373747, 10275446479, 10284802068, 10293438217,
  10301352960, 10308544141, 10315009337, 10320746342, 10325752503, 10330025461, 10333562303, 10336360301, 10338416526, 10339727913,
  10340291296, 10340103349, 10339160573, 10337459353, 10334995919, 10331766341, 10327766538, 10322992210, 10317439061, 10311102401,
  10303977332, 10296058735, 10287341256, 10277819288, 10267486962, 10256338118, 10244366295, 10231564700, 10217926276, 10203443467,
  10188108299, 10171912343, 10154846671, 10136901802, 10118067649, 10098333442, 10077687684, 10056117957, 10033610855, 10010151827,
  9985724976, 9960312816, 9933895906, 9906452402, 9877957393, 9848381183, 9818329324, 9787809740, 9756809050, 9725308271,
  9693315344, 9660827389, 9627935100, 9594464178, 9560494908, 9526024279, 9491049237, 9455566688, 9419573493, 9383066471,
  9346042395, 9308492090, 9270418144, 9231817189, 9192685807, 9153020532, 9112817843, 9072067978, 9030773510, 8988930758,
  8946535996, 8903585416, 8860068696, 8815988395, 8771340549, 8726121102, 8680325946, 8633950906, 8586991738, 8539444127,
  8491296758, 8442552104, 8393205627, 8343252709, 8292688649, 8241508665, 8189795665, 8137618026, 8084794409, 8031334427,
  7977217801, 7922439031, 7867007904, 7810903332, 7754119521, 7696745588, 7638680341, 7579917599, 7520451086, 7460274365,
  7399380880, 7337763953, 7275433882, 7212366505, 7148554700, 7083991150, 7018686411, 6952614803, 6885768535, 6818158316,
  6749757208, 6680614404, 6610683045, 6539934875, 6468360889, 6395951810, 6322698141, 6248610992, 6173659451, 6097833238,
  6021121811, 5943514291, 5865021988, 5785610889, 5705269138, 5623984546, 5541778855, 5458622914, 5374451341, 5289304685,
  5203156472, 5115969588, 5027769893, 4938497225, 4848187010, 4756764851, 4664251950, 4570619515, 4475846723, 4379917665,
  4282808067, 4184492451, 4084951921, 3984162842, 3882100714, 3778741813, 3674053829, 3568032724, 3460623168, 3351793332,
  3241509658, 3129736412, 3016435399, 2901566839, 2785087178, 2666950990, 2547108936, 2425519569, 2302111027, 2176821510,
  2049583990, 1920324946, 1788963688, 1655411790, 1519570691, 1381334831, 1240573115, 1097144579, 950887119, 801611151,
  649094153, 493064465, 333190308, 169051217, 0]

private def eVec130 : List Nat :=
[0, 16790009, 33442460, 49956845, 66332670, 82569459, 98666749, 114624094, 130441063, 146117240,
  161652222, 177045624, 192297071, 207406205, 222372682, 237196170, 251876352, 266412924, 280805594, 295054085,
  309158131, 323117480, 336931892, 350601138, 364125002, 377503282, 390735784, 403822328, 416762744, 429556875,
  442204574, 454705704, 467060141, 479267770, 491328486, 503242196, 515008816, 526628272, 538100500, 549425446,
  560603065, 571633322, 582516191, 593251655, 603839706, 614280345, 624573581, 634719432, 644717927, 654569098,
  664272989, 673829652, 683239146, 692501537, 701616900, 710585317, 719406879, 728081680, 736609827, 744991429,
  753226606, 761315482, 769258188, 777054863, 784705653, 792210708, 799570186, 806784250, 813853072, 820776825,
  827555693, 834189863, 840679528, 847024887, 853226145, 859283510, 865197198, 870968314, 876597956, 882087210,
  887437158, 892648870, 897723411, 902661834, 907465188, 912134511, 916670834, 921075181, 925348566, 929491997,
  933506474, 937392988, 941152524, 944786059, 948294562, 951678994, 954940310, 958079458, 961097376, 963994997,
  966773248, 969433045, 971975300, 974400918, 976710795, 978905823, 980986883, 982954853, 984810604, 986554997,
  988188890, 989713133, 991128569, 992436035, 993636362, 994730374, 995718888, 996602717, 997382665, 998059532,
  998634110, 999107186, 999479541, 999751951, 999925182, 1000000000, 999977160, 999857414, 999641507, 999330179,
  998924164, 998424191, 997830981, 997145253, 996367718, 995499082, 994540046, 993491305, 992353549, 991127464,
  989813728, 988413016, 986925997, 985353335, 983695688, 981953710, 980128050, 978219352, 976228255, 974155391,
  972001391, 969766878, 967452472, 965058788, 962586434, 960036016, 957408136, 954703387, 951922363, 949065650,
  946133829, 943127479, 940047172, 936893479, 933666962, 930368184, 926997698, 923556058, 920043810, 916461497,
  912809659, 909088830, 905299540, 901442318, 897517684, 893526158, 889468254, 885344483, 881155351, 876901362,
  872583013, 868200801, 863755217, 859246747, 854675876, 850043083, 845348846, 840593636, 835777923, 830902172,
  825966845, 820972400, 815919292, 810807972, 805638889, 800412485, 795129203, 789789479, 784393749, 778942442,
  773435986, 767874806, 762259322, 756589953, 750867112, 745091212, 739315312, 733539412, 727763512, 721987612,
  716211712, 710435812, 704659912, 698884012, 693108112, 687332212, 681556312, 675780412, 670004512, 664228612,
  658452712, 652676812, 646900912, 641125011, 635349110, 629573209, 623797308, 618021407, 612245506, 606469605,
  600693704, 594917803, 589141902, 583366001, 577590100, 571814199, 566038298, 560262397, 554486496, 548710595,
  542934694, 537158793, 531382892, 525606991, 519831090, 514055189, 508279288, 502503387, 496727486, 490951585,
  485175684, 479399783, 473623882, 467847981, 462072080, 456296179, 450520278, 444744377, 438968476, 433192575,
  427416674, 421640773, 415864872, 410088971, 404313070, 398537169, 392761268, 386985367, 381209466, 375433565,
  369657664, 363881763, 358105862, 352329961, 346554060, 340778159, 335002258, 329226357, 323450456, 317674555,
  311898654, 306122753, 300346852, 294570951, 288795050, 283019149, 277243248, 271467347, 265691446, 259915545,
  254139644, 248363743, 242587842, 236811941, 231036040, 225260139, 219484238, 213708337, 207932436, 202156535,
  196380634, 190604733, 184828832, 179052931, 173277030, 167501129, 161725228, 155949327, 150173426, 144397525,
  138621624, 132845723, 127069822, 121293921, 115518020, 109742119, 103966218, 98190317, 92414416, 86638515,
  80862614, 75086713, 69310812, 63534911, 57759010, 51983109, 46207208, 40431307, 34655406, 28879505,
  23103604, 17327703, 11551802, 5775901, 0]

private def u130 : List Nat :=
[0, 121456831, 242196898, 362220396, 481527517, 600118449, 717993374, 835152470, 951595911, 1067323865,
  1182336494, 1296633954, 1410216395, 1523083963, 1635236797, 1746675029, 1857398780, 1967408165, 2076703287, 2185284241,
  2293151113, 2400303977, 2506742896, 2612467921, 2717479092, 2821776437, 2925359970, 3028229692, 3130385591, 3231827641,
  3332555800, 3432570009, 3531870195, 3630456266, 3728328113, 3825485609, 3921928608, 4017656945, 4112670433, 4206968865,
  4300552012, 4393419622, 4485571420, 4577007106, 4667726355, 4757728814, 4847014103, 4935581815, 5023431511, 5110562723,
  5196974952, 5282667663, 5367640287, 5451892218, 5535422811, 5618231382, 5700317204, 5781679505, 5862317469, 5942230230,
  6021416871, 6099876421, 6177607852, 6254610074, 6330881934, 6406422209, 6481229604, 6555302744, 6628640169, 6701240329,
  6773101572, 6844222137, 6914600143, 6984233573, 7053120257, 7121257851, 7188643800, 7255280228, 7321169302, 7386313070,
  7450713418, 7514372280, 7577291551, 7639473810, 7700920275, 7761632773, 7821613093, 7880862987, 7939384170, 7997178319,
  8054247075, 8110592040, 8166214733, 8221116683, 8275299380, 8328764276, 8381512786, 8433546287, 8484866070, 8535473435,
  8585369646, 8634555926, 8683033461, 8730803348, 8777866695, 8824224571, 8869878006, 8914827991, 8959075476, 9002621371,
  9045466547, 9087611780, 9129057860, 9169805536, 9209855515, 9249208463, 9287865004, 9325826394, 9363094407, 9399669408,
  9435551832, 9470741955, 9505240010, 9539046302, 9572160972, 9604584115, 9636316512, 9667358157, 9697708999, 9727368939,
  9756337827, 9784615466, 9812201609, 9839096089, 9865298554, 9890808602, 9915625776, 9939749705, 9963179822, 9985915505,
  10007956220, 10029301228, 10049950176, 10069902352, 10089156834, 10107712635, 10125568706, 10142723933, 10159177296, 10174927544,
  10189973358, 10204313347, 10217946047, 10230870093, 10243083869, 10254585679, 10265373748, 10275446480, 10284802069, 10293438218,
  10301352961, 10308544142, 10315009338, 10320746343, 10325752504, 10330025462, 10333562304, 10336360302, 10338416527, 10339727914,
  10340291297, 10340103350, 10339160574, 10337459354, 10334995920, 10331766342, 10327766539, 10322992211, 10317439062, 10311102402,
  10303977333, 10296058736, 10287341257, 10277819289, 10267486963, 10256338119, 10244366296, 10231564701, 10217926277, 10203443468,
  10188108300, 10171912344, 10154846672, 10136901803, 10118067650, 10098333443, 10077687685, 10056117958, 10033610856, 10010151828,
  9985724977, 9960312817, 9933895907, 9906452403, 9877957394, 9848381184, 9818329325, 9787809741, 9756809051, 9725308272,
  9693315345, 9660827390, 9627935101, 9594464179, 9560494909, 9526024280, 9491049238, 9455566689, 9419573494, 9383066472,
  9346042396, 9308492091, 9270418145, 9231817190, 9192685808, 9153020533, 9112817844, 9072067979, 9030773511, 8988930759,
  8946535997, 8903585417, 8860068697, 8815988396, 8771340550, 8726121103, 8680325947, 8633950907, 8586991739, 8539444128,
  8491296759, 8442552105, 8393205628, 8343252710, 8292688650, 8241508666, 8189795666, 8137618027, 8084794410, 8031334428,
  7977217802, 7922439032, 7867007905, 7810903333, 7754119522, 7696745589, 7638680342, 7579917600, 7520451087, 7460274366,
  7399380881, 7337763954, 7275433883, 7212366506, 7148554701, 7083991151, 7018686412, 6952614804, 6885768536, 6818158317,
  6749757209, 6680614405, 6610683046, 6539934876, 6468360890, 6395951811, 6322698142, 6248610993, 6173659452, 6097833239,
  6021121812, 5943514292, 5865021989, 5785610890, 5705269139, 5623984547, 5541778856, 5458622915, 5374451342, 5289304686,
  5203156473, 5115969589, 5027769894, 4938497226, 4848187011, 4756764852, 4664251951, 4570619516, 4475846724, 4379917666,
  4282808068, 4184492452, 4084951922, 3984162843, 3882100715, 3778741814, 3674053830, 3568032725, 3460623169, 3351793333,
  3241509659, 3129736413, 3016435400, 2901566840, 2785087179, 2666950991, 2547108937, 2425519570, 2302111028, 2176821511,
  2049583991, 1920324947, 1788963689, 1655411791, 1519570692, 1381334832, 1240573116, 1097144580, 950887120, 801611152,
  649094154, 493064466, 333190309, 169051218, 0]

private def c172_out : List Nat :=
[0, 100769563, 200933237, 300492194, 399447590, 497800562, 595552203, 692703615, 789255882, 885210071,
  980567229, 1075328360, 1169494424, 1263066417, 1356045368, 1448432183, 1540227722, 1631432935, 1722048728, 1812076016,
  1901515834, 1990369004, 2078636301, 2166318511, 2253416457, 2339930888, 2425862533, 2511212103, 2595980291, 2680167771,
  2763775227, 2846803326, 2929252685, 3011123901, 3092417584, 3173134325, 3253274757, 3332839431, 3411828785, 3490243301,
  3568083440, 3645350190, 3722043517, 3798163857, 3873711623, 3948687210, 4023090991, 4096923321, 4170184531, 4242874935,
  4314994789, 4386544363, 4457523907, 4527933649, 4597773795, 4667044531, 4735745983, 4803878292, 4871441577, 4938435935,
  5004861440, 5070718105, 5136005958, 5200725004, 5264875224, 5328456576, 5391468993, 5453912384, 5515786634, 5577091562,
  5637827003, 5697992766, 5757588635, 5816614367, 5875069693, 5932954828, 5990270382, 6047015909, 6103191020, 6158795210,
  6213827947, 6268288757, 6322177046, 6375492191, 6428234091, 6480402055, 6531995362, 6583013259, 6633454958, 6683319639,
  6732606447, 6781314592, 6829443148, 6876991153, 6923957609, 6970341584, 7016142002, 7061357748, 7105987776, 7150030889,
  7193486184, 7236352490, 7278628478, 7320312774, 7361403960, 7401900569, 7441801208, 7481104312, 7519808265, 7557911399,
  7595411994, 7632308403, 7668598793, 7704281271, 7739353885, 7773814820, 7807662103, 7840893391, 7873506591, 7905499469,
  7936869586, 7967614668, 7997732106, 8027219510, 8056074072, 8084293124, 8111873845, 8138813309, 8165108515, 8190756338,
  8215753523, 8240096723, 8263782474, 8286807189, 8309167163, 8330858526, 8351877405, 8372219628, 8391880862, 8410856603,
  8429142167, 8446732673, 8463623037, 8479807950, 8495281871, 8510039002, 8524073338, 8537378491, 8549947748, 8561774045,
  8572849931, 8583167527, 8592718485, 8601493930, 8609484423, 8616679815, 8623069192, 8628640757, 8633381674, 8637277880,
  8640313800, 8642472001, 8643732665, 8644071952, 8644026874, 8643595727, 8642776779, 8641568290, 8640030099, 8638189451,
  8635951926, 8633315721, 8630274747, 8626831430, 8622983910, 8618730306, 8614068719, 8608992840, 8603505121, 8597603602,
  8591286300, 8584551214, 8577391799, 8569801424, 8561787133, 8553356052, 8544487569, 8535174826, 8525434371, 8515259311,
  8504652186, 8493634686, 8482171035, 8470254089, 8457886339, 8445075214, 8431808508, 8418083791, 8403898594, 8389250440,
  8374136810, 8358560257, 8342518233, 8326002984, 8309011854, 8291547431, 8273607026, 8255198560, 8236308650, 8216918310,
  8197035478, 8176657271, 8155874381, 8134512505, 8112651926, 8090289630, 8067422560, 8044047619, 8020161665, 7995761513,
  7970843934, 7945399749, 7919431542, 7892935942, 7865909528, 7838348830, 7810250324, 7781604245, 7752413161, 7722673387,
  7692381194, 7661532770, 7630117788, 7598138804, 7565591849, 7532472864, 7498777736, 7464502285, 7429642264, 7394193352,
  7358144229, 7321497364, 7284248214, 7246392155, 7207924482, 7168840409, 7129222836, 7089140136, 7048410964, 7007044927,
  6965021741, 6922335899, 6878997182, 6834984496, 6790292041, 6745008927, 6699033955, 6652360937, 6604983590, 6556895469,
  6508090011, 6458560530, 6408317317, 6357336200, 6305610050, 6253131542, 6199911222, 6145923400, 6091160277, 6035632552,
  5979313277, 5922251635, 5864400755, 5805732372, 5746237468, 5685906754, 5624730722, 5562720469, 5499845070, 5436094231,
  5371457398, 5305923675, 5239504359, 5172165420, 5103894986, 5034680852, 4964544742, 4893457487, 4821353686, 4748273867,
  4674191536, 4599069558, 4522933768, 4445723983, 4367475602, 4288114203, 4207660960, 4126087052, 4043371626, 3959498740,
  3874444086, 3788182151, 3700693999, 3611955955, 3521943476, 3430632792, 3337991542, 3244015637, 3148649689, 3051861808,
  2953618370, 2853883569, 2752619133, 2649785197, 2545338113, 2439232353, 2331418465, 2221854877, 2110469586, 1997200634,
  1881980815, 1764736401, 1645386468, 1523842313, 1400005051, 1273768730, 1145001779, 1013562635, 879288428, 741988550,
  601439047, 457366111, 309434381, 157216229, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 334 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 204 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 59040849 59498530 1000000 tailC_130_1024 204 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 116357514958 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    116357514958 * 457681 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 334, (runPrimalTours 334 130 1024 40 (gsInitList180 334)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 334) (b := 130) (epsP := 1024) (s_sub_b := 204) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 59040849) (bp := 59498530) (p := 457681) (q := 1000000)
    (D := 1000000000) (A := 116357514958) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 334 172 44000 14 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 162) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 334 W14_D_FIN W14_EPS_172 (runCone 334 w14OuterCone c172_out) = 100769562 := by
  change gsClosingVal 334 172 44000 c172_out = 100769562
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 100769562 D24 (20149249 * 20149249) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 334 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 334 334 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 334 334 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 334, (gsSchedUQ24_180 334 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 334 w14OuterStages = (runPrimalTours 334 172 W14_EPS_172 14 (runPrimalTours 334 130 W14_EPS_PRE 40 (gsInitList180 334))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 334 w14OuterStages = (runPrimalTours 334 172 44000 14 (runPrimalTours 334 130 1024 40 (gsInitList180 334))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 14 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 334 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 334) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 334) (le_refl 334)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 334) (le_refl 334)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 100769562 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 334 W14_D_FIN W14_EPS_172
            (runCone 334 w14OuterCone (gsSchedUQ24_180 334 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 334 W14_D_FIN W14_EPS_172 (runCone 334 w14OuterCone c172_out) := hmono_n
      _ = 100769562 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((100769562 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((20149249 * 20149249 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
