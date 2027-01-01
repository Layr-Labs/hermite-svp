import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 340` Hermite Multiplier (`gamma = 21289055 / 1000000 = 21.289055`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x16` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `102615931` (`gamma_exact = 21.289054 <= 21.289055`).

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
def W14_GAMMA_NUM : Nat := 21289055
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 16 W14_EPS_172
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
[0, 856276032, 1707500288, 2553672768, 3394793472, 4230862400, 5061879552, 5887844928, 6708758528, 7524620352,
  8335430400, 9141188672, 9941895168, 10737549888, 11528152832, 12313704000, 13094203392, 13869651008, 14640046848, 15405390912,
  16165683200, 16920923712, 17671112448, 18416249408, 19156334592, 19891368000, 20621349632, 21346279488, 22066157568, 22780983872,
  23490758400, 24195481152, 24895152128, 25589771328, 26279338752, 26963854400, 27643318272, 28317730368, 28987090688, 29651399232,
  30310656000, 30964860992, 31614014208, 32258115648, 32897165312, 33531163200, 34160109312, 34784003648, 35402846208, 36016636992,
  36625376000, 37229063232, 37827698688, 38421282368, 39009814272, 39593294400, 40171722752, 40745099328, 41313424128, 41876697152,
  42434918400, 42988087872, 43536205568, 44079271488, 44617285632, 45150248000, 45678158592, 46201017408, 46718824448, 47231579712,
  47739283200, 48241934912, 48739534848, 49232083008, 49719579392, 50202024000, 50679416832, 51151757888, 51619047168, 52081284672,
  52538470400, 52990604352, 53437686528, 53879716928, 54316695552, 54748622400, 55175497472, 55597320768, 56014092288, 56425812032,
  56832480000, 57234096192, 57630660608, 58022173248, 58408634112, 58790043200, 59166400512, 59537706048, 59903959808, 60265161792,
  60621312000, 60972410432, 61318457088, 61659451968, 61995395072, 62326286400, 62652125952, 62972913728, 63288649728, 63599333952,
  63904966400, 64205547072, 64501075968, 64791553088, 65076978432, 65357352000, 65632673792, 65902943808, 66168162048, 66428328512,
  66683443200, 66933506112, 67178517248, 67418476608, 67653384192, 67883240000, 68108044032, 68327796288, 68542496768, 68752145472,
  68956742400, 69156287552, 69350780928, 69540222528, 69724612352, 69903950400, 70078236672, 70247471168, 70411653888, 70570784832,
  70724864000, 70873891392, 71017867008, 71156790848, 71290662912, 71419483200, 71543251712, 71661968448, 71775633408, 71884246592,
  71987808000, 72086317632, 72179775488, 72268181568, 72351535872, 72429838400, 72503089152, 72571288128, 72634435328, 72692530752,
  72745574400, 72793566272, 72836506368, 72874394688, 72907231232, 72935016000, 72957748992, 72975430208, 72988059648, 72995637312,
  72998163200, 72995637312, 72988059648, 72975430208, 72957748992, 72935016000, 72907231232, 72874394688, 72836506368, 72793566272,
  72745574400, 72692530752, 72634435328, 72571288128, 72503089152, 72429838400, 72351535872, 72268181568, 72179775488, 72086317632,
  71987808000, 71884246592, 71775633408, 71661968448, 71543251712, 71419483200, 71290662912, 71156790848, 71017867008, 70873891392,
  70724864000, 70570784832, 70411653888, 70247471168, 70078236672, 69903950400, 69724612352, 69540222528, 69350780928, 69156287552,
  68956742400, 68752145472, 68542496768, 68327796288, 68108044032, 67883240000, 67653384192, 67418476608, 67178517248, 66933506112,
  66683443200, 66428328512, 66168162048, 65902943808, 65632673792, 65357352000, 65076978432, 64791553088, 64501075968, 64205547072,
  63904966400, 63599333952, 63288649728, 62972913728, 62652125952, 62326286400, 61995395072, 61659451968, 61318457088, 60972410432,
  60621312000, 60265161792, 59903959808, 59537706048, 59166400512, 58790043200, 58408634112, 58022173248, 57630660608, 57234096192,
  56832480000, 56425812032, 56014092288, 55597320768, 55175497472, 54748622400, 54316695552, 53879716928, 53437686528, 52990604352,
  52538470400, 52081284672, 51619047168, 51151757888, 50679416832, 50202024000, 49719579392, 49232083008, 48739534848, 48241934912,
  47739283200, 47231579712, 46718824448, 46201017408, 45678158592, 45150248000, 44617285632, 44079271488, 43536205568, 42988087872,
  42434918400, 41876697152, 41313424128, 40745099328, 40171722752, 39593294400, 39009814272, 38421282368, 37827698688, 37229063232,
  36625376000, 36016636992, 35402846208, 34784003648, 34160109312, 33531163200, 32897165312, 32258115648, 31614014208, 30964860992,
  30310656000, 29651399232, 28987090688, 28317730368, 27643318272, 26963854400, 26279338752, 25589771328, 24895152128, 24195481152,
  23490758400, 22780983872, 22066157568, 21346279488, 20621349632, 19891368000, 19156334592, 18416249408, 17671112448, 16920923712,
  16165683200, 15405390912, 14640046848, 13869651008, 13094203392, 12313704000, 11528152832, 10737549888, 9941895168, 9141188672,
  8335430400, 7524620352, 6708758528, 5887844928, 5061879552, 4230862400, 3394793472, 2553672768, 1707500288, 856276032,
  0]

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
[0, 123573997, 246430005, 368568234, 489988892, 610692185, 730678316, 849947486, 968499893, 1086335732,
  1203455194, 1319858466, 1435545731, 1550517167, 1664772948, 1778313242, 1891138211, 2003248011, 2114642792, 2225322700,
  2335287875, 2444538447, 2553074539, 2660896264, 2768003726, 2874397021, 2980076233, 3085041437, 3189292696, 3292830061,
  3395653572, 3497763257, 3599159131, 3699841193, 3799809432, 3899063823, 3997604322, 4095430872, 4192543399, 4288941810,
  4384625998, 4479595834, 4573851174, 4667391851, 4760217679, 4852328451, 4943723938, 5034403889, 5124368028, 5213616055,
  5302147644, 5389962443, 5477060073, 5563440125, 5649102161, 5734045714, 5818270283, 5901775335, 5984560300, 6066624571,
  6147967505, 6228588416, 6308486578, 6387661220, 6466111524, 6543836625, 6620835606, 6697107496, 6772651267, 6847465830,
  6921550030, 6994902646, 7067522381, 7139407861, 7210557627, 7280970127, 7350643710, 7419576616, 7487766962, 7555212732,
  7621911756, 7687861690, 7753059980, 7817508748, 7881210162, 7944166270, 8006378959, 8067850161, 8128581772, 8188576371,
  8247835176, 8306360014, 8364152674, 8421214908, 8477548431, 8533154921, 8588036017, 8642193322, 8695628356, 8748342646,
  8800337683, 8851614920, 8902175771, 8952021612, 9001153735, 9049573441, 9097281992, 9144280613, 9190570489, 9236152716,
  9281028404, 9325198621, 9368664397, 9411426722, 9453486547, 9494844782, 9535502298, 9575459871, 9614718291, 9653278307,
  9691140626, 9728305914, 9764774795, 9800548526, 9835628880, 9870016221, 9903710985, 9936713449, 9969023844, 10000642476,
  10031569486, 10061804970, 10091349707, 10120203693, 10148366876, 10175839156, 10202620385, 10228710365, 10254108848, 10278815668,
  10302830474, 10326152862, 10348782376, 10370718645, 10391961102, 10412509125, 10432362180, 10451519529, 10469980818, 10487745335,
  10504812157, 10521180298, 10536848710, 10551816277, 10566081980, 10579644568, 10592502722, 10604655051, 10616100092, 10626836479,
  10636862595, 10646176746, 10654777155, 10662662228, 10669830157, 10676278646, 10682005729, 10687009251, 10691286788, 10694836133,
  10697654635, 10699739934, 10701089116, 10701699454, 10701568020, 10700691747, 10699067471, 10696691864, 10693561429, 10689672550,
  10685021456, 10679604218, 10673416755, 10666454767, 10658713958, 10650189638, 10640876909, 10630770653, 10619865515, 10608155888,
  10595635902, 10582299399, 10568139916, 10553150662, 10537324579, 10520654110, 10503131282, 10484747667, 10465494336, 10445361808,
  10424339995, 10402418129, 10379584711, 10355827325, 10331132563, 10305485875, 10278871365, 10251271546, 10222666977, 10193035813,
  10162353145, 10130589275, 10098349757, 10065642513, 10032454164, 9998765725, 9964585139, 9929909524, 9894829576, 9859170994,
  9823014064, 9786355775, 9749193074, 9711522865, 9673342011, 9634647329, 9595435593, 9555697629, 9515436024, 9474647409,
  9433328368, 9391475433, 9349085084, 9306147560, 9262665433, 9218635021, 9174052599, 9128914359, 9083209979, 9036942018,
  8990106512, 8942699405, 8894716589, 8846153889, 8797007062, 8747271791, 8696936762, 8646004449, 8594470313, 8542329735,
  8489578015, 8436210372, 8382309712, 8327944413, 8272933136, 8217285495, 8160981209, 8104014779, 8046395992, 7988103760,
  7929132290, 7869570698, 7809317792, 7748367391, 7686713219, 7624348838, 7561267693, 7497463106, 7432945375, 7367690338,
  7301690873, 7234939664, 7167447265, 7099187997, 7030154070, 6960356192, 6889767425, 6818436961, 6746317942, 6673382113,
  6599620468, 6525023729, 6449582400, 6373307591, 6296168391, 6218154518, 6139255432, 6059460252, 5978780290, 5897181531,
  5814652120, 5731179868, 5646786517, 5561442917, 5475083685, 5387749369, 5299413497, 5210038954, 5119651599, 5028191272,
  4935693397, 4842083579, 4747383018, 4651562923, 4554602472, 4456485754, 4357188496, 4256685221, 4154957031, 4051980292,
  3947730505, 3842183945, 3735308301, 3627099537, 3517502322, 3406484827, 3294013493, 3180052587, 3064563914, 2947507695,
  2828840374, 2708516526, 2586486812, 2462709786, 2337113584, 2209636407, 2080211228, 1948764524, 1815215606, 1679476048,
  1541447290, 1401023770, 1258074395, 1112458199, 964013079, 812549451, 657844793, 499627445, 337565628, 171238877,
  0]

private def eVec130 : List Nat :=
[0, 16335774, 32542227, 48618857, 64565178, 80380718, 96065021, 111617645, 127038162, 142326160,
  157481240, 172503017, 187391121, 202145194, 216764892, 231249885, 245599854, 259814495, 273893516, 287836638,
  301643592, 315314125, 328847991, 342244961, 355504815, 368627344, 381612352, 394459652, 407169070, 419740442,
  432173615, 444468446, 456624802, 468642562, 480521614, 492261855, 503863194, 515325546, 526648840, 537833011,
  548878005, 559783776, 570550287, 581177511, 591665428, 602014028, 612223309, 622293276, 632223944, 642015335,
  651667479, 661180414, 670554185, 679788847, 688884458, 697841087, 706658810, 715337707, 723877868, 732279390,
  740542374, 748666929, 756653173, 764501225, 772211216, 779783280, 787217557, 794514195, 801673346, 808695167,
  815579825, 822327488, 828938331, 835412535, 841750287, 847951777, 854017201, 859946762, 865740665, 871399121,
  876922347, 882310564, 887563996, 892683680, 897670645, 902525912, 907250494, 911845397, 916311617, 920650145,
  924861964, 928948046, 932909361, 936746868, 940461518, 944054258, 947526024, 950877747, 954110352, 957224754,
  960221861, 963102578, 965867798, 968518411, 971055298, 973479334, 975791386, 977992317, 980082980, 982064225,
  983936893, 985701819, 987359832, 988911755, 990358402, 991700585, 992939107, 994074765, 995108351, 996040649,
  996872439, 997604493, 998237580, 998772460, 999209889, 999550617, 999795387, 999944937, 1000000000, 999961303,
  999829567, 999605507, 999289834, 998883253, 998386463, 997800157, 997125025, 996361749, 995511008, 994573475,
  993549816, 992440695, 991246769, 989968691, 988607107, 987162660, 985635987, 984027722, 982338491, 980568917,
  978719619, 976791209, 974784297, 972699486, 970537374, 968298558, 965983627, 963593166, 961127757, 958587976,
  955974395, 953287581, 950528099, 947696506, 944793359, 941819206, 938774595, 935660068, 932476161, 929223410,
  925902343, 922513486, 919057360, 915534483, 911945368, 908290526, 904570461, 900785675, 896936665, 893023928,
  889047951, 885009222, 880908223, 876745434, 872521330, 868236382, 863891058, 859485824, 855021139, 850497461,
  845915244, 841274937, 836576989, 831821843, 827009937, 822141710, 817217593, 812238018, 807203411, 802114194,
  796970789, 791773612, 786523076, 781219592, 775863567, 770455406, 764995510, 759484276, 753922099, 748309372,
  742646483, 736933818, 731221153, 725508488, 719795823, 714083158, 708370493, 702657828, 696945163, 691232498,
  685519833, 679807168, 674094503, 668381838, 662669173, 656956508, 651243843, 645531178, 639818513, 634105848,
  628393183, 622680518, 616967853, 611255188, 605542523, 599829858, 594117193, 588404528, 582691863, 576979198,
  571266533, 565553868, 559841203, 554128538, 548415873, 542703208, 536990543, 531277878, 525565213, 519852548,
  514139883, 508427218, 502714553, 497001888, 491289223, 485576558, 479863893, 474151228, 468438563, 462725898,
  457013233, 451300568, 445587903, 439875238, 434162573, 428449908, 422737243, 417024578, 411311913, 405599248,
  399886583, 394173918, 388461253, 382748588, 377035923, 371323258, 365610593, 359897928, 354185263, 348472598,
  342759933, 337047268, 331334603, 325621938, 319909273, 314196608, 308483943, 302771278, 297058613, 291345948,
  285633283, 279920618, 274207953, 268495288, 262782623, 257069958, 251357293, 245644628, 239931963, 234219298,
  228506633, 222793968, 217081303, 211368638, 205655973, 199943308, 194230643, 188517978, 182805312, 177092646,
  171379980, 165667314, 159954648, 154241982, 148529316, 142816650, 137103984, 131391318, 125678652, 119965986,
  114253320, 108540654, 102827988, 97115322, 91402656, 85689990, 79977324, 74264658, 68551992, 62839326,
  57126660, 51413994, 45701328, 39988662, 34275996, 28563330, 22850664, 17137998, 11425332, 5712666,
  0]

private def u130 : List Nat :=
[0, 123573998, 246430006, 368568235, 489988893, 610692186, 730678317, 849947487, 968499894, 1086335733,
  1203455195, 1319858467, 1435545732, 1550517168, 1664772949, 1778313243, 1891138212, 2003248012, 2114642793, 2225322701,
  2335287876, 2444538448, 2553074540, 2660896265, 2768003727, 2874397022, 2980076234, 3085041438, 3189292697, 3292830062,
  3395653573, 3497763258, 3599159132, 3699841194, 3799809433, 3899063824, 3997604323, 4095430873, 4192543400, 4288941811,
  4384625999, 4479595835, 4573851175, 4667391852, 4760217680, 4852328452, 4943723939, 5034403890, 5124368029, 5213616056,
  5302147645, 5389962444, 5477060074, 5563440126, 5649102162, 5734045715, 5818270284, 5901775336, 5984560301, 6066624572,
  6147967506, 6228588417, 6308486579, 6387661221, 6466111525, 6543836626, 6620835607, 6697107497, 6772651268, 6847465831,
  6921550031, 6994902647, 7067522382, 7139407862, 7210557628, 7280970128, 7350643711, 7419576617, 7487766963, 7555212733,
  7621911757, 7687861691, 7753059981, 7817508749, 7881210163, 7944166271, 8006378960, 8067850162, 8128581773, 8188576372,
  8247835177, 8306360015, 8364152675, 8421214909, 8477548432, 8533154922, 8588036018, 8642193323, 8695628357, 8748342647,
  8800337684, 8851614921, 8902175772, 8952021613, 9001153736, 9049573442, 9097281993, 9144280614, 9190570490, 9236152717,
  9281028405, 9325198622, 9368664398, 9411426723, 9453486548, 9494844783, 9535502299, 9575459872, 9614718292, 9653278308,
  9691140627, 9728305915, 9764774796, 9800548527, 9835628881, 9870016222, 9903710986, 9936713450, 9969023845, 10000642477,
  10031569487, 10061804971, 10091349708, 10120203694, 10148366877, 10175839157, 10202620386, 10228710366, 10254108849, 10278815669,
  10302830475, 10326152863, 10348782377, 10370718646, 10391961103, 10412509126, 10432362181, 10451519530, 10469980819, 10487745336,
  10504812158, 10521180299, 10536848711, 10551816278, 10566081981, 10579644569, 10592502723, 10604655052, 10616100093, 10626836480,
  10636862596, 10646176747, 10654777156, 10662662229, 10669830158, 10676278647, 10682005730, 10687009252, 10691286789, 10694836134,
  10697654636, 10699739935, 10701089117, 10701699455, 10701568021, 10700691748, 10699067472, 10696691865, 10693561430, 10689672551,
  10685021457, 10679604219, 10673416756, 10666454768, 10658713959, 10650189639, 10640876910, 10630770654, 10619865516, 10608155889,
  10595635903, 10582299400, 10568139917, 10553150663, 10537324580, 10520654111, 10503131283, 10484747668, 10465494337, 10445361809,
  10424339996, 10402418130, 10379584712, 10355827326, 10331132564, 10305485876, 10278871366, 10251271547, 10222666978, 10193035814,
  10162353146, 10130589276, 10098349758, 10065642514, 10032454165, 9998765726, 9964585140, 9929909525, 9894829577, 9859170995,
  9823014065, 9786355776, 9749193075, 9711522866, 9673342012, 9634647330, 9595435594, 9555697630, 9515436025, 9474647410,
  9433328369, 9391475434, 9349085085, 9306147561, 9262665434, 9218635022, 9174052600, 9128914360, 9083209980, 9036942019,
  8990106513, 8942699406, 8894716590, 8846153890, 8797007063, 8747271792, 8696936763, 8646004450, 8594470314, 8542329736,
  8489578016, 8436210373, 8382309713, 8327944414, 8272933137, 8217285496, 8160981210, 8104014780, 8046395993, 7988103761,
  7929132291, 7869570699, 7809317793, 7748367392, 7686713220, 7624348839, 7561267694, 7497463107, 7432945376, 7367690339,
  7301690874, 7234939665, 7167447266, 7099187998, 7030154071, 6960356193, 6889767426, 6818436962, 6746317943, 6673382114,
  6599620469, 6525023730, 6449582401, 6373307592, 6296168392, 6218154519, 6139255433, 6059460253, 5978780291, 5897181532,
  5814652121, 5731179869, 5646786518, 5561442918, 5475083686, 5387749370, 5299413498, 5210038955, 5119651600, 5028191273,
  4935693398, 4842083580, 4747383019, 4651562924, 4554602473, 4456485755, 4357188497, 4256685222, 4154957032, 4051980293,
  3947730506, 3842183946, 3735308302, 3627099538, 3517502323, 3406484828, 3294013494, 3180052588, 3064563915, 2947507696,
  2828840375, 2708516527, 2586486813, 2462709787, 2337113585, 2209636408, 2080211229, 1948764525, 1815215607, 1679476049,
  1541447291, 1401023771, 1258074396, 1112458200, 964013080, 812549452, 657844794, 499627446, 337565629, 171238878,
  0]

private def c172_m0 : List Nat :=
[0, 102615932, 204617676, 306006886, 406785365, 506954356, 606515084, 705468733, 803816493, 901559537,
  998699020, 1095236078, 1191171806, 1286507305, 1381243659, 1475381934, 1568923179, 1661868397, 1754218548, 1845974627,
  1937137665, 2027708567, 2117688192, 2207077492, 2295877372, 2384088746, 2471712651, 2558749907, 2645201291, 2731067587,
  2816349620, 2901048137, 2985163868, 3068697525, 3151649800, 3234021366, 3315812909, 3397025095, 3477658540, 3557713843,
  3637191613, 3716092441, 3794416959, 3872165719, 3949339160, 4025937762, 4101961988, 4177412824, 4252290238, 4326594664,
  4400326517, 4473486191, 4546074059, 4618090475, 4689535772, 4760410262, 4830714202, 4900447863, 4969611494, 5038205323,
  5106229556, 5173684378, 5240569916, 5306886312, 5372633684, 5437812129, 5502421721, 5566462472, 5629934412, 5692837545,
  5755171852, 5816937290, 5878133794, 5938761272, 5998819608, 6058308623, 6117228150, 6175578000, 6233357955, 6290567773,
  6347207185, 6403276406, 6458776047, 6513705660, 6568064857, 6621853134, 6675069957, 6727714853, 6779787229, 6831286461,
  6882212447, 6932564498, 6982341892, 7031543875, 7080169661, 7128218428, 7175689322, 7222581553, 7268894196, 7314626288,
  7359776830, 7404344891, 7448329395, 7491729227, 7534543342, 7576770542, 7618409924, 7659460316, 7699920390, 7739788773,
  7779064046, 7817744742, 7855829468, 7893316658, 7930204698, 7966491919, 8002176600, 8037257096, 8071731572, 8105598136,
  8138854836, 8171499858, 8203531228, 8234946603, 8265743890, 8295920854, 8325475057, 8354404226, 8382705750, 8410377241,
  8437415890, 8463819028, 8489583835, 8514707385, 8539186678, 8563018588, 8586199860, 8608727147, 8630596985, 8651805787,
  8672349848, 8692225297, 8711428262, 8729954571, 8747799891, 8764959719, 8781429369, 8797203961, 8812278411, 8826647411,
  8840305419, 8853246637, 8865465060, 8876954299, 8887707642, 8897718026, 8906977998, 8915479681, 8923214726, 8930174258,
  8936348838, 8941728316, 8946301779, 8950057431, 8952982435, 8955062727, 8956282734, 8956625022, 8956069773, 8954593146,
  8952732155, 8950485094, 8947850232, 8944825829, 8941471724, 8937815163, 8933761725, 8929309607, 8924452720, 8919193489,
  8913530055, 8907460538, 8900983037, 8894091245, 8886787613, 8879070180, 8870936965, 8862385966, 8853410637, 8844004349,
  8834174144, 8823927149, 8813242753, 8802114097, 8790557728, 8778566755, 8766143717, 8753310303, 8740030738, 8726297878,
  8712114215, 8697487176, 8682404556, 8666863925, 8650862815, 8634398748, 8617469204, 8600076738, 8582218800, 8563887637,
  8545080593, 8525800256, 8506043938, 8485819558, 8465113735, 8443907481, 8422208736, 8400014615, 8377415812, 8354238023,
  8330561531, 8306383321, 8281700338, 8256509483, 8230807615, 8204591549, 8177858056, 8150597958, 8122813838, 8094502325,
  8065659998, 8036283387, 8006368968, 7975906975, 7944899978, 7913344291, 7881236185, 7848571847, 7815340952, 7781546055,
  7747183187, 7712248289, 7676737248, 7640645884, 7603969949, 7566705123, 7528840087, 7490377309, 7451312246, 7411640274,
  7371356688, 7330456701, 7289023214, 7247124600, 7204579515, 7161397565, 7117558465, 7073056710, 7027902080, 6982073481,
  6935565112, 6888466085, 6840675199, 6792186267, 6742993006, 6693088971, 6642467599, 6591122205, 6539063078, 6486266048,
  6432723985, 6378429564, 6323393330, 6267589595, 6211010559, 6153666921, 6095531733, 6036654177, 5976987384, 5916503087,
  5855192270, 5793045643, 5730053697, 5666227530, 5601536218, 5535969466, 5469516719, 5402167083, 5333931854, 5264777002,
  5194690655, 5123660607, 5051708583, 4978805415, 4904885700, 4829989967, 4754091723, 4677153831, 4599202128, 4520176430,
  4440112136, 4358934824, 4276665668, 4193275847, 4108744508, 4023055709, 3936185142, 3848107293, 3758803228, 3668249271,
  3576420879, 3483294281, 3388837118, 3293045299, 3195863438, 3097259644, 2997200293, 2895649579, 2792569230, 2687919380,
  2581656383, 2473734709, 2364104908, 2252725407, 2139524202, 2024439337, 1907403604, 1788343277, 1667177430, 1543817362,
  1418164187, 1290111953, 1159529088, 1026274030, 890183910, 751068118, 608702702, 462813852, 313066208, 159032142,
  0]

private def c172_out : List Nat :=
[0, 102615932, 204617676, 306006886, 406785364, 506954354, 606515082, 705468731, 803816491, 901559535,
  998699017, 1095236075, 1191171803, 1286507302, 1381243656, 1475381931, 1568923175, 1661868393, 1754218544, 1845974623,
  1937137661, 2027708563, 2117688188, 2207077488, 2295877367, 2384088741, 2471712645, 2558749901, 2645201285, 2731067581,
  2816349613, 2901048130, 2985163861, 3068697518, 3151649793, 3234021359, 3315812902, 3397025087, 3477658532, 3557713835,
  3637191605, 3716092432, 3794416950, 3872165710, 3949339150, 4025937752, 4101961978, 4177412814, 4252290228, 4326594654,
  4400326507, 4473486180, 4546074048, 4618090464, 4689535761, 4760410251, 4830714191, 4900447852, 4969611483, 5038205312,
  5106229545, 5173684367, 5240569905, 5306886301, 5372633673, 5437812118, 5502421709, 5566462460, 5629934399, 5692837531,
  5755171838, 5816937276, 5878133779, 5938761257, 5998819593, 6058308607, 6117228134, 6175577983, 6233357938, 6290567756,
  6347207168, 6403276389, 6458776030, 6513705643, 6568064840, 6621853117, 6675069940, 6727714836, 6779787212, 6831286444,
  6882212430, 6932564481, 6982341875, 7031543858, 7080169644, 7128218411, 7175689305, 7222581536, 7268894178, 7314626270,
  7359776812, 7404344873, 7448329377, 7491729209, 7534543324, 7576770524, 7618409906, 7659460298, 7699920372, 7739788755,
  7779064028, 7817744724, 7855829450, 7893316640, 7930204680, 7966491901, 8002176582, 8037257078, 8071731554, 8105598119,
  8138854819, 8171499841, 8203531211, 8234946586, 8265743873, 8295920837, 8325475040, 8354404209, 8382705734, 8410377225,
  8437415874, 8463819012, 8489583819, 8514707369, 8539186662, 8563018572, 8586199844, 8608727131, 8630596969, 8651805771,
  8672349832, 8692225281, 8711428246, 8729954555, 8747799875, 8764959703, 8781429353, 8797203945, 8812278395, 8826647395,
  8840305403, 8853246621, 8865465044, 8876954283, 8887707626, 8897718010, 8906977982, 8915479665, 8923214710, 8930174242,
  8936348822, 8941728300, 8946301764, 8950057416, 8952982420, 8955062712, 8956282719, 8956625007, 8956069758, 8954593131,
  8952732140, 8950485079, 8947850217, 8944825814, 8941471709, 8937815148, 8933761710, 8929309592, 8924452705, 8919193474,
  8913530040, 8907460523, 8900983022, 8894091230, 8886787598, 8879070165, 8870936950, 8862385951, 8853410622, 8844004334,
  8834174129, 8823927134, 8813242738, 8802114082, 8790557713, 8778566740, 8766143702, 8753310289, 8740030724, 8726297864,
  8712114201, 8697487162, 8682404542, 8666863912, 8650862802, 8634398735, 8617469191, 8600076725, 8582218787, 8563887625,
  8545080582, 8525800245, 8506043927, 8485819547, 8465113724, 8443907470, 8422208725, 8400014604, 8377415801, 8354238012,
  8330561520, 8306383310, 8281700327, 8256509472, 8230807604, 8204591539, 8177858046, 8150597948, 8122813828, 8094502315,
  8065659988, 8036283377, 8006368958, 7975906966, 7944899969, 7913344282, 7881236176, 7848571838, 7815340943, 7781546046,
  7747183178, 7712248280, 7676737239, 7640645875, 7603969940, 7566705114, 7528840078, 7490377300, 7451312237, 7411640265,
  7371356679, 7330456692, 7289023206, 7247124592, 7204579507, 7161397557, 7117558458, 7073056703, 7027902073, 6982073474,
  6935565106, 6888466079, 6840675193, 6792186261, 6742993000, 6693088965, 6642467593, 6591122199, 6539063072, 6486266042,
  6432723979, 6378429558, 6323393324, 6267589589, 6211010553, 6153666915, 6095531727, 6036654171, 5976987378, 5916503081,
  5855192264, 5793045637, 5730053691, 5666227524, 5601536212, 5535969460, 5469516713, 5402167077, 5333931848, 5264776996,
  5194690649, 5123660602, 5051708578, 4978805410, 4904885695, 4829989963, 4754091719, 4677153827, 4599202124, 4520176426,
  4440112132, 4358934820, 4276665664, 4193275843, 4108744504, 4023055705, 3936185138, 3848107289, 3758803224, 3668249267,
  3576420875, 3483294277, 3388837114, 3293045296, 3195863435, 3097259641, 2997200290, 2895649576, 2792569227, 2687919378,
  2581656381, 2473734707, 2364104906, 2252725405, 2139524200, 2024439335, 1907403602, 1788343275, 1667177428, 1543817360,
  1418164185, 1290111951, 1159529086, 1026274029, 890183909, 751068118, 608702702, 462813852, 313066208, 159032142,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 340 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 210 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 60737457 61208290 1000000 tailC_130_1024 210 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 119915492172 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    119915492172 * 470833 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 340, (runPrimalTours 340 130 1024 40 (gsInitList180 340)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 340) (b := 130) (epsP := 1024) (s_sub_b := 210) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 60737457) (bp := 61208290) (p := 470833) (q := 1000000)
    (D := 1000000000) (A := 119915492172) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 340 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 168) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 340 172 44000 2 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 168) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 340 172 44000 16 u130 = c172_out := by
  have ha0 : runPrimalTours 340 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 340 172 44000 16 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 340 172 44000 t u130) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 340 172 44000 14 2 u130).trans
        ((congrArg (runPrimalTours 340 172 44000 2) ha0).trans h_c172_ch1))
  exact ha1

private theorem h_c5_closing_val :
    gsClosingVal 340 W14_D_FIN W14_EPS_172 (runCone 340 w14OuterCone c172_out) = 102615931 := by
  change gsClosingVal 340 172 44000 c172_out = 102615931
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 102615931 D24 (21289055 * 21289055) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 340 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 340 340 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 340 340 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 340, (gsSchedUQ24_180 340 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 340 w14OuterStages = (runPrimalTours 340 172 W14_EPS_172 16 (runPrimalTours 340 130 W14_EPS_PRE 40 (gsInitList180 340))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 340 w14OuterStages = (runPrimalTours 340 172 44000 16 (runPrimalTours 340 130 1024 40 (gsInitList180 340))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 340 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 340) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 340) (le_refl 340)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 340) (le_refl 340)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 102615931 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 340 W14_D_FIN W14_EPS_172
            (runCone 340 w14OuterCone (gsSchedUQ24_180 340 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 340 W14_D_FIN W14_EPS_172 (runCone 340 w14OuterCone c172_out) := hmono_n
      _ = 102615931 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((102615931 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((21289055 * 21289055 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
