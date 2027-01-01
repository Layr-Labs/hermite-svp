import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 323` Hermite Multiplier (`gamma = 18276098 / 1000000 = 18.276098`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x12` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `97495254` (`gamma_exact = 18.275932 <= 18.276098`).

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
def W14_GAMMA_NUM : Nat := 18276098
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
[0, 813335936, 1621620096, 2424852480, 3223033088, 4016161920, 4804238976, 5587264256, 6365237760, 7138159488,
  7906029440, 8668847616, 9426614016, 10179328640, 10926991488, 11669602560, 12407161856, 13139669376, 13867125120, 14589529088,
  15306881280, 16019181696, 16726430336, 17428627200, 18125772288, 18817865600, 19504907136, 20186896896, 20863834880, 21535721088,
  22202555520, 22864338176, 23521069056, 24172748160, 24819375488, 25460951040, 26097474816, 26728946816, 27355367040, 27976735488,
  28593052160, 29204317056, 29810530176, 30411691520, 31007801088, 31598858880, 32184864896, 32765819136, 33341721600, 33912572288,
  34478371200, 35039118336, 35594813696, 36145457280, 36691049088, 37231589120, 37767077376, 38297513856, 38822898560, 39343231488,
  39858512640, 40368742016, 40873919616, 41374045440, 41869119488, 42359141760, 42844112256, 43324030976, 43798897920, 44268713088,
  44733476480, 45193188096, 45647847936, 46097456000, 46542012288, 46981516800, 47415969536, 47845370496, 48269719680, 48689017088,
  49103262720, 49512456576, 49916598656, 50315688960, 50709727488, 51098714240, 51482649216, 51861532416, 52235363840, 52604143488,
  52967871360, 53326547456, 53680171776, 54028744320, 54372265088, 54710734080, 55044151296, 55372516736, 55695830400, 56014092288,
  56327302400, 56635460736, 56938567296, 57236622080, 57529625088, 57817576320, 58100475776, 58378323456, 58651119360, 58918863488,
  59181555840, 59439196416, 59691785216, 59939322240, 60181807488, 60419240960, 60651622656, 60878952576, 61101230720, 61318457088,
  61530631680, 61737754496, 61939825536, 62136844800, 62328812288, 62515728000, 62697591936, 62874404096, 63046164480, 63212873088,
  63374529920, 63531134976, 63682688256, 63829189760, 63970639488, 64107037440, 64238383616, 64364678016, 64485920640, 64602111488,
  64713250560, 64819337856, 64920373376, 65016357120, 65107289088, 65193169280, 65273997696, 65349774336, 65420499200, 65486172288,
  65546793600, 65602363136, 65652880896, 65698346880, 65738761088, 65774123520, 65804434176, 65829693056, 65849900160, 65865055488,
  65875159040, 65880210816, 65880210816, 65875159040, 65865055488, 65849900160, 65829693056, 65804434176, 65774123520, 65738761088,
  65698346880, 65652880896, 65602363136, 65546793600, 65486172288, 65420499200, 65349774336, 65273997696, 65193169280, 65107289088,
  65016357120, 64920373376, 64819337856, 64713250560, 64602111488, 64485920640, 64364678016, 64238383616, 64107037440, 63970639488,
  63829189760, 63682688256, 63531134976, 63374529920, 63212873088, 63046164480, 62874404096, 62697591936, 62515728000, 62328812288,
  62136844800, 61939825536, 61737754496, 61530631680, 61318457088, 61101230720, 60878952576, 60651622656, 60419240960, 60181807488,
  59939322240, 59691785216, 59439196416, 59181555840, 58918863488, 58651119360, 58378323456, 58100475776, 57817576320, 57529625088,
  57236622080, 56938567296, 56635460736, 56327302400, 56014092288, 55695830400, 55372516736, 55044151296, 54710734080, 54372265088,
  54028744320, 53680171776, 53326547456, 52967871360, 52604143488, 52235363840, 51861532416, 51482649216, 51098714240, 50709727488,
  50315688960, 49916598656, 49512456576, 49103262720, 48689017088, 48269719680, 47845370496, 47415969536, 46981516800, 46542012288,
  46097456000, 45647847936, 45193188096, 44733476480, 44268713088, 43798897920, 43324030976, 42844112256, 42359141760, 41869119488,
  41374045440, 40873919616, 40368742016, 39858512640, 39343231488, 38822898560, 38297513856, 37767077376, 37231589120, 36691049088,
  36145457280, 35594813696, 35039118336, 34478371200, 33912572288, 33341721600, 32765819136, 32184864896, 31598858880, 31007801088,
  30411691520, 29810530176, 29204317056, 28593052160, 27976735488, 27355367040, 26728946816, 26097474816, 25460951040, 24819375488,
  24172748160, 23521069056, 22864338176, 22202555520, 21535721088, 20863834880, 20186896896, 19504907136, 18817865600, 18125772288,
  17428627200, 16726430336, 16019181696, 15306881280, 14589529088, 13867125120, 13139669376, 12407161856, 11669602560, 10926991488,
  10179328640, 9426614016, 8668847616, 7906029440, 7138159488, 6365237760, 5587264256, 4804238976, 4016161920, 3223033088,
  2424852480, 1621620096, 813335936, 0]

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
[0, 117596788, 234478703, 350645884, 466098462, 580836560, 694860291, 808169759, 920765060, 1032646279,
  1143813490, 1254266755, 1364006126, 1473031644, 1581343336, 1688941216, 1795825284, 1901995529, 2007451926, 2112194431,
  2216222987, 2319537520, 2422137937, 2524024131, 2625195973, 2725653319, 2825396002, 2924423836, 3022736615, 3120334109,
  3217216066, 3313382211, 3408832244, 3503565839, 3597582644, 3690882280, 3783464338, 3875328380, 3966473939, 4056900514,
  4146607572, 4235594543, 4323860821, 4411405761, 4498228679, 4584328847, 4669705495, 4754357805, 4838284912, 4921485899,
  5003959796, 5085705573, 5166722142, 5247008349, 5326562971, 5405384712, 5483472198, 5560823970, 5637438476, 5713314065,
  5788448977, 5862841329, 5936489105, 6009390135, 6081542076, 6152942372, 6223593146, 6293496566, 6362654680, 6431069375,
  6498742583, 6565676200, 6631872805, 6697333617, 6762060461, 6826055127, 6889319368, 6951854898, 7013663394, 7074746496,
  7135105807, 7194742847, 7253659144, 7311856187, 7369335430, 7426098287, 7482146135, 7537480264, 7592101976, 7646012533,
  7699213160, 7751705042, 7803489276, 7854566970, 7904939193, 7954606975, 8003571306, 8051833137, 8099393379, 8146252901,
  8192412481, 8237872908, 8282634930, 8326699255, 8370066549, 8412737436, 8454713173, 8495995533, 8536584880, 8576481650,
  8615686120, 8654198522, 8692019161, 8729148178, 8765585668, 8801332411, 8836388403, 8870753592, 8904427878, 8937411113,
  8969703099, 9001303588, 9032212414, 9062429226, 9091953620, 9120785141, 9148923416, 9176367879, 9203117909, 9229172970,
  9254532325, 9279195620, 9303162143, 9326430971, 9349001119, 9370871537, 9392041111, 9412508820, 9432273415, 9451333575,
  9469687910, 9487334957, 9504273350, 9520501473, 9536017630, 9550820045, 9564907124, 9578277059, 9590927554, 9602856643,
  9614062171, 9624541714, 9634293065, 9643313573, 9651600878, 9659152067, 9665964412, 9672034984, 9677360717, 9681938447,
  9685764846, 9688836417, 9691149544, 9692700457, 9693485226, 9693499769, 9692739788, 9691200985, 9688878672, 9685767949,
  9681863699, 9677160567, 9671652946, 9665334967, 9658200470, 9650242993, 9641455745, 9631831668, 9621363206, 9610042384,
  9597860775, 9584809450, 9570878928, 9556059121, 9540339261, 9523707850, 9506152470, 9487659714, 9468215032, 9447802528,
  9426404715, 9404002152, 9380572995, 9356092333, 9330530469, 9304492957, 9277987719, 9251001376, 9223514944, 9195536364,
  9167062755, 9138184813, 9108728237, 9078773314, 9048317031, 9017356336, 8985888133, 8953909285, 8921416609, 8888406880,
  8854870922, 8820811323, 8786224715, 8751107680, 8715456751, 8679268409, 8642532891, 8605252770, 8567424365, 8529043950,
  8490107717, 8450605343, 8410539388, 8369905888, 8328700788, 8286919979, 8244559286, 8201614465, 8158081200, 8113948178,
  8069217871, 8023885741, 7977947169, 7931397455, 7884231818, 7836533164, 7788369871, 7739560601, 7690114966, 7640012687,
  7589248263, 7537831482, 7485741256, 7432971792, 7379612206, 7325561306, 7270812911, 7215360745, 7159198370, 7102319231,
  7044716651, 6986400927, 6927347896, 6867550437, 6807001234, 6745710842, 6683653580, 6620821659, 6557225787, 6492839026,
  6427710569, 6361793557, 6295059734, 6227500095, 6159105362, 6089866039, 6019793236, 5948856042, 5877044175, 5804347095,
  5730753921, 5656275965, 5580879213, 5504551808, 5427281562, 5349090217, 5269948623, 5189791397, 5108659087, 5026525221,
  4943352684, 4859167335, 4773909014, 4687613145, 4600205333, 4511706779, 4422088691, 4331330246, 4239415534, 4146320282,
  4052019013, 3956492830, 3859718098, 3761670317, 3662325763, 3561652125, 3459645367, 3356250158, 3251434669, 3145165342,
  3037406443, 2928119777, 2817265564, 2704800249, 2590678407, 2474850699, 2357275679, 2237881483, 2116606313, 1993383140,
  1868138442, 1740791530, 1611253979, 1479427227, 1345205714, 1208458345, 1069044155, 926801042, 781539420, 633036768,
  481021426, 325161616, 165036871, 0]

private def eVec130 : List Nat :=
[0, 17692062, 35229354, 52611348, 69837531, 86907408, 103820500, 120576346, 137174501, 153614535,
  169896035, 186018603, 201981858, 217785432, 233428974, 248912147, 264234629, 279396113, 294396303, 309234922,
  323911704, 338426396, 352778760, 366968571, 380995617, 394859697, 408560627, 422098231, 435472348, 448682828,
  461729534, 474612340, 487331131, 499885805, 512276270, 524502446, 536564264, 548461665, 560194601, 571763035,
  583166939, 594406296, 605481099, 616391351, 627137065, 637718262, 648134975, 658387243, 668475116, 678398653,
  688157923, 697753000, 707183970, 716450926, 725553970, 734493210, 743268766, 751880762, 760329331, 768614615,
  776736762, 784695928, 792492276, 800125975, 807597204, 814906146, 822054050, 829042154, 835871688, 842543871,
  849059914, 855421017, 861628374, 867683166, 873586567, 879339741, 884943844, 890400024, 895709417, 900873152,
  905892351, 910768125, 915501577, 920093803, 924545888, 928858910, 933033939, 937072038, 940974258, 944741645,
  948375237, 951876062, 955245142, 958483491, 961592113, 964572007, 967424163, 970149564, 972749185, 975223992,
  977574947, 979803002, 981909102, 983894186, 985759184, 987505021, 989132612, 990642867, 992036690, 993314975,
  994478611, 995528481, 996465458, 997290413, 998004206, 998607693, 999101722, 999487134, 999764767, 999935448,
  1000000000, 999959240, 999813978, 999565017, 999213156, 998759186, 998203892, 997548054, 996792445, 995937833,
  994984979, 993934639, 992787563, 991544495, 990206173, 988773330, 987246693, 985626984, 983914918, 982111207,
  980216554, 978231660, 976157219, 973993919, 971742444, 969403473, 966977678, 964465727, 961868283, 959186004,
  956419541, 953569544, 950636654, 947621509, 944524742, 941346980, 938088847, 934750961, 931333935, 927838378,
  924264894, 920614083, 916886539, 913082853, 909203611, 905249393, 901220776, 897118333, 892942632, 888694235,
  884373703, 879981590, 875518447, 870984820, 866381251, 861708278, 856966436, 852156254, 847278257, 842332968,
  837320904, 832242578, 827098501, 821889178, 816615111, 811276797, 805874732, 800409406, 794881305, 789290912,
  783638706, 777925164, 772150755, 766315950, 760421212, 754526474, 748631736, 742736998, 736842260, 730947522,
  725052784, 719158046, 713263308, 707368570, 701473832, 695579094, 689684356, 683789618, 677894880, 672000142,
  666105404, 660210666, 654315928, 648421190, 642526452, 636631714, 630736976, 624842238, 618947500, 613052762,
  607158024, 601263286, 595368548, 589473810, 583579072, 577684334, 571789596, 565894858, 560000120, 554105382,
  548210644, 542315906, 536421168, 530526430, 524631692, 518736954, 512842216, 506947478, 501052740, 495158002,
  489263264, 483368526, 477473788, 471579050, 465684312, 459789574, 453894836, 448000098, 442105360, 436210622,
  430315884, 424421146, 418526408, 412631670, 406736932, 400842194, 394947456, 389052718, 383157980, 377263242,
  371368504, 365473766, 359579028, 353684290, 347789552, 341894814, 336000076, 330105338, 324210600, 318315862,
  312421124, 306526386, 300631648, 294736910, 288842172, 282947434, 277052696, 271157958, 265263220, 259368482,
  253473744, 247579006, 241684268, 235789530, 229894792, 224000054, 218105316, 212210578, 206315840, 200421102,
  194526364, 188631626, 182736888, 176842150, 170947412, 165052674, 159157936, 153263198, 147368460, 141473722,
  135578984, 129684246, 123789508, 117894770, 112000032, 106105294, 100210556, 94315818, 88421080, 82526342,
  76631604, 70736866, 64842128, 58947390, 53052651, 47157912, 41263173, 35368434, 29473695, 23578956,
  17684217, 11789478, 5894739, 0]

private def u130 : List Nat :=
[0, 117596789, 234478704, 350645885, 466098463, 580836561, 694860292, 808169760, 920765061, 1032646280,
  1143813491, 1254266756, 1364006127, 1473031645, 1581343337, 1688941217, 1795825285, 1901995530, 2007451927, 2112194432,
  2216222988, 2319537521, 2422137938, 2524024132, 2625195974, 2725653320, 2825396003, 2924423837, 3022736616, 3120334110,
  3217216067, 3313382212, 3408832245, 3503565840, 3597582645, 3690882281, 3783464339, 3875328381, 3966473940, 4056900515,
  4146607573, 4235594544, 4323860822, 4411405762, 4498228680, 4584328848, 4669705496, 4754357806, 4838284913, 4921485900,
  5003959797, 5085705574, 5166722143, 5247008350, 5326562972, 5405384713, 5483472199, 5560823971, 5637438477, 5713314066,
  5788448978, 5862841330, 5936489106, 6009390136, 6081542077, 6152942373, 6223593147, 6293496567, 6362654681, 6431069376,
  6498742584, 6565676201, 6631872806, 6697333618, 6762060462, 6826055128, 6889319369, 6951854899, 7013663395, 7074746497,
  7135105808, 7194742848, 7253659145, 7311856188, 7369335431, 7426098288, 7482146136, 7537480265, 7592101977, 7646012534,
  7699213161, 7751705043, 7803489277, 7854566971, 7904939194, 7954606976, 8003571307, 8051833138, 8099393380, 8146252902,
  8192412482, 8237872909, 8282634931, 8326699256, 8370066550, 8412737437, 8454713174, 8495995534, 8536584881, 8576481651,
  8615686121, 8654198523, 8692019162, 8729148179, 8765585669, 8801332412, 8836388404, 8870753593, 8904427879, 8937411114,
  8969703100, 9001303589, 9032212415, 9062429227, 9091953621, 9120785142, 9148923417, 9176367880, 9203117910, 9229172971,
  9254532326, 9279195621, 9303162144, 9326430972, 9349001120, 9370871538, 9392041112, 9412508821, 9432273416, 9451333576,
  9469687911, 9487334958, 9504273351, 9520501474, 9536017631, 9550820046, 9564907125, 9578277060, 9590927555, 9602856644,
  9614062172, 9624541715, 9634293066, 9643313574, 9651600879, 9659152068, 9665964413, 9672034985, 9677360718, 9681938448,
  9685764847, 9688836418, 9691149545, 9692700458, 9693485227, 9693499770, 9692739789, 9691200986, 9688878673, 9685767950,
  9681863700, 9677160568, 9671652947, 9665334968, 9658200471, 9650242994, 9641455746, 9631831669, 9621363207, 9610042385,
  9597860776, 9584809451, 9570878929, 9556059122, 9540339262, 9523707851, 9506152471, 9487659715, 9468215033, 9447802529,
  9426404716, 9404002153, 9380572996, 9356092334, 9330530470, 9304492958, 9277987720, 9251001377, 9223514945, 9195536365,
  9167062756, 9138184814, 9108728238, 9078773315, 9048317032, 9017356337, 8985888134, 8953909286, 8921416610, 8888406881,
  8854870923, 8820811324, 8786224716, 8751107681, 8715456752, 8679268410, 8642532892, 8605252771, 8567424366, 8529043951,
  8490107718, 8450605344, 8410539389, 8369905889, 8328700789, 8286919980, 8244559287, 8201614466, 8158081201, 8113948179,
  8069217872, 8023885742, 7977947170, 7931397456, 7884231819, 7836533165, 7788369872, 7739560602, 7690114967, 7640012688,
  7589248264, 7537831483, 7485741257, 7432971793, 7379612207, 7325561307, 7270812912, 7215360746, 7159198371, 7102319232,
  7044716652, 6986400928, 6927347897, 6867550438, 6807001235, 6745710843, 6683653581, 6620821660, 6557225788, 6492839027,
  6427710570, 6361793558, 6295059735, 6227500096, 6159105363, 6089866040, 6019793237, 5948856043, 5877044176, 5804347096,
  5730753922, 5656275966, 5580879214, 5504551809, 5427281563, 5349090218, 5269948624, 5189791398, 5108659088, 5026525222,
  4943352685, 4859167336, 4773909015, 4687613146, 4600205334, 4511706780, 4422088692, 4331330247, 4239415535, 4146320283,
  4052019014, 3956492831, 3859718099, 3761670318, 3662325764, 3561652126, 3459645368, 3356250159, 3251434670, 3145165343,
  3037406444, 2928119778, 2817265565, 2704800250, 2590678408, 2474850700, 2357275680, 2237881484, 2116606314, 1993383141,
  1868138443, 1740791531, 1611253980, 1479427228, 1345205715, 1208458346, 1069044156, 926801043, 781539421, 633036769,
  481021427, 325161617, 165036872, 0]

private def c172_out : List Nat :=
[0, 97495255, 194396438, 290704580, 386420586, 481545315, 576079719, 670024702, 763381180, 856150188,
  948332548, 1039929035, 1130940435, 1221367571, 1311211192, 1400472027, 1489150788, 1577248166, 1664764836, 1751701483,
  1838058772, 1923837321, 2009037727, 2093660601, 2177706532, 2261176154, 2344070018, 2426388562, 2508132268, 2589301598,
  2669897538, 2749920056, 2829369586, 2908246542, 2986551319, 3064284291, 3141445811, 3218036212, 3294055806, 3369504850,
  3444383614, 3518692348, 3592431280, 3665600617, 3738200543, 3810231185, 3881692684, 3952585160, 4022908708, 4092663403,
  4161849258, 4230466301, 4298514537, 4365993947, 4432904489, 4499246096, 4565018677, 4630222117, 4694856235, 4758920866,
  4822415819, 4885340878, 4947695800, 5009480316, 5070694641, 5131339385, 5191414102, 5250918403, 5309851783, 5368213710,
  5426003710, 5483221189, 5539865524, 5595936614, 5651433768, 5706356266, 5760703353, 5814474242, 5867668113, 5920284111,
  5972321446, 6023779192, 6074656387, 6124952033, 6174665198, 6223794806, 6272339742, 6320298960, 6367671263, 6414455748,
  6460651244, 6506256422, 6551269909, 6595690285, 6639516084, 6682745913, 6725378207, 6767411350, 6808843675, 6849673460,
  6889899059, 6929518639, 6968530307, 7006932111, 7044722236, 7081898709, 7118459187, 7154401577, 7189723645, 7224422952,
  7258497224, 7291943852, 7324760446, 7356944198, 7388492440, 7419402351, 7449671005, 7479295401, 7508272414, 7536598789,
  7564271179, 7591286120, 7617640025, 7643329189, 7668349742, 7692697810, 7716369223, 7739359647, 7761664578, 7783279332,
  7804199028, 7824418581, 7843932684, 7862735795, 7880822116, 7898185642, 7914819985, 7930718432, 7945873919, 7960278995,
  7973925781, 7986805929, 7998910564, 8010230247, 8020754828, 8030473395, 8039374150, 8047444257, 8054669653, 8061034763,
  8066522154, 8071112008, 8074780485, 8078064597, 8080962639, 8083472881, 8085593581, 8087384579, 8088873121, 8089964786,
  8090657771, 8090945987, 8090831859, 8090313528, 8089389114, 8088056716, 8086310027, 8084151498, 8081579169, 8078591057,
  8075185161, 8071354936, 8067093751, 8062408650, 8057306758, 8051767465, 8045783912, 8039372647, 8032526777, 8025248842,
  8017560532, 8009426071, 8000838315, 7991799755, 7982317820, 7972380304, 7961984777, 7951128770, 7939809806, 7928025366,
  7915778003, 7903065169, 7889879110, 7876217170, 7862081937, 7847470722, 7832391445, 7816830725, 7800769574, 7784215932,
  7767166915, 7749713215, 7731680529, 7713149140, 7694116034, 7674578154, 7654532403, 7633975639, 7612904677, 7591316287,
  7569201292, 7546562275, 7523395865, 7499698641, 7475467133, 7450697817, 7425380928, 7399519034, 7373108450, 7346145447,
  7318626213, 7290540421, 7261890627, 7232672862, 7202883067, 7172517129, 7141570868, 7110040037, 7077920314, 7045200381,
  7011882706, 6977962746, 6943435877, 6908297394, 6872542511, 6836254128, 6799500617, 6762100635, 6724063788, 6685369792,
  6646013140, 6606003613, 6565320117, 6523956852, 6482002928, 6439357146, 6396013318, 6351965160, 6307206229, 6261729960,
  6215529669, 6168615645, 6120963718, 6072566758, 6023417440, 5973526310, 5922867678, 5871433745, 5819235210, 5766245125,
  5712512672, 5657990982, 5602651788, 5546486074, 5489484550, 5431637707, 5372956644, 5313410435, 5252988786, 5191681142,
  5129476609, 5066386483, 5002376734, 4937435490, 4871550546, 4804743626, 4736985561, 4668210950, 4598460321, 4527707180,
  4455914392, 4383107792, 4309227197, 4234308006, 4158275797, 4081151744, 4002907026, 3923520790, 3842977094, 3761251630,
  3678318885, 3594159923, 3508751069, 3422067780, 3334086285, 3244774225, 3154127510, 3062090752, 2968632061, 2873717813,
  2777312202, 2679376956, 2579872210, 2478754316, 2375977746, 2271493048, 2165258650, 2057202549, 1947262787, 1835372157,
  1721456933, 1605436189, 1487221224, 1366713152, 1243806021, 1118368259, 990258305, 859313288, 725342600, 588122287,
  447378541, 302776001, 153887039, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 323 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 193 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 55809786 56242420 1000000 tailC_130_1024 193 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 109979265410 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    109979265410 * 432634 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 323, (runPrimalTours 323 130 1024 40 (gsInitList180 323)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 323) (b := 130) (epsP := 1024) (s_sub_b := 193) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 55809786) (bp := 56242420) (p := 432634) (q := 1000000)
    (D := 1000000000) (A := 109979265410) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 323 172 44000 12 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 151) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 323 W14_D_FIN W14_EPS_172 (runCone 323 w14OuterCone c172_out) = 97495254 := by
  change gsClosingVal 323 172 44000 c172_out = 97495254
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 97495254 D24 (18276098 * 18276098) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 323 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 323 323 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 323 323 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 323, (gsSchedUQ24_180 323 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 323 w14OuterStages = (runPrimalTours 323 172 W14_EPS_172 12 (runPrimalTours 323 130 W14_EPS_PRE 40 (gsInitList180 323))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 323 w14OuterStages = (runPrimalTours 323 172 44000 12 (runPrimalTours 323 130 1024 40 (gsInitList180 323))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 12 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 323 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 323) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 323) (le_refl 323)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 323) (le_refl 323)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 97495254 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 323 W14_D_FIN W14_EPS_172
            (runCone 323 w14OuterCone (gsSchedUQ24_180 323 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 323 W14_D_FIN W14_EPS_172 (runCone 323 w14OuterCone c172_out) := hmono_n
      _ = 97495254 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((97495254 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((18276098 * 18276098 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
