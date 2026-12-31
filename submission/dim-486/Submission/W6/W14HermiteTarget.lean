import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 486` Hermite Multiplier (`gamma = 758378 / 10000 = 75.837800`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 171x7 -> 172x21` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `145243514` (`gamma_exact = 75.837586 <= 75.837800`).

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
def W14_GAMMA_NUM : Nat := 758378
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 171 7 W14_EPS_172
  , .primal 172 21 W14_EPS_172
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
[0, 1225055680, 2445059584, 3660011712, 4869912064, 6074760640, 7274557440, 8469302464, 9658995712, 10843637184,
  12023226880, 13197764800, 14367250944, 15531685312, 16691067904, 17845398720, 18994677760, 20138905024, 21278080512, 22412204224,
  23541276160, 24665296320, 25784264704, 26898181312, 28007046144, 29110859200, 30209620480, 31303329984, 32391987712, 33475593664,
  34554147840, 35627650240, 36696100864, 37759499712, 38817846784, 39871142080, 40919385600, 41962577344, 43000717312, 44033805504,
  45061841920, 46084826560, 47102759424, 48115640512, 49123469824, 50126247360, 51123973120, 52116647104, 53104269312, 54086839744,
  55064358400, 56036825280, 57004240384, 57966603712, 58923915264, 59876175040, 60823383040, 61765539264, 62702643712, 63634696384,
  64561697280, 65483646400, 66400543744, 67312389312, 68219183104, 69120925120, 70017615360, 70909253824, 71795840512, 72677375424,
  73553858560, 74425289920, 75291669504, 76152997312, 77009273344, 77860497600, 78706670080, 79547790784, 80383859712, 81214876864,
  82040842240, 82861755840, 83677617664, 84488427712, 85294185984, 86094892480, 86890547200, 87681150144, 88466701312, 89247200704,
  90022648320, 90793044160, 91558388224, 92318680512, 93073921024, 93824109760, 94569246720, 95309331904, 96044365312, 96774346944,
  97499276800, 98219154880, 98933981184, 99643755712, 100348478464, 101048149440, 101742768640, 102432336064, 103116851712, 103796315584,
  104470727680, 105140088000, 105804396544, 106463653312, 107117858304, 107767011520, 108411112960, 109050162624, 109684160512, 110313106624,
  110937000960, 111555843520, 112169634304, 112778373312, 113382060544, 113980696000, 114574279680, 115162811584, 115746291712, 116324720064,
  116898096640, 117466421440, 118029694464, 118587915712, 119141085184, 119689202880, 120232268800, 120770282944, 121303245312, 121831155904,
  122354014720, 122871821760, 123384577024, 123892280512, 124394932224, 124892532160, 125385080320, 125872576704, 126355021312, 126832414144,
  127304755200, 127772044480, 128234281984, 128691467712, 129143601664, 129590683840, 130032714240, 130469692864, 130901619712, 131328494784,
  131750318080, 132167089600, 132578809344, 132985477312, 133387093504, 133783657920, 134175170560, 134561631424, 134943040512, 135319397824,
  135690703360, 136056957120, 136418159104, 136774309312, 137125407744, 137471454400, 137812449280, 138148392384, 138479283712, 138805123264,
  139125911040, 139441647040, 139752331264, 140057963712, 140358544384, 140654073280, 140944550400, 141229975744, 141510349312, 141785671104,
  142055941120, 142321159360, 142581325824, 142836440512, 143086503424, 143331514560, 143571473920, 143806381504, 144036237312, 144261041344,
  144480793600, 144695494080, 144905142784, 145109739712, 145309284864, 145503778240, 145693219840, 145877609664, 146056947712, 146231233984,
  146400468480, 146564651200, 146723782144, 146877861312, 147026888704, 147170864320, 147309788160, 147443660224, 147572480512, 147696249024,
  147814965760, 147928630720, 148037243904, 148140805312, 148239314944, 148332772800, 148421178880, 148504533184, 148582835712, 148656086464,
  148724285440, 148787432640, 148845528064, 148898571712, 148946563584, 148989503680, 149027392000, 149060228544, 149088013312, 149110746304,
  149128427520, 149141056960, 149148634624, 149151160512, 149148634624, 149141056960, 149128427520, 149110746304, 149088013312, 149060228544,
  149027392000, 148989503680, 148946563584, 148898571712, 148845528064, 148787432640, 148724285440, 148656086464, 148582835712, 148504533184,
  148421178880, 148332772800, 148239314944, 148140805312, 148037243904, 147928630720, 147814965760, 147696249024, 147572480512, 147443660224,
  147309788160, 147170864320, 147026888704, 146877861312, 146723782144, 146564651200, 146400468480, 146231233984, 146056947712, 145877609664,
  145693219840, 145503778240, 145309284864, 145109739712, 144905142784, 144695494080, 144480793600, 144261041344, 144036237312, 143806381504,
  143571473920, 143331514560, 143086503424, 142836440512, 142581325824, 142321159360, 142055941120, 141785671104, 141510349312, 141229975744,
  140944550400, 140654073280, 140358544384, 140057963712, 139752331264, 139441647040, 139125911040, 138805123264, 138479283712, 138148392384,
  137812449280, 137471454400, 137125407744, 136774309312, 136418159104, 136056957120, 135690703360, 135319397824, 134943040512, 134561631424,
  134175170560, 133783657920, 133387093504, 132985477312, 132578809344, 132167089600, 131750318080, 131328494784, 130901619712, 130469692864,
  130032714240, 129590683840, 129143601664, 128691467712, 128234281984, 127772044480, 127304755200, 126832414144, 126355021312, 125872576704,
  125385080320, 124892532160, 124394932224, 123892280512, 123384577024, 122871821760, 122354014720, 121831155904, 121303245312, 120770282944,
  120232268800, 119689202880, 119141085184, 118587915712, 118029694464, 117466421440, 116898096640, 116324720064, 115746291712, 115162811584,
  114574279680, 113980696000, 113382060544, 112778373312, 112169634304, 111555843520, 110937000960, 110313106624, 109684160512, 109050162624,
  108411112960, 107767011520, 107117858304, 106463653312, 105804396544, 105140088000, 104470727680, 103796315584, 103116851712, 102432336064,
  101742768640, 101048149440, 100348478464, 99643755712, 98933981184, 98219154880, 97499276800, 96774346944, 96044365312, 95309331904,
  94569246720, 93824109760, 93073921024, 92318680512, 91558388224, 90793044160, 90022648320, 89247200704, 88466701312, 87681150144,
  86890547200, 86094892480, 85294185984, 84488427712, 83677617664, 82861755840, 82040842240, 81214876864, 80383859712, 79547790784,
  78706670080, 77860497600, 77009273344, 76152997312, 75291669504, 74425289920, 73553858560, 72677375424, 71795840512, 70909253824,
  70017615360, 69120925120, 68219183104, 67312389312, 66400543744, 65483646400, 64561697280, 63634696384, 62702643712, 61765539264,
  60823383040, 59876175040, 58923915264, 57966603712, 57004240384, 56036825280, 55064358400, 54086839744, 53104269312, 52116647104,
  51123973120, 50126247360, 49123469824, 48115640512, 47102759424, 46084826560, 45061841920, 44033805504, 43000717312, 41962577344,
  40919385600, 39871142080, 38817846784, 37759499712, 36696100864, 35627650240, 34554147840, 33475593664, 32391987712, 31303329984,
  30209620480, 29110859200, 28007046144, 26898181312, 25784264704, 24665296320, 23541276160, 22412204224, 21278080512, 20138905024,
  18994677760, 17845398720, 16691067904, 15531685312, 14367250944, 13197764800, 12023226880, 10843637184, 9658995712, 8469302464,
  7274557440, 6074760640, 4869912064, 3660011712, 2445059584, 1225055680, 0]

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
[0, 175654095, 350588263, 524802494, 698296782, 871071122, 1043125509, 1214459939, 1385074411, 1554968925,
  1724143482, 1892598084, 2060332736, 2227347443, 2393642212, 2559217052, 2724071973, 2888206987, 3051622107, 3214317347,
  3376292724, 3537548255, 3698083960, 3857899858, 4016995972, 4175372325, 4333028942, 4489965848, 4646183071, 4801680639,
  4956458581, 5110516928, 5263855711, 5416474963, 5568374718, 5719555010, 5870015874, 6019757346, 6168779464, 6317082264,
  6464665785, 6611530066, 6757675145, 6903101062, 7047807856, 7191795568, 7335064237, 7477613903, 7619444606, 7760556386,
  7900949281, 8040623331, 8179578575, 8317815050, 8455332793, 8592131840, 8728212227, 8863573987, 8998217154, 9132141759,
  9265347832, 9397835402, 9529604495, 9660655135, 9790987345, 9920601145, 10049496553, 10177673584, 10305132250, 10431872560,
  10557894520, 10683198133, 10807783398, 10931650310, 11054798859, 11177229033, 11298940814, 11419934179, 11540209100, 11659765545,
  11778603474, 11896722843, 12014123600, 12130805688, 12246769042, 12362013590, 12476539252, 12590345939, 12703433555, 12815801993,
  12927451138, 13038380863, 13148591030, 13258081491, 13366852085, 13474902637, 13582232958, 13688842844, 13794732075, 13899900413,
  14004347637, 14108073545, 14211077953, 14313360692, 14414921610, 14515760570, 14615877457, 14715272164, 14813944602, 14911894693,
  15009122376, 15105627602, 15201410337, 15296470557, 15390808253, 15484423427, 15577316093, 15669486275, 15760934010, 15851659344,
  15941662334, 16030943046, 16119501557, 16207337951, 16294452322, 16380844772, 16466515411, 16551464356, 16635691733, 16719197673,
  16801982314, 16884045801, 16965388284, 17046009920, 17125910869, 17205091297, 17283551374, 17361291274, 17438311175, 17514611259,
  17590191716, 17665052747, 17739194556, 17812617347, 17885321326, 17957306699, 18028573673, 18099122453, 18168953244, 18238066256,
  18306461697, 18374139773, 18441100687, 18507344641, 18572871832, 18637682454, 18701776699, 18765154754, 18827816803, 18889763023,
  18950993588, 19011508665, 19071308417, 19130393001, 19188762566, 19246417258, 19303357216, 19359582571, 19415093446, 19469889954,
  19523972200, 19577340278, 19629994274, 19681934262, 19733160304, 19783672452, 19833470747, 19882555216, 19930925873, 19978582719,
  20025525742, 20071754916, 20117270199, 20162071532, 20206158842, 20249532037, 20292191008, 20334135628, 20375365751, 20415881211,
  20455681823, 20494767379, 20533137650, 20570792384, 20607731306, 20643954116, 20679460488, 20714250070, 20748322483, 20781677318,
  20814314138, 20846232474, 20877431827, 20907911662, 20937671410, 20966710465, 20995028182, 21022623877, 21049496822, 21075646247,
  21101071334, 21125771218, 21149744983, 21172991657, 21195510211, 21217299557, 21238358541, 21258685940, 21278280458, 21297140721,
  21315265270, 21332652553, 21349300920, 21365208609, 21380373738, 21394794291, 21408468099, 21421392817, 21433565890, 21444989441,
  21455665638, 21465596530, 21474784002, 21483229987, 21490936381, 21497905763, 21504139352, 21509638973, 21514406417, 21518443435,
  21521751742, 21524333015, 21526188894, 21527320982, 21527730799, 21527419873, 21526389693, 21524641713, 21522177347, 21518997972,
  21515104879, 21510499368, 21505182702, 21499156106, 21492420765, 21484977776, 21476828247, 21467973247, 21458413806, 21448150914,
  21437185522, 21425518541, 21413150840, 21400083197, 21386316401, 21371851200, 21356688303, 21340828374, 21324272038, 21307020552,
  21289075689, 21270437813, 21251107361, 21231084608, 21210369787, 21188963203, 21166864997, 21144075264, 21120594784, 21096423553,
  21071561519, 21046008582, 21019764594, 20992829357, 20965202623, 20936884226, 20907873815, 20878170987, 20847775285, 20816686337,
  20784903577, 20752426384, 20719254222, 20685386354, 20650822426, 20615561726, 20579603331, 20542946256, 20505589451, 20467531802,
  20428772288, 20389309660, 20349142597, 20308269709, 20266689533, 20224400703, 20181401603, 20137690537, 20093265729, 20048125585,
  20002268297, 19955691570, 19908393436, 19860371741, 19811624061, 19762148190, 19711941475, 19661001557, 19609325523, 19556910645,
  19503753994, 19449852504, 19395203011, 19339802187, 19283646535, 19226732439, 19169056129, 19110613675, 19051400995, 18991413791,
  18930647765, 18869098229, 18806760284, 18743628811, 18679698456, 18614963612, 18549418410, 18483056690, 18415871990, 18347857519,
  18279006219, 18209310534, 18138762489, 18067353657, 17995075109, 17921917364, 17847870334, 17772923251, 17697064617, 17620282014,
  17542562035, 17463890131, 17384250404, 17303625368, 17221995582, 17139339202, 17055631317, 16970842231, 16885577496, 16799845035,
  16713631469, 16626917814, 16539712011, 16452011179, 16363906014, 16275222215, 16186040069, 16096356563, 16006168645, 15915473219,
  15824267148, 15732547249, 15640310297, 15547547116, 15454260294, 15360446463, 15266102205, 15171224053, 15075808488, 14979845747,
  14883338403, 14786282775, 14688675137, 14590511681, 14491782084, 14392488907, 14292628184, 14192195861, 14091187829, 13989599913,
  13887427869, 13784667382, 13681307137, 13577349607, 13472790254, 13367624459, 13261847522, 13155454662, 13048528785, 12941138269,
  12833101776, 12724428918, 12615099416, 12505107770, 12394463766, 12283146317, 12171149630, 12058562821, 11945284698, 11831309080,
  11716629691, 11601240093, 11485133731, 11368303928, 11250760981, 11132480727, 11013456045, 10893679619, 10773162004, 10651877519,
  10529818375, 10406995280, 10283381296, 10159025616, 10033881381, 9907920335, 9781133473, 9653511517, 9525044971, 9395744945,
  9265580528, 9134541438, 9002617135, 8869796738, 8736091559, 8601467584, 8465912956, 8329415487, 8191996919, 8053628102,
  7914243653, 7773884120, 7632523031, 7490123271, 7346710699, 7202225155, 7056702063, 6910067028, 6762341251, 6613495940,
  6463510272, 6312368337, 6160045862, 6006517370, 5851763964, 5695762009, 5538487005, 5379915228, 5220014367, 5058780386,
  4896157954, 4732115242, 4566618692, 4399632570, 4231118681, 4061037245, 3889344707, 3715995642, 3540940711, 3364138468,
  3185517049, 3005014656, 2822564260, 2638092340, 2451518205, 2262753431, 2071699456, 1878250720, 1682276128, 1483634715,
  1282164379, 1077675534, 869945659, 658703094, 443616061, 224264093, 0]

private def eVec130 : List Nat :=
[0, 9720393, 19403996, 29050512, 38659648, 48231114, 57764624, 67259893, 76716639, 86134584,
  95513453, 104852972, 114152873, 123412887, 132632752, 141812206, 150950990, 160048850, 169105532, 178120789,
  187094371, 196026037, 204915545, 213762656, 222567136, 231328752, 240047275, 248722478, 257354138, 265942033,
  274485945, 282985658, 291440962, 299851645, 308217500, 316538325, 324813917, 333044078, 341228612, 349367326,
  357460030, 365506537, 373506662, 381460222, 389367039, 397226936, 405039740, 412805278, 420523383, 428193888,
  435816632, 443391452, 450918191, 458396695, 465826810, 473208386, 480541277, 487825337, 495060423, 502246398,
  509383122, 516470463, 523508286, 530496465, 537434870, 544323378, 551161866, 557950216, 564688309, 571376031,
  578013271, 584599917, 591135863, 597621004, 604055237, 610438461, 616770579, 623051495, 629281116, 635459351,
  641586110, 647661309, 653684862, 659656688, 665576707, 671444842, 677261017, 683025160, 688737199, 694397067,
  700004696, 705560023, 711062985, 716513522, 721911576, 727257092, 732550015, 737790294, 742977879, 748112722,
  753194781, 758224013, 763200385, 768123862, 772994416, 777812021, 782576656, 787288303, 791946946, 796552573,
  801105177, 805604752, 810051297, 814444813, 818785304, 823072779, 827307246, 831488721, 835617220, 839692761,
  843715368, 847685064, 851601879, 855465841, 859276985, 863035346, 866740962, 870393875, 873994127, 877541764,
  881036835, 884479389, 887869481, 891207164, 894492497, 897725539, 900906352, 904035000, 907111549, 910136068,
  913108625, 916029294, 918898149, 921715265, 924480721, 927194597, 929856974, 932467935, 935027567, 937535955,
  939993189, 942399359, 944754556, 947058875, 949312410, 951515259, 953667518, 955769289, 957820673, 959821771,
  961772687, 963673528, 965524400, 967325411, 969076670, 970778288, 972430376, 974033049, 975586419, 977090603,
  978545716, 979951878, 981309205, 982617819, 983877840, 985089390, 986252592, 987367570, 988434449, 989453353,
  990424411, 991347750, 992223498, 993051784, 993832738, 994566492, 995253177, 995892926, 996485872, 997032148,
  997531890, 997985232, 998392312, 998753264, 999068228, 999337340, 999560740, 999738565, 999870957, 999958055,
  1000000000, 999996933, 999948996, 999856332, 999719082, 999537390, 999311400, 999041256, 998727102, 998369083,
  997967343, 997522030, 997033288, 996501264, 995926105, 995307956, 994646966, 993943282, 993197052, 992408422,
  991577543, 990704561, 989789627, 988832888, 987834493, 986794592, 985713335, 984590870, 983427348, 982223084,
  980978392, 979693582, 978368964, 977004843, 975601523, 974159307, 972678492, 971159377, 969602255, 968007419,
  966375159, 964705763, 962999517, 961256703, 959477605, 957662499, 955811664, 953925375, 952003903, 950047520,
  948056494, 946031092, 943971578, 941878215, 939751263, 937590979, 935397622, 933171445, 930912700, 928621638,
  926298508, 923943556, 921557027, 919139165, 916690209, 914210400, 911699974, 909159167, 906588213, 903987344,
  901356790, 898696778, 896007537, 893289290, 890542260, 887766670, 884962739, 882130684, 879270723, 876383069,
  873467937, 870525536, 867556077, 864559769, 861536817, 858487427, 855411801, 852310143, 849182651, 846029526,
  842850963, 839647158, 836418307, 833164601, 829886231, 826583388, 823256260, 819905033, 816529892, 813131023,
  809708606, 806262824, 802793857, 799301881, 795787075, 792249615, 788689673, 785107424, 781503039, 777876687,
  774228539, 770558762, 766867522, 763154984, 759421313, 755666669, 751891216, 748095113, 744278519, 740441592,
  736584487, 732707360, 728810366, 724893657, 720957384, 717001698, 713026749, 709032685, 705019652, 700987797,
  696937264, 692868197, 688780739, 684675031, 680551214, 676409426, 672249806, 668072491, 663877618, 659665321,
  655435735, 651188992, 646925224, 642644562, 638347137, 634033077, 629702511, 625355564, 620992364, 616613034,
  612217700, 607806485, 603379510, 598936897, 594478765, 590005235, 585516426, 581012454, 576508482, 572004510,
  567500538, 562996566, 558492594, 553988622, 549484650, 544980678, 540476706, 535972734, 531468762, 526964790,
  522460818, 517956846, 513452874, 508948902, 504444930, 499940958, 495436986, 490933014, 486429042, 481925070,
  477421098, 472917126, 468413154, 463909182, 459405210, 454901238, 450397266, 445893294, 441389322, 436885350,
  432381378, 427877406, 423373434, 418869462, 414365490, 409861518, 405357546, 400853574, 396349602, 391845630,
  387341658, 382837686, 378333714, 373829742, 369325770, 364821798, 360317826, 355813854, 351309882, 346805910,
  342301938, 337797966, 333293994, 328790022, 324286050, 319782078, 315278106, 310774134, 306270162, 301766190,
  297262218, 292758245, 288254272, 283750299, 279246326, 274742353, 270238380, 265734407, 261230434, 256726461,
  252222488, 247718515, 243214542, 238710569, 234206596, 229702623, 225198650, 220694677, 216190704, 211686731,
  207182758, 202678785, 198174812, 193670839, 189166866, 184662893, 180158920, 175654947, 171150974, 166647001,
  162143028, 157639055, 153135082, 148631109, 144127136, 139623163, 135119190, 130615217, 126111244, 121607271,
  117103298, 112599325, 108095352, 103591379, 99087406, 94583433, 90079460, 85575487, 81071514, 76567541,
  72063568, 67559595, 63055622, 58551649, 54047676, 49543703, 45039730, 40535757, 36031784, 31527811,
  27023838, 22519865, 18015892, 13511919, 9007946, 4503973, 0]

private def u130 : List Nat :=
[0, 175654096, 350588264, 524802495, 698296783, 871071123, 1043125510, 1214459940, 1385074412, 1554968926,
  1724143483, 1892598085, 2060332737, 2227347444, 2393642213, 2559217053, 2724071974, 2888206988, 3051622108, 3214317348,
  3376292725, 3537548256, 3698083961, 3857899859, 4016995973, 4175372326, 4333028943, 4489965849, 4646183072, 4801680640,
  4956458582, 5110516929, 5263855712, 5416474964, 5568374719, 5719555011, 5870015875, 6019757347, 6168779465, 6317082265,
  6464665786, 6611530067, 6757675146, 6903101063, 7047807857, 7191795569, 7335064238, 7477613904, 7619444607, 7760556387,
  7900949282, 8040623332, 8179578576, 8317815051, 8455332794, 8592131841, 8728212228, 8863573988, 8998217155, 9132141760,
  9265347833, 9397835403, 9529604496, 9660655136, 9790987346, 9920601146, 10049496554, 10177673585, 10305132251, 10431872561,
  10557894521, 10683198134, 10807783399, 10931650311, 11054798860, 11177229034, 11298940815, 11419934180, 11540209101, 11659765546,
  11778603475, 11896722844, 12014123601, 12130805689, 12246769043, 12362013591, 12476539253, 12590345940, 12703433556, 12815801994,
  12927451139, 13038380864, 13148591031, 13258081492, 13366852086, 13474902638, 13582232959, 13688842845, 13794732076, 13899900414,
  14004347638, 14108073546, 14211077954, 14313360693, 14414921611, 14515760571, 14615877458, 14715272165, 14813944603, 14911894694,
  15009122377, 15105627603, 15201410338, 15296470558, 15390808254, 15484423428, 15577316094, 15669486276, 15760934011, 15851659345,
  15941662335, 16030943047, 16119501558, 16207337952, 16294452323, 16380844773, 16466515412, 16551464357, 16635691734, 16719197674,
  16801982315, 16884045802, 16965388285, 17046009921, 17125910870, 17205091298, 17283551375, 17361291275, 17438311176, 17514611260,
  17590191717, 17665052748, 17739194557, 17812617348, 17885321327, 17957306700, 18028573674, 18099122454, 18168953245, 18238066257,
  18306461698, 18374139774, 18441100688, 18507344642, 18572871833, 18637682455, 18701776700, 18765154755, 18827816804, 18889763024,
  18950993589, 19011508666, 19071308418, 19130393002, 19188762567, 19246417259, 19303357217, 19359582572, 19415093447, 19469889955,
  19523972201, 19577340279, 19629994275, 19681934263, 19733160305, 19783672453, 19833470748, 19882555217, 19930925874, 19978582720,
  20025525743, 20071754917, 20117270200, 20162071533, 20206158843, 20249532038, 20292191009, 20334135629, 20375365752, 20415881212,
  20455681824, 20494767380, 20533137651, 20570792385, 20607731307, 20643954117, 20679460489, 20714250071, 20748322484, 20781677319,
  20814314139, 20846232475, 20877431828, 20907911663, 20937671411, 20966710466, 20995028183, 21022623878, 21049496823, 21075646248,
  21101071335, 21125771219, 21149744984, 21172991658, 21195510212, 21217299558, 21238358542, 21258685941, 21278280459, 21297140722,
  21315265271, 21332652554, 21349300921, 21365208610, 21380373739, 21394794292, 21408468100, 21421392818, 21433565891, 21444989442,
  21455665639, 21465596531, 21474784003, 21483229988, 21490936382, 21497905764, 21504139353, 21509638974, 21514406418, 21518443436,
  21521751743, 21524333016, 21526188895, 21527320983, 21527730800, 21527419874, 21526389694, 21524641714, 21522177348, 21518997973,
  21515104880, 21510499369, 21505182703, 21499156107, 21492420766, 21484977777, 21476828248, 21467973248, 21458413807, 21448150915,
  21437185523, 21425518542, 21413150841, 21400083198, 21386316402, 21371851201, 21356688304, 21340828375, 21324272039, 21307020553,
  21289075690, 21270437814, 21251107362, 21231084609, 21210369788, 21188963204, 21166864998, 21144075265, 21120594785, 21096423554,
  21071561520, 21046008583, 21019764595, 20992829358, 20965202624, 20936884227, 20907873816, 20878170988, 20847775286, 20816686338,
  20784903578, 20752426385, 20719254223, 20685386355, 20650822427, 20615561727, 20579603332, 20542946257, 20505589452, 20467531803,
  20428772289, 20389309661, 20349142598, 20308269710, 20266689534, 20224400704, 20181401604, 20137690538, 20093265730, 20048125586,
  20002268298, 19955691571, 19908393437, 19860371742, 19811624062, 19762148191, 19711941476, 19661001558, 19609325524, 19556910646,
  19503753995, 19449852505, 19395203012, 19339802188, 19283646536, 19226732440, 19169056130, 19110613676, 19051400996, 18991413792,
  18930647766, 18869098230, 18806760285, 18743628812, 18679698457, 18614963613, 18549418411, 18483056691, 18415871991, 18347857520,
  18279006220, 18209310535, 18138762490, 18067353658, 17995075110, 17921917365, 17847870335, 17772923252, 17697064618, 17620282015,
  17542562036, 17463890132, 17384250405, 17303625369, 17221995583, 17139339203, 17055631318, 16970842232, 16885577497, 16799845036,
  16713631470, 16626917815, 16539712012, 16452011180, 16363906015, 16275222216, 16186040070, 16096356564, 16006168646, 15915473220,
  15824267149, 15732547250, 15640310298, 15547547117, 15454260295, 15360446464, 15266102206, 15171224054, 15075808489, 14979845748,
  14883338404, 14786282776, 14688675138, 14590511682, 14491782085, 14392488908, 14292628185, 14192195862, 14091187830, 13989599914,
  13887427870, 13784667383, 13681307138, 13577349608, 13472790255, 13367624460, 13261847523, 13155454663, 13048528786, 12941138270,
  12833101777, 12724428919, 12615099417, 12505107771, 12394463767, 12283146318, 12171149631, 12058562822, 11945284699, 11831309081,
  11716629692, 11601240094, 11485133732, 11368303929, 11250760982, 11132480728, 11013456046, 10893679620, 10773162005, 10651877520,
  10529818376, 10406995281, 10283381297, 10159025617, 10033881382, 9907920336, 9781133474, 9653511518, 9525044972, 9395744946,
  9265580529, 9134541439, 9002617136, 8869796739, 8736091560, 8601467585, 8465912957, 8329415488, 8191996920, 8053628103,
  7914243654, 7773884121, 7632523032, 7490123272, 7346710700, 7202225156, 7056702064, 6910067029, 6762341252, 6613495941,
  6463510273, 6312368338, 6160045863, 6006517371, 5851763965, 5695762010, 5538487006, 5379915229, 5220014368, 5058780387,
  4896157955, 4732115243, 4566618693, 4399632571, 4231118682, 4061037246, 3889344708, 3715995643, 3540940712, 3364138469,
  3185517050, 3005014657, 2822564261, 2638092341, 2451518206, 2262753432, 2071699457, 1878250721, 1682276129, 1483634716,
  1282164380, 1077675535, 869945660, 658703095, 443616062, 224264094, 0]

private def c171_out : List Nat :=
[0, 146392705, 292185890, 437379578, 581973798, 725968583, 869363971, 1012160005, 1154356733, 1295954206,
  1436952480, 1577351614, 1717151672, 1856352722, 1994954835, 2132958086, 2270362553, 2407168318, 2543375465, 2678984083,
  2813994262, 2948406097, 3082219683, 3215435119, 3348052508, 3480071954, 3611493562, 3742317441, 3872543699, 4002172448,
  4131203801, 4259637872, 4387474777, 4514714633, 4641357558, 4767403672, 4892853094, 5017705945, 5141962346, 5265622418,
  5388686284, 5511154066, 5633025885, 5754301864, 5874982125, 5995066789, 6114555976, 6233449807, 6351748402, 6469451879,
  6586560356, 6703073949, 6818992773, 6934316942, 7049046567, 7163181758, 7276722624, 7389669271, 7502021806, 7613780340,
  7724944979, 7835515828, 7945492988, 8054876557, 8163666629, 8271863295, 8379466641, 8486476752, 8592893710, 8698717592,
  8803948469, 8908586409, 9012631473, 9116083719, 9218943198, 9321209958, 9422884038, 9523965474, 9624454295, 9724350524,
  9823654178, 9922365267, 10020483794, 10118009757, 10214943149, 10311283953, 10407032145, 10502187694, 10596750559, 10690720693,
  10784098039, 10876882531, 10969074094, 11060672644, 11151678087, 11242090320, 11331909229, 11421134689, 11509766566, 11597804715,
  11685248978, 11772099186, 11858355158, 11944016701, 12029083607, 12113555657, 12197432618, 12280714242, 12363400267, 12445490416,
  12526984397, 12607881902, 12688182607, 12767886170, 12846992232, 12925500416, 13003410326, 13080721547, 13157433643, 13233546159,
  13309058617, 13383970518, 13458281339, 13531990532, 13605097524, 13677601716, 13749502481, 13820799163, 13891491077, 13961577506,
  14031057700, 14099930873, 14168196204, 14235852832, 14302899856, 14369336329, 14435161260, 14500373607, 14564972275, 14628956111,
  14692323900, 14755074358, 14817206127, 14878717766, 14939607738, 14999874400, 15059515978, 15118533870, 15176929455, 15234704094,
  15291859491, 15348397498, 15404319405, 15459626483, 15514319961, 15568401074, 15621871039, 15674731056, 15726982305, 15778625924,
  15829663058, 15880094834, 15929922360, 15979146727, 16027768981, 16075790122, 16123211187, 16170033248, 16216257249, 16261884090,
  16306914762, 16351350210, 16395191388, 16438439371, 16481095020, 16523159147, 16564632575, 16605516166, 16645810705, 16685516958,
  16724635673, 16763167578, 16801113383, 16838473808, 16875249554, 16911441273, 16947049598, 16982075172, 17016518620, 17050380608,
  17083661722, 17116362432, 17148483252, 17180024677, 17210987728, 17241372402, 17271179164, 17300408460, 17329060716, 17357136335,
  17384635702, 17411559179, 17437907108, 17463679776, 17488877482, 17513500504, 17537549099, 17561023502, 17583923925, 17606250523,
  17628003464, 17649182894, 17669788937, 17689821693, 17709281201, 17728167516, 17746480668, 17764220663, 17781387484, 17797981090,
  17814001414, 17829448364, 17844321784, 17858621532, 17872347441, 17885499317, 17898076941, 17910080066, 17921508932, 17932364177,
  17942645375, 17952352159, 17961484045, 17970040519, 17978021129, 17985425301, 17992252431, 17998502439, 18004174654, 18009268373,
  18013782860, 18017717345, 18021071026, 18023843065, 18026032690, 18027638991, 18028661023, 18029097802, 18028948413, 18028211796,
  18026886851, 18024972547, 18022467701, 18019371426, 18015682565, 18011399803, 18006521779, 18001047087, 17994974272, 17988301954,
  17981028579, 17973152543, 17964672189, 17955585806, 17945891759, 17935588223, 17924673316, 17913145094, 17901001752, 17888241325,
  17874861477, 17860860123, 17846235035, 17830983780, 17815104091, 17798593363, 17781449213, 17763668835, 17745249566, 17726188588,
  17706482978, 17686129737, 17665125741, 17643467736, 17621152376, 17598176195, 17574535606, 17550226901, 17525246207, 17499589649,
  17473253050, 17446232071, 17418522203, 17390118753, 17361016832, 17331211346, 17300696975, 17269468166, 17237519107, 17204843778,
  17171435773, 17137288362, 17102394459, 17066746591, 17030336853, 16993156869, 16955197734, 16916449974, 16876903403, 16836547065,
  16795369116, 16753356666, 16710495593, 16666770254, 16622163137, 16576654332, 16530219883, 16483399365, 16436191046, 16388593186,
  16340665624, 16292435606, 16243808711, 16194783135, 16145352791, 16095520103, 16045283212, 15994640237, 15943589279, 15892124030,
  15840246941, 15787956051, 15735249379, 15682124922, 15628576136, 15574596391, 15520192729, 15465372277, 15410114424, 15354412311,
  15298282485, 15241718055, 15184721560, 15127314689, 15069461667, 15011155350, 14952398230, 14893197734, 14833541657, 14773427569,
  14712853002, 14651815478, 14590312477, 14528346554, 14465915159, 14403010539, 14339630038, 14275776244, 14211446468, 14146648631,
  14081369350, 14015589639, 13949317436, 13882549858, 13815377597, 13747626351, 13679376402, 13610624735, 13541368295, 13471603983,
  13401328658, 13330539135, 13259232185, 13187398629, 13115041052, 13042156082, 12968740298, 12894790229, 12820302353, 12745266903,
  12669686449, 12593557305, 12516875741, 12439637946, 12361833594, 12283465239, 12204528914, 12125020558, 12044936059, 11964271238,
  11883021846, 11801183563, 11718745070, 11635708835, 11552070315, 11467824886, 11382967843, 11297494399, 11211487455, 11125015384,
  11037896841, 10950141434, 10861728877, 10772653664, 10682925576, 10592523519, 10501441693, 10409769208, 10317404865, 10224342476,
  10130575758, 10036098266, 9940903437, 9844984586, 9748352002, 9650981515, 9552865994, 9453998115, 9354388424, 9254011232,
  9152858739, 9050941644, 8948232998, 8844781985, 8740541735, 8635483981, 8529599706, 8422879621, 8315314218, 8206914594,
  8097649825, 7987509616, 7876483412, 7764560319, 7651751632, 7538023323, 7423363519, 7307760014, 7191234533, 7073757907,
  6955264735, 6835795545, 6715323844, 6593812495, 6471287335, 6347688180, 6223050429, 6097299660, 5970457047, 5842493769,
  5713388972, 5583126715, 5451682690, 5319031384, 5185153861, 5050026446, 4913624597, 4775924542, 4636893921, 4496528645,
  4354773327, 4211596076, 4066963267, 3920839096, 3773185289, 3623961982, 3473125527, 3320630396, 3166427138, 3010474180,
  2852699518, 2693041196, 2531432006, 2367798222, 2202058918, 2034125393, 1863898760, 1691273068, 1516116746, 1338288231,
  1157624653, 973935404, 786996531, 596534224, 402213123, 203605600, 0]

private def c172_m0 : List Nat :=
[0, 145243697, 289893317, 433948908, 577410522, 720278215, 862552048, 1004232085, 1145318395, 1285811049,
  1425710122, 1565015694, 1703727846, 1841846664, 1979372236, 2116304653, 2252644010, 2388390404, 2523543935, 2658104705,
  2792072819, 2925448382, 3058231506, 3190422302, 3322020881, 3453027359, 3583441851, 3713264474, 3842495347, 3971134590,
  4099182324, 4226638670, 4353503752, 4479777693, 4605460617, 4730552649, 4855053913, 4978964534, 5102284638, 5225014349,
  5347153792, 5468703092, 5589662372, 5710031756, 5829811366, 5949001324, 6067601751, 6185612767, 6303034490, 6419867037,
  6536110524, 6651765065, 6766830771, 6881307753, 6995196119, 7108495974, 7221207425, 7333330582, 7444865551, 7555812435,
  7666171334, 7775942344, 7885125557, 7993721063, 8101728946, 8209149290, 8315982174, 8422227672, 8527885854, 8632956785,
  8737440524, 8841337125, 8944646638, 9047369106, 9149504566, 9251053051, 9352014587, 9452389193, 9552176883, 9651377663,
  9749991534, 9848018490, 9945458519, 10042311601, 10138577709, 10234256807, 10329348851, 10423853790, 10517771562, 10611102098,
  10703845319, 10796001137, 10887569454, 10978550162, 11068943143, 11158748268, 11247965399, 11336594387, 11424635070, 11512087275,
  11598950816, 11685225495, 11770911102, 11856007413, 11940514191, 12024431184, 12107758126, 12190494737, 12272640720, 12354195764,
  12435159540, 12515531703, 12595311891, 12674499723, 12753094800, 12831096703, 12908504993, 12985319212, 13061538880, 13137163494,
  13212192529, 13286625434, 13360461634, 13433700528, 13506341488, 13578383855, 13649826943, 13720670034, 13790912376, 13860553184,
  13929591635, 13998026869, 14065857984, 14133084035, 14199704031, 14265716932, 14331121645, 14395917020, 14460101845, 14523674840,
  14586634651, 14648979842, 14710708883, 14771820138, 14832311842, 14892185362, 14951442048, 15010083231, 15068110225, 15125524684,
  15182328411, 15238522649, 15294108624, 15349087519, 15403460524, 15457228812, 15510393538, 15562955838, 15614916807, 15666277546,
  15717039139, 15767202653, 15816769135, 15865739590, 15914114977, 15961896291, 16009084563, 16055680698, 16101685556, 16147100087,
  16191925197, 16236161801, 16279810935, 16322873420, 16365350031, 16407241554, 16448548813, 16489272555, 16529413511, 16568972391,
  16607949888, 16646346676, 16684163440, 16721400846, 16758059511, 16794140033, 16829643021, 16864569066, 16898918801, 16932692777,
  16965891433, 16998515250, 17030564690, 17062040739, 17092943365, 17123273003, 17153030066, 17182214949, 17210828026, 17238869651,
  17266340156, 17293239853, 17319569000, 17345327867, 17370516703, 17395135736, 17419185173, 17442665198, 17465575939, 17487917536,
  17509690109, 17530893754, 17551528545, 17571594495, 17591091633, 17610019963, 17628379467, 17646170102, 17663391801, 17680044474,
  17696128005, 17711642213, 17726586934, 17740961976, 17754767123, 17768002133, 17780666736, 17792761148, 17804285978, 17815240780,
  17825625166, 17835438631, 17844680642, 17853350725, 17861448287, 17868972705, 17875923876, 17882301111, 17888103689, 17893330856,
  17897981824, 17902055773, 17905551849, 17908469261, 17910807084, 17912564356, 17913740078, 17914333318, 17914343001, 17913768011,
  17912607303, 17910859680, 17908524238, 17905599806, 17902085056, 17897978614, 17893279061, 17887984931, 17882094830, 17875607193,
  17868520405, 17860832798, 17852542651, 17843648318, 17834147965, 17824039699, 17813321569, 17801991760, 17790048298, 17777488841,
  17764311296, 17750513427, 17736092797, 17721047132, 17705373822, 17689070478, 17672134292, 17654562595, 17636352566, 17617501280,
  17598005736, 17577862808, 17557069242, 17535621691, 17513516690, 17490750653, 17467319874, 17443220483, 17418448608, 17393000076,
  17366870555, 17340055541, 17312550349, 17284350099, 17255449706, 17225843863, 17195527027, 17164493401, 17132736980, 17100251374,
  17067029872, 17033065410, 16998350536, 16962877372, 16926637570, 16889622255, 16851821987, 16813226617, 16773825232, 16733606035,
  16692556190, 16650661633, 16607906790, 16564274227, 16519744127, 16474292650, 16428456808, 16382234896, 16335625183, 16288625929,
  16241296973, 16193665561, 16145637272, 16097210303, 16048378565, 15999144483, 15949506198, 15899461830, 15849009478, 15798142835,
  15746864352, 15695172068, 15643064002, 15590538152, 15537587972, 15484206833, 15430401777, 15376179931, 15321520684, 15266417177,
  15210885957, 15154920133, 15098522244, 15041713980, 14984459564, 14926751853, 14868593339, 14809991449, 14750933978, 14691418497,
  14631442536, 14571003618, 14510099223, 14448731906, 14386899117, 14324593104, 14261811210, 14198556022, 14134824853, 14070625622,
  14005944948, 13940763843, 13875090247, 13808921275, 13742347621, 13675194981, 13607543638, 13539390578, 13470732744, 13401567038,
  13331890319, 13261699403, 13190991059, 13119756110, 13047997139, 12975710775, 12902893597, 12829542135, 12755652865, 12681216022,
  12606234174, 12530703636, 12454620679, 12377981490, 12300775744, 12223005996, 12144668277, 12065758528, 11986272636, 11906206421,
  11825555635, 11744315958, 11662476071, 11580038442, 11496998528, 11413351705, 11329093268, 11244218430, 11158810093, 11072936628,
  10986416692, 10899259891, 10811445941, 10722969335, 10633839854, 10544036404, 10453553185, 10362479307, 10270713570, 10178249787,
  10085081675, 9991202789, 9896606566, 9801286321, 9705252343, 9608480462, 9510963548, 9412694276, 9313683191, 9213904605,
  9113350718, 9012032229, 8909922190, 8807069783, 8703428139, 8598968991, 8493683323, 8387561845, 8280595048, 8172794030,
  8064127867, 7954586264, 7844158666, 7732834179, 7620624099, 7507494396, 7393433198, 7278428300, 7162501425, 7045623406,
  6927728841, 6808858258, 6688985163, 6568072420, 6446145866, 6323145317, 6199106172, 6073954009, 5947710002, 5820345330,
  5691839140, 5562175490, 5431330072, 5299277372, 5165998456, 5031469648, 4895666405, 4758564956, 4620132942, 4480366273,
  4339209561, 4196630916, 4052596714, 3907071149, 3760015949, 3611391249, 3461153401, 3309256876, 3155652224, 3000297872,
  2843121816, 2684062100, 2523051516, 2360016338, 2194875640, 2027540721, 1857912695, 1685885610, 1511327894, 1334097986,
  1154033015, 970942373, 784602106, 594738405, 401015910, 203006993, 0]

private def c172_out : List Nat :=
[0, 145243516, 289892956, 433948368, 577409804, 720277320, 862550977, 1004230839, 1145316974, 1285809455,
  1425708356, 1565013756, 1703725738, 1841844386, 1979369789, 2116302039, 2252641229, 2388387458, 2523540825, 2658101432,
  2792069383, 2925444784, 3058227747, 3190418383, 3322016804, 3453023124, 3583437459, 3713259926, 3842490644, 3971129733,
  4099177314, 4226633509, 4353498440, 4479772231, 4605455006, 4730546890, 4855048007, 4978958483, 5102278442, 5225008009,
  5347147309, 5468696467, 5589655607, 5710024851, 5829804323, 5948994144, 6067594435, 6185605315, 6303026904, 6419859318,
  6536102673, 6651757082, 6766822658, 6881299511, 6995187749, 7108487477, 7221198802, 7333321834, 7444856679, 7555803440,
  7666162217, 7775933106, 7885116199, 7993711586, 8101719351, 8209139578, 8315972346, 8422217730, 8527875798, 8632946616,
  8737430243, 8841326733, 8944636136, 9047358495, 9149493848, 9251042227, 9352003657, 9452378159, 9552165745, 9651366423,
  9749980192, 9848007048, 9945446978, 10042299962, 10138565973, 10234244975, 10329336924, 10423841769, 10517759448, 10611089892,
  10703833022, 10795988750, 10887556978, 10978537598, 11068930492, 11158735532, 11247952579, 11336581483, 11424622083, 11512074206,
  11598937667, 11685212267, 11770897796, 11855994030, 11940500731, 12024417648, 12107744516, 12190481053, 12272626964, 12354181936,
  12435145642, 12515517736, 12595297856, 12674485621, 12753080631, 12831082468, 12908490694, 12985304850, 13061524456, 13137149009,
  13212177983, 13286610829, 13360446971, 13433685808, 13506326711, 13578369023, 13649812057, 13720655094, 13790897384, 13860538140,
  13929576541, 13998011725, 14065842791, 14133068795, 14199688745, 14265701601, 14331106270, 14395901602, 14460086385, 14523659339,
  14586619110, 14648964261, 14710693263, 14771804480, 14832296147, 14892169631, 14951426282, 15010067431, 15068094392, 15125508819,
  15182312515, 15238506723, 15294092669, 15349071536, 15403444514, 15457212776, 15510377476, 15562939752, 15614900697, 15666261413,
  15717022984, 15767186477, 15816752939, 15865723374, 15914098742, 15961880039, 16009068294, 16055664413, 16101669256, 16147083773,
  16191908870, 16236145462, 16279794584, 16322857058, 16365333659, 16407225172, 16448532422, 16489256156, 16529397105, 16568955979,
  16607933471, 16646330255, 16684147015, 16721384418, 16758043080, 16794123600, 16829626587, 16864552632, 16898902367, 16932676345,
  16965875003, 16998498822, 17030548265, 17062024318, 17092926949, 17123256592, 17153013662, 17182198553, 17210811638, 17238853271,
  17266323785, 17293223492, 17319552649, 17345311527, 17370500375, 17395119421, 17419168871, 17442648910, 17465559666, 17487901279,
  17509673868, 17530877530, 17551512339, 17571578308, 17591075465, 17610003815, 17628363339, 17646153994, 17663375715, 17680028410,
  17696111963, 17711626195, 17726570939, 17740946006, 17754751178, 17767986213, 17780650842, 17792745280, 17804270138, 17815224968,
  17825609382, 17835422876, 17844664916, 17853335029, 17861432622, 17868957071, 17875908274, 17882285542, 17888088153, 17893315353,
  17897966355, 17902040339, 17905536450, 17908453898, 17910791757, 17912549066, 17913724825, 17914318103, 17914327824, 17913752873,
  17912592204, 17910844621, 17908509220, 17905584829, 17902070120, 17897963720, 17893264209, 17887970122, 17882080064, 17875592471,
  17868505727, 17860818165, 17852528063, 17843633776, 17834133469, 17824025250, 17813307167, 17801977406, 17790033992, 17777474584,
  17764297088, 17750499269, 17736078689, 17721033075, 17705359816, 17689056523, 17672120389, 17654548744, 17636338768, 17617487535,
  17597992044, 17577849170, 17557055658, 17535608162, 17513503217, 17490737235, 17467306513, 17443207179, 17418435361, 17392986887,
  17366857424, 17340042469, 17312537336, 17284337145, 17255436812, 17225831029, 17195514253, 17164480688, 17132724328, 17100238784,
  17067017344, 17033052944, 16998338133, 16962865032, 16926625293, 16889610041, 16851809837, 16813214532, 16773813212, 16733594081,
  16692544302, 16650649811, 16607895034, 16564262538, 16519732505, 16474281095, 16428445320, 16382223476, 16335613831, 16288614645,
  16241285757, 16193654413, 16145626191, 16097199289, 16048367619, 15999133605, 15949495388, 15899451087, 15848998803, 15798132227,
  15746853811, 15695161595, 15643053596, 15590527813, 15537577701, 15484196630, 15430391642, 15376169864, 15321510685, 15266407246,
  15210876094, 15154910338, 15098512516, 15041704319, 14984449971, 14926742328, 14868583882, 14809982060, 14750924657, 14691409243,
  14631433350, 14570994500, 14510090173, 14448722923, 14386890202, 14324584256, 14261802429, 14198547309, 14134816207, 14070617044,
  14005936437, 13940755400, 13875081871, 13808912967, 13742339380, 13675186807, 13607535532, 13539382539, 13470724773, 13401559135,
  13331882484, 13261691635, 13190983359, 13119748477, 13047989574, 12975703278, 12902886168, 12829534773, 12755645571, 12681208795,
  12606227014, 12530696544, 12454613654, 12377974533, 12300768854, 12222999173, 12144661522, 12065751840, 11986266015, 11906199868,
  11825549150, 11744309541, 11662469722, 11580032161, 11496992315, 11413345560, 11329087191, 11244212421, 11158804151, 11072930754,
  10986410885, 10899254152, 10811440269, 10722963730, 10633834316, 10544030933, 10453547781, 10362473970, 10270708301, 10178244586,
  10085076542, 9991197724, 9896601569, 9801281391, 9705247481, 9608475668, 9510958821, 9412689616, 9313678599, 9213900081,
  9113346262, 9012027841, 8909917869, 8807065530, 8703423954, 8598964874, 8493679273, 8387557862, 8280591133, 8172790183,
  8064124088, 7954582553, 7844155023, 7732830603, 7620620590, 7507490955, 7393429824, 7278424993, 7162498186, 7045620234,
  6927725736, 6808855220, 6688982193, 6568069518, 6446143032, 6323142550, 6199103472, 6073951377, 5947707437, 5820342833,
  5691836710, 5562173127, 5431327776, 5299275144, 5165996295, 5031467554, 4895664379, 4758562998, 4620131051, 4480364449,
  4339207804, 4196629227, 4052595092, 3907069595, 3760014462, 3611389829, 3461152048, 3309255591, 3155651007, 3000296723,
  2843120735, 2684061087, 2523050571, 2360015461, 2194874831, 2027539980, 1857912021, 1685885003, 1511327355, 1334097514,
  1154032610, 970942035, 784601835, 594738202, 401015775, 203006926, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 486 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 356 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 89944089 90641330 1000000 tailC_130_1024 356 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 222201950811 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    222201950811 * 697241 ^ 80 ≤ 1 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 486, (runPrimalTours 486 130 1024 80 (gsInitList180 486)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 486) (b := 130) (epsP := 1024) (s_sub_b := 356) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 89944089) (bp := 90641330) (p := 697241) (q := 1000000)
    (D := 1000000000) (A := 222201950811) (B := 1) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c171_all : runPrimalTours 486 171 44000 7 u130 = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 315) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 486 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 314) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 486 172 44000 7 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 314) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 486 172 44000 21 c171_out = c172_out := by
  have ha0 : runPrimalTours 486 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 486 172 44000 21 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 486 172 44000 t c171_out) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 486 172 44000 14 7 c171_out).trans
        ((congrArg (runPrimalTours 486 172 44000 7) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 486 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 486 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 145243514 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 486 W14_D_FIN W14_EPS_172 (runCone 486 w14OuterCone c172_out) = 145243514 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 145243514 D24 (758378 * 758378) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 486 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 486 486 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 486 486 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 486, (gsSchedUQ24_180 486 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 486 w14OuterStages = (runPrimalTours 486 172 W14_EPS_172 21 (runPrimalTours 486 171 W14_EPS_172 7 (runPrimalTours 486 130 W14_EPS_PRE 80 (gsInitList180 486)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 486 w14OuterStages = (runPrimalTours 486 172 44000 21 (runPrimalTours 486 171 44000 7 (runPrimalTours 486 130 1024 80 (gsInitList180 486)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 486, (runPrimalTours 486 171 44000 7 (runPrimalTours 486 130 1024 80 (gsInitList180 486))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 486 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 486) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 486) (le_refl 486)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 486) (le_refl 486)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 145243514 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 486 W14_D_FIN W14_EPS_172
            (runCone 486 w14OuterCone (gsSchedUQ24_180 486 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 486 W14_D_FIN W14_EPS_172 (runCone 486 w14OuterCone c172_out) := hmono_n
      _ = 145243514 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((145243514 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((758378 * 758378 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
