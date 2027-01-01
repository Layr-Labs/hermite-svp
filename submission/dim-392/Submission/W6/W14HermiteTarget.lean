import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 392` Hermite Multiplier (`gamma = 33714530 / 1000000 = 33.714530`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x17` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `118042106` (`gamma_exact = 33.714530 <= 33.714530`).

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
def W14_GAMMA_NUM : Nat := 33714530
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 17 W14_EPS_172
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
[0, 987622208, 1970192640, 2947711296, 3920178176, 4887593280, 5849956608, 6807268160, 7759527936, 8706735936,
  9648892160, 10585996608, 11518049280, 12445050176, 13366999296, 14283896640, 15195742208, 16102536000, 17004278016, 17900968256,
  18792606720, 19679193408, 20560728320, 21437211456, 22308642816, 23175022400, 24036350208, 24892626240, 25743850496, 26590022976,
  27431143680, 28267212608, 29098229760, 29924195136, 30745108736, 31560970560, 32371780608, 33177538880, 33978245376, 34773900096,
  35564503040, 36350054208, 37130553600, 37906001216, 38676397056, 39441741120, 40202033408, 40957273920, 41707462656, 42452599616,
  43192684800, 43927718208, 44657699840, 45382629696, 46102507776, 46817334080, 47527108608, 48231831360, 48931502336, 49626121536,
  50315688960, 51000204608, 51679668480, 52354080576, 53023440896, 53687749440, 54347006208, 55001211200, 55650364416, 56294465856,
  56933515520, 57567513408, 58196459520, 58820353856, 59439196416, 60052987200, 60661726208, 61265413440, 61864048896, 62457632576,
  63046164480, 63629644608, 64208072960, 64781449536, 65349774336, 65913047360, 66471268608, 67024438080, 67572555776, 68115621696,
  68653635840, 69186598208, 69714508800, 70237367616, 70755174656, 71267929920, 71775633408, 72278285120, 72775885056, 73268433216,
  73755929600, 74238374208, 74715767040, 75188108096, 75655397376, 76117634880, 76574820608, 77026954560, 77474036736, 77916067136,
  78353045760, 78784972608, 79211847680, 79633670976, 80050442496, 80462162240, 80868830208, 81270446400, 81667010816, 82058523456,
  82444984320, 82826393408, 83202750720, 83574056256, 83940310016, 84301512000, 84657662208, 85008760640, 85354807296, 85695802176,
  86031745280, 86362636608, 86688476160, 87009263936, 87324999936, 87635684160, 87941316608, 88241897280, 88537426176, 88827903296,
  89113328640, 89393702208, 89669024000, 89939294016, 90204512256, 90464678720, 90719793408, 90969856320, 91214867456, 91454826816,
  91689734400, 91919590208, 92144394240, 92364146496, 92578846976, 92788495680, 92993092608, 93192637760, 93387131136, 93576572736,
  93760962560, 93940300608, 94114586880, 94283821376, 94448004096, 94607135040, 94761214208, 94910241600, 95054217216, 95193141056,
  95327013120, 95455833408, 95579601920, 95698318656, 95811983616, 95920596800, 96024158208, 96122667840, 96216125696, 96304531776,
  96387886080, 96466188608, 96539439360, 96607638336, 96670785536, 96728880960, 96781924608, 96829916480, 96872856576, 96910744896,
  96943581440, 96971366208, 96994099200, 97011780416, 97024409856, 97031987520, 97034513408, 97031987520, 97024409856, 97011780416,
  96994099200, 96971366208, 96943581440, 96910744896, 96872856576, 96829916480, 96781924608, 96728880960, 96670785536, 96607638336,
  96539439360, 96466188608, 96387886080, 96304531776, 96216125696, 96122667840, 96024158208, 95920596800, 95811983616, 95698318656,
  95579601920, 95455833408, 95327013120, 95193141056, 95054217216, 94910241600, 94761214208, 94607135040, 94448004096, 94283821376,
  94114586880, 93940300608, 93760962560, 93576572736, 93387131136, 93192637760, 92993092608, 92788495680, 92578846976, 92364146496,
  92144394240, 91919590208, 91689734400, 91454826816, 91214867456, 90969856320, 90719793408, 90464678720, 90204512256, 89939294016,
  89669024000, 89393702208, 89113328640, 88827903296, 88537426176, 88241897280, 87941316608, 87635684160, 87324999936, 87009263936,
  86688476160, 86362636608, 86031745280, 85695802176, 85354807296, 85008760640, 84657662208, 84301512000, 83940310016, 83574056256,
  83202750720, 82826393408, 82444984320, 82058523456, 81667010816, 81270446400, 80868830208, 80462162240, 80050442496, 79633670976,
  79211847680, 78784972608, 78353045760, 77916067136, 77474036736, 77026954560, 76574820608, 76117634880, 75655397376, 75188108096,
  74715767040, 74238374208, 73755929600, 73268433216, 72775885056, 72278285120, 71775633408, 71267929920, 70755174656, 70237367616,
  69714508800, 69186598208, 68653635840, 68115621696, 67572555776, 67024438080, 66471268608, 65913047360, 65349774336, 64781449536,
  64208072960, 63629644608, 63046164480, 62457632576, 61864048896, 61265413440, 60661726208, 60052987200, 59439196416, 58820353856,
  58196459520, 57567513408, 56933515520, 56294465856, 55650364416, 55001211200, 54347006208, 53687749440, 53023440896, 52354080576,
  51679668480, 51000204608, 50315688960, 49626121536, 48931502336, 48231831360, 47527108608, 46817334080, 46102507776, 45382629696,
  44657699840, 43927718208, 43192684800, 42452599616, 41707462656, 40957273920, 40202033408, 39441741120, 38676397056, 37906001216,
  37130553600, 36350054208, 35564503040, 34773900096, 33978245376, 33177538880, 32371780608, 31560970560, 30745108736, 29924195136,
  29098229760, 28267212608, 27431143680, 26590022976, 25743850496, 24892626240, 24036350208, 23175022400, 22308642816, 21437211456,
  20560728320, 19679193408, 18792606720, 17900968256, 17004278016, 16102536000, 15195742208, 14283896640, 13366999296, 12445050176,
  11518049280, 10585996608, 9648892160, 8706735936, 7759527936, 6807268160, 5849956608, 4887593280, 3920178176, 2947711296,
  1970192640, 987622208, 0]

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
[0, 142149664, 283579097, 424288096, 564276440, 703543890, 842090226, 979915247, 1117018768, 1253400620,
  1389060651, 1523998724, 1658214723, 1791708543, 1924480093, 2056529297, 2187856093, 2318460432, 2448342279, 2577501612,
  2705938421, 2833652707, 2960644485, 3086913780, 3212460627, 3337285073, 3461387175, 3584767000, 3707424623, 3829360129,
  3950573612, 4071065175, 4190834926, 4309882984, 4428209473, 4545814525, 4662698278, 4778860877, 4894302473, 5009023221,
  5123023282, 5236302822, 5348862011, 5460701023, 5571820037, 5682219234, 5791898803, 5900858947, 6009099868, 6116621772,
  6223424864, 6329509350, 6434875436, 6539523328, 6643453232, 6746665357, 6849159911, 6950937100, 7051997127, 7152340193,
  7251966496, 7350876230, 7449069587, 7546546755, 7643307916, 7739353248, 7834682925, 7929297115, 8023195980, 8116379676,
  8208848353, 8300602157, 8391641227, 8481965695, 8571575683, 8660471304, 8748652662, 8836119853, 8922872961, 9008912061,
  9094237216, 9178848477, 9262745884, 9345929465, 9428399234, 9510155192, 9591197327, 9671525614, 9751140009, 9830040455,
  9908226877, 9985699184, 10062457267, 10138500999, 10213830235, 10288444808, 10362344532, 10435529200, 10507998583, 10579752430,
  10650790465, 10721112387, 10790717872, 10859606567, 10927778092, 10995232040, 11061967972, 11127985421, 11193283886, 11257862833,
  11321721693, 11384859860, 11447276690, 11508971497, 11569943555, 11630192092, 11689716292, 11748515289, 11806588166, 11863933952,
  11920551619, 11976440077, 12031598173, 12086024684, 12139718315, 12192677691, 12244901352, 12296387748, 12347135227, 12397142028,
  12446406270, 12494925936, 12542698856, 12589722686, 12635994871, 12681517535, 12726292845, 12770322849, 12813609433, 12856154531,
  12897960038, 12939028533, 12979361234, 13018959968, 13057826524, 13095962654, 13133370073, 13170050458, 13206005450, 13241236651,
  13275745580, 13309533766, 13342602699, 13374953831, 13406588577, 13437508314, 13467714333, 13497207935, 13525990382, 13554062898,
  13581426669, 13608082792, 13634032375, 13659276488, 13683816160, 13707652381, 13730786102, 13753218233, 13774949645, 13795981114,
  13816313430, 13835947342, 13854883557, 13873122741, 13890665518, 13907513144, 13923667393, 13939128630, 13953897290, 13967973650,
  13981357941, 13994050469, 14006051375, 14017360754, 14027979387, 14037907269, 14047144348, 14055690524, 14063545649, 14070709525,
  14077181904, 14082962620, 14088051321, 14092447605, 14096151015, 14099161180, 14101477533, 14103099452, 14104026403, 14104257647,
  14103792831, 14102631244, 14100771962, 14098213999, 14094956306, 14090997769, 14086337368, 14080973852, 14074905902, 14068132127,
  14060651063, 14052461345, 14043561357, 14033949404, 14023623709, 14012582677, 14000824502, 13988346887, 13975147866, 13961225284,
  13946576716, 13931199957, 13915092354, 13898251548, 13880674626, 13862358860, 13843301321, 13823498944, 13802948563, 13781646852,
  13759590313, 13736775329, 13713198131, 13688854789, 13663741222, 13637853130, 13611186217, 13583735793, 13555496960, 13526464599,
  13496633356, 13465997625, 13434551535, 13402288927, 13369203340, 13335287982, 13300535795, 13264939222, 13228490290, 13191180571,
  13153001135, 13113942503, 13073994586, 13033146615, 12991387093, 12948703602, 12905082736, 12860509944, 12814969329, 12768443406,
  12720912732, 12672355464, 12622746692, 12572056718, 12520891095, 12469257747, 12417143294, 12364528751, 12311422060, 12257820341,
  12203814289, 12149229603, 12094146569, 12038562176, 11982473370, 11925877057, 11868770098, 11811149312, 11753011472, 11694347404,
  11635159694, 11575444975, 11515199829, 11454420790, 11393104337, 11331240709, 11268832478, 11205875962, 11142367436, 11078303092,
  11013672608, 10948478543, 10882716933, 10816383722, 10749474802, 10681985998, 10613913066, 10545251691, 10475990558, 10406132140,
  10335671900, 10264605218, 10192927394, 10120633647, 10047806883, 9974515480, 9900578099, 9826004353, 9750773963, 9674881429,
  9598336538, 9521118202, 9443220627, 9364732931, 9285553920, 9205677414, 9125097137, 9043806652, 8961799403, 8879068712,
  8795624877, 8711443736, 8626518167, 8540840854, 8454422351, 8367236979, 8279276947, 8190552964, 8101038092, 8010781524,
  7919736401, 7827874468, 7735186719, 7641663876, 7547296443, 7452095530, 7356030225, 7259090248, 7161265057, 7062543773,
  6962937707, 6862412844, 6760957329, 6658558973, 6555239518, 6450969814, 6345684478, 6239424058, 6132162082, 6023861434,
  5914547975, 5804161544, 5692737565, 5580201642, 5466574977, 5351828778, 5235942222, 5118899400, 5000676038, 4881246658,
  4760592364, 4638689521, 4515513630, 4391040965, 4265239217, 4138104348, 4009581028, 3879637429, 3748239991, 3615352981,
  3480938204, 3344955881, 3207362456, 3068112504, 2927156686, 2784453556, 2639931250, 2493527969, 2345176685, 2194803877,
  2042328855, 1887663193, 1730708331, 1571358707, 1409483227, 1244940927, 1077569703, 907179971, 733549209, 556405757,
  375417836, 190164981, 0]

private def eVec130 : List Nat :=
[0, 13214165, 26350083, 39407241, 52385130, 65283250, 78101114, 90838244, 103494177, 116068462,
  128560657, 140970335, 153297078, 165540480, 177700147, 189775695, 201766751, 213672953, 225493950, 237229400,
  248878973, 260442347, 271919213, 283309269, 294612224, 305827798, 316955717, 327995720, 338947553, 349810972,
  360585741, 371271634, 381868434, 392375932, 402793925, 413122224, 423360643, 433509006, 443567147, 453534904,
  463412126, 473198669, 482894395, 492499175, 502012888, 511435417, 520766657, 530006506, 539154871, 548211664,
  557176807, 566050225, 574831852, 583521627, 592119497, 600625414, 609039336, 617361227, 625591059, 633728807,
  641774454, 649727989, 657589403, 665358697, 673035876, 680620948, 688113930, 695514842, 702823709, 710040563,
  717165439, 724198377, 731139423, 737988626, 744746043, 751411732, 757985756, 764468185, 770859091, 777158551,
  783366646, 789483462, 795509088, 801443618, 807287149, 813039782, 818701623, 824272781, 829753368, 835143500,
  840443298, 845652885, 850772387, 855801935, 860741662, 865591706, 870352205, 875023304, 879605148, 884097887,
  888501673, 892816662, 897043010, 901180880, 905230435, 909191841, 913065267, 916850885, 920548869, 924159397,
  927682647, 931118800, 934468041, 937730557, 940906535, 943996167, 946999645, 949917165, 952748924, 955495121,
  958155958, 960731638, 963222366, 965628349, 967949796, 970186919, 972339928, 974409039, 976394467, 978296430,
  980115147, 981850839, 983503728, 985074038, 986561994, 987968229, 989293372, 990538047, 991702872, 992788463,
  993795428, 994724372, 995575896, 996350595, 997049060, 997671878, 998219629, 998692893, 999092241, 999418242,
  999671461, 999852457, 999961787, 1000000000, 999967645, 999865263, 999693395, 999452574, 999143330, 998766191,
  998321678, 997810309, 997232599, 996589058, 995880193, 995106506, 994268495, 993366656, 992401479, 991373452,
  990283058, 989130777, 987917085, 986642454, 985307353, 983912248, 982457599, 980943865, 979371500, 977740956,
  976052679, 974307115, 972504703, 970645881, 968731083, 966760739, 964735277, 962655121, 960520691, 958332405,
  956090677, 953795918, 951448537, 949048937, 946597521, 944094688, 941540832, 938936347, 936281621, 933577041,
  930822991, 928019852, 925168000, 922267810, 919319655, 916323904, 913280921, 910191072, 907054716, 903872211,
  900643911, 897370170, 894051337, 890687759, 887279780, 883827741, 880331981, 876792837, 873210642, 869585728,
  865918423, 862209054, 858457943, 854665412, 850831779, 846957362, 843042472, 839087423, 835092522, 831058076,
  826984390, 822871765, 818720501, 814530894, 810303241, 806037833, 801734962, 797394914, 793017977, 788604434,
  784154566, 779668653, 775146973, 770589800, 765997407, 761370065, 756708044, 752011610, 747281027, 742516558,
  737718465, 732887005, 728022435, 723125011, 718194984, 713232605, 708238124, 703211787, 698153840, 693064525,
  687944084, 682792756, 677610778, 672398388, 667185998, 661973608, 656761218, 651548828, 646336438, 641124048,
  635911658, 630699268, 625486878, 620274488, 615062098, 609849708, 604637318, 599424928, 594212538, 589000148,
  583787758, 578575368, 573362978, 568150588, 562938198, 557725808, 552513418, 547301028, 542088638, 536876248,
  531663858, 526451468, 521239078, 516026688, 510814298, 505601908, 500389518, 495177128, 489964738, 484752348,
  479539958, 474327568, 469115178, 463902788, 458690398, 453478008, 448265618, 443053228, 437840838, 432628448,
  427416058, 422203668, 416991278, 411778888, 406566498, 401354107, 396141716, 390929325, 385716934, 380504543,
  375292152, 370079761, 364867370, 359654979, 354442588, 349230197, 344017806, 338805415, 333593024, 328380633,
  323168242, 317955851, 312743460, 307531069, 302318678, 297106287, 291893896, 286681505, 281469114, 276256723,
  271044332, 265831941, 260619550, 255407159, 250194768, 244982377, 239769986, 234557595, 229345204, 224132813,
  218920422, 213708031, 208495640, 203283249, 198070858, 192858467, 187646076, 182433685, 177221294, 172008903,
  166796512, 161584121, 156371730, 151159339, 145946948, 140734557, 135522166, 130309775, 125097384, 119884993,
  114672602, 109460211, 104247820, 99035429, 93823038, 88610647, 83398256, 78185865, 72973474, 67761083,
  62548692, 57336301, 52123910, 46911519, 41699128, 36486737, 31274346, 26061955, 20849564, 15637173,
  10424782, 5212391, 0]

private def u130 : List Nat :=
[0, 142149665, 283579098, 424288098, 564276442, 703543892, 842090229, 979915250, 1117018771, 1253400624,
  1389060655, 1523998728, 1658214728, 1791708548, 1924480098, 2056529303, 2187856099, 2318460438, 2448342286, 2577501619,
  2705938428, 2833652715, 2960644493, 3086913788, 3212460636, 3337285082, 3461387184, 3584767010, 3707424633, 3829360139,
  3950573623, 4071065186, 4190834937, 4309882995, 4428209485, 4545814537, 4662698290, 4778860890, 4894302486, 5009023234,
  5123023295, 5236302836, 5348862025, 5460701037, 5571820052, 5682219249, 5791898818, 5900858962, 6009099884, 6116621788,
  6223424880, 6329509366, 6434875453, 6539523345, 6643453249, 6746665374, 6849159929, 6950937118, 7051997145, 7152340211,
  7251966514, 7350876249, 7449069606, 7546546774, 7643307935, 7739353268, 7834682945, 7929297135, 8023196000, 8116379696,
  8208848374, 8300602178, 8391641248, 8481965716, 8571575704, 8660471326, 8748652684, 8836119875, 8922872983, 9008912083,
  9094237238, 9178848500, 9262745907, 9345929488, 9428399257, 9510155215, 9591197350, 9671525638, 9751140033, 9830040479,
  9908226901, 9985699208, 10062457291, 10138501023, 10213830260, 10288444833, 10362344557, 10435529225, 10507998608, 10579752455,
  10650790490, 10721112412, 10790717898, 10859606593, 10927778118, 10995232066, 11061967998, 11127985447, 11193283912, 11257862859,
  11321721719, 11384859887, 11447276717, 11508971524, 11569943582, 11630192119, 11689716319, 11748515316, 11806588193, 11863933979,
  11920551646, 11976440104, 12031598200, 12086024712, 12139718343, 12192677719, 12244901380, 12296387776, 12347135255, 12397142056,
  12446406298, 12494925964, 12542698884, 12589722714, 12635994899, 12681517563, 12726292873, 12770322877, 12813609461, 12856154559,
  12897960066, 12939028561, 12979361262, 13018959996, 13057826552, 13095962682, 13133370101, 13170050486, 13206005478, 13241236679,
  13275745608, 13309533794, 13342602727, 13374953859, 13406588605, 13437508342, 13467714361, 13497207963, 13525990410, 13554062926,
  13581426697, 13608082820, 13634032403, 13659276516, 13683816188, 13707652409, 13730786130, 13753218261, 13774949673, 13795981142,
  13816313458, 13835947370, 13854883585, 13873122769, 13890665546, 13907513172, 13923667421, 13939128658, 13953897318, 13967973678,
  13981357969, 13994050497, 14006051403, 14017360782, 14027979415, 14037907297, 14047144376, 14055690551, 14063545676, 14070709552,
  14077181931, 14082962647, 14088051348, 14092447632, 14096151042, 14099161207, 14101477560, 14103099479, 14104026430, 14104257674,
  14103792858, 14102631270, 14100771988, 14098214025, 14094956332, 14090997795, 14086337394, 14080973878, 14074905928, 14068132153,
  14060651089, 14052461371, 14043561383, 14033949429, 14023623734, 14012582702, 14000824527, 13988346912, 13975147891, 13961225309,
  13946576741, 13931199982, 13915092379, 13898251572, 13880674650, 13862358884, 13843301345, 13823498968, 13802948587, 13781646876,
  13759590337, 13736775353, 13713198154, 13688854812, 13663741245, 13637853153, 13611186240, 13583735816, 13555496983, 13526464622,
  13496633378, 13465997647, 13434551557, 13402288949, 13369203362, 13335288004, 13300535817, 13264939244, 13228490311, 13191180592,
  13153001156, 13113942524, 13073994607, 13033146636, 12991387114, 12948703622, 12905082756, 12860509964, 12814969349, 12768443426,
  12720912752, 12672355484, 12622746711, 12572056737, 12520891114, 12469257766, 12417143313, 12364528770, 12311422079, 12257820359,
  12203814307, 12149229621, 12094146587, 12038562194, 11982473388, 11925877075, 11868770115, 11811149329, 11753011489, 11694347421,
  11635159711, 11575444992, 11515199846, 11454420806, 11393104353, 11331240725, 11268832494, 11205875978, 11142367452, 11078303108,
  11013672623, 10948478558, 10882716948, 10816383737, 10749474817, 10681986013, 10613913081, 10545251705, 10475990572, 10406132154,
  10335671914, 10264605232, 10192927408, 10120633660, 10047806896, 9974515493, 9900578112, 9826004366, 9750773976, 9674881442,
  9598336550, 9521118214, 9443220639, 9364732943, 9285553932, 9205677426, 9125097149, 9043806663, 8961799414, 8879068723,
  8795624888, 8711443747, 8626518178, 8540840865, 8454422361, 8367236989, 8279276957, 8190552974, 8101038102, 8010781534,
  7919736411, 7827874477, 7735186728, 7641663885, 7547296452, 7452095539, 7356030234, 7259090257, 7161265065, 7062543781,
  6962937715, 6862412852, 6760957337, 6658558981, 6555239526, 6450969821, 6345684485, 6239424065, 6132162089, 6023861441,
  5914547982, 5804161550, 5692737571, 5580201648, 5466574983, 5351828784, 5235942228, 5118899406, 5000676043, 4881246663,
  4760592369, 4638689526, 4515513635, 4391040970, 4265239222, 4138104352, 4009581032, 3879637433, 3748239995, 3615352985,
  3480938208, 3344955885, 3207362459, 3068112507, 2927156689, 2784453559, 2639931253, 2493527972, 2345176688, 2194803879,
  2042328857, 1887663195, 1730708333, 1571358709, 1409483229, 1244940929, 1077569704, 907179972, 733549210, 556405758,
  375417837, 190164982, 0]

private def c172_m0 : List Nat :=
[0, 118042142, 235496291, 352362298, 468640000, 584329225, 699429787, 813941488, 927864118, 1041197452,
  1153941254, 1266095271, 1377659238, 1488632875, 1599015885, 1708807956, 1818008760, 1926617952, 2034635169, 2142060031,
  2248892139, 2355131073, 2460776396, 2565827648, 2670284350, 2774145999, 2877412069, 2980082010, 3082155247, 3183631179,
  3284509177, 3384788583, 3484468711, 3583548842, 3682028225, 3779906074, 3877181567, 3973853844, 4069922003, 4165385098,
  4260242139, 4354492086, 4448133846, 4541166268, 4633588141, 4725398185, 4816595046, 4907177287, 4997143378, 5086491684,
  5175220440, 5263331013, 5350824752, 5437702989, 5523967038, 5609618552, 5694659335, 5779090630, 5862913662, 5946129615,
  6028739679, 6110745026, 6192146811, 6272946172, 6353144202, 6432742003, 6511740659, 6590141235, 6667944780, 6745152299,
  6821764750, 6897783129, 6973208467, 7048041668, 7122283593, 7195935192, 7268997370, 7341471043, 7413357246, 7484656801,
  7555370483, 7625499077, 7695043407, 7764004221, 7832382249, 7900178202, 7967392773, 8034026636, 8100080475, 8165554956,
  8230450697, 8294768295, 8358508360, 8421671482, 8484258295, 8546269350, 8607705085, 8668565981, 8728852501, 8788565631,
  8847705338, 8906272057, 8964266202, 9021688168, 9078538328, 9134817036, 9190524625, 9245661407, 9300227638, 9354223590,
  9407649512, 9460505631, 9512792154, 9564509267, 9615657095, 9666235781, 9716245443, 9765686177, 9814558058, 9862861098,
  9910595326, 9957760747, 10004357342, 10050385069, 10095843861, 10140733627, 10185054251, 10228805553, 10271987368, 10314599505,
  10356641747, 10398113852, 10439015551, 10479347058, 10519108985, 10558300884, 10596922367, 10634972929, 10672452038, 10709359219,
  10745693880, 10781455397, 10816643668, 10851258003, 10885297681, 10918761948, 10951650017, 10983961068, 11015694246, 11046848761,
  11077423687, 11107418062, 11136830887, 11165661231, 11193908018, 11221570133, 11248646530, 11275136012, 11301037676, 11326350350,
  11351072706, 11375203371, 11398740925, 11421683902, 11444030909, 11465780380, 11486930700, 11507480202, 11527427164, 11546769940,
  11565506696, 11583635540, 11601154520, 11618061821, 11634355470, 11650033124, 11665092690, 11679531933, 11693348415, 11706539863,
  11719103666, 11731037435, 11742338362, 11753003779, 11763030864, 11772416692, 11781158262, 11789252449, 11796695998, 11803485562,
  11809617677, 11815088756, 11819895094, 11824032820, 11827498062, 11830286648, 11832394245, 11833816349, 11834548276, 11834585144,
  11833921870, 11832553146, 11830473429, 11827676923, 11824157622, 11819909137, 11814924756, 11809197415, 11802719662, 11795483620,
  11787480939, 11778702745, 11769139599, 11758781352, 11747617090, 11735635016, 11722822294, 11709164860, 11694647140, 11679251701,
  11662958725, 11645744372, 11628145654, 11610160867, 11591788279, 11573026150, 11553934319, 11534540032, 11514748867, 11494559022,
  11473964408, 11452967451, 11431566291, 11409759047, 11387543820, 11364914301, 11341872942, 11318417783, 11294546841, 11270258115,
  11245545060, 11220401045, 11194833114, 11168848393, 11142426270, 11115559888, 11088265793, 11060537094, 11032376329, 11003805189,
  10974787898, 10945317312, 10915395923, 10885031158, 10854210812, 10822932455, 10791193619, 10758991826, 10726324556, 10693194363,
  10659598699, 10625529810, 10590985040, 10555966977, 10520472932, 10484510826, 10448067276, 10411123296, 10373686824, 10335754977,
  10297418447, 10258502931, 10219088713, 10179172777, 10138752067, 10097823486, 10056383892, 10014430100, 9971958881, 9928961056,
  9885439209, 9841389969, 9796809916, 9751695578, 9706043432, 9659843713, 9613098989, 9565805575, 9517959742, 9469557678,
  9420589056, 9371056432, 9320955838, 9270283213, 9219034445, 9167205354, 9114791693, 9061789141, 9008186378, 8953985874,
  8899183084, 8843773386, 8787752074, 8731114361, 8673943148, 8616306808, 8558023996, 8499104320, 8439527494, 8379288012,
  8318395655, 8256829329, 8194583234, 8131746480, 8068217868, 8003991210, 7939060223, 7873418462, 7807059364, 7739976243,
  7672179390, 7603644633, 7534364843, 7464332695, 7393558735, 7322017274, 7249700512, 7176619147, 7102746232, 7028130950,
  6952726430, 6876504407, 6799455863, 6721571509, 6642841837, 6563277944, 6482848905, 6401544426, 6319353953, 6236266590,
  6152293634, 6067401055, 5981576981, 5894809207, 5807119457, 5718478562, 5628821121, 5538187662, 5446551692, 5353876074,
  5260186645, 5165423220, 5069621199, 4972706161, 4874699278, 4775571731, 4675302665, 4573876139, 4471267845, 4367452270,
  4262410478, 4156118794, 4048552675, 3939688351, 3829493461, 3717963916, 3605044328, 3490702807, 3374905729, 3257617288,
  3138799212, 3018411636, 2896410912, 2772751512, 2647383984, 2520266756, 2391327825, 2260505233, 2127731774, 1992933720,
  1856030147, 1716932353, 1575541451, 1431751490, 1285430899, 1136438115, 984610268, 829756750, 671653607, 510027031,
  344541661, 174769869, 0]

private def c172_out : List Nat :=
[0, 118042108, 235496223, 352362196, 468639864, 584329055, 699429584, 813941252, 927863849, 1041197151,
  1153940920, 1266094906, 1377658842, 1488632447, 1599015426, 1708807466, 1818008240, 1926617402, 2034634590, 2142059423,
  2248891501, 2355130406, 2460775700, 2565826924, 2670283598, 2774145219, 2877411261, 2980081175, 3082154385, 3183630290,
  3284508261, 3384787641, 3484467743, 3583547848, 3682027206, 3779905030, 3877180499, 3973852751, 4069920885, 4165383957,
  4260240975, 4354490899, 4448132636, 4541165036, 4633586887, 4725396909, 4816593748, 4907175967, 4997142037, 5086490322,
  5175219057, 5263329609, 5350823328, 5437701545, 5523965574, 5609617069, 5694657833, 5779089109, 5862912123, 5946128058,
  6028738104, 6110743433, 6192145201, 6272944545, 6353142558, 6432740342, 6511738981, 6590139541, 6667943071, 6745150574,
  6821763010, 6897781374, 6973206697, 7048039884, 7122281794, 7195933379, 7268995544, 7341469203, 7413355393, 7484654935,
  7555368604, 7625497185, 7695041503, 7764002305, 7832380321, 7900176263, 7967390823, 8034024674, 8100078502, 8165552973,
  8230448703, 8294766291, 8358506346, 8421669459, 8484256262, 8546267307, 8607703032, 8668563919, 8728850430, 8788563551,
  8847703250, 8906269961, 8964264099, 9021686057, 9078536210, 9134814911, 9190522493, 9245659268, 9300225493, 9354221439,
  9407647354, 9460503467, 9512789985, 9564507092, 9615654915, 9666233596, 9716243253, 9765683983, 9814555859, 9862858895,
  9910593119, 9957758536, 10004355127, 10050382850, 10095841638, 10140731400, 10185052021, 10228803320, 10271985132, 10314597266,
  10356639506, 10398111609, 10439013306, 10479344812, 10519106737, 10558298635, 10596920117, 10634970678, 10672449786, 10709356967,
  10745691627, 10781453143, 10816641414, 10851255749, 10885295428, 10918759696, 10951647766, 10983958818, 11015691997, 11046846513,
  11077421440, 11107415816, 11136828643, 11165658989, 11193905778, 11221567895, 11248644294, 11275133778, 11301035444, 11326348121,
  11351070480, 11375201147, 11398738704, 11421681684, 11444028694, 11465778169, 11486928493, 11507477998, 11527424964, 11546767744,
  11565504505, 11583633354, 11601152339, 11618059645, 11634353299, 11650030958, 11665090529, 11679529777, 11693346265, 11706537718,
  11719101527, 11731035302, 11742336235, 11753001658, 11763028749, 11772414584, 11781156161, 11789250355, 11796693911, 11803483482,
  11809615604, 11815086690, 11819893035, 11824030768, 11827496017, 11830284610, 11832392214, 11833814326, 11834546261, 11834583137,
  11833919871, 11832551155, 11830471447, 11827674949, 11824155656, 11819907179, 11814922806, 11809195474, 11802717731, 11795481698,
  11787479027, 11778700843, 11769137707, 11758779469, 11747615217, 11735633153, 11722820441, 11709163017, 11694645308, 11679249880,
  11662956915, 11645742572, 11628143865, 11610159088, 11591786510, 11573024391, 11553932570, 11534538293, 11514747139, 11494557305,
  11473962702, 11452965755, 11431564605, 11409757372, 11387542155, 11364912647, 11341871299, 11318416150, 11294545219, 11270256504,
  11245543459, 11220399455, 11194831534, 11168846823, 11142424711, 11115558339, 11088264254, 11060535565, 11032374811, 11003803682,
  10974786401, 10945315825, 10915394446, 10885029691, 10854209355, 10822931009, 10791192183, 10758990400, 10726323140, 10693192958,
  10659597304, 10625528425, 10590983665, 10555965612, 10520471578, 10484509482, 10448065943, 10411121973, 10373685512, 10335753675,
  10297417156, 10258501651, 10219087443, 10179171517, 10138750818, 10097822247, 10056382663, 10014428882, 9971957673, 9928959859,
  9885438023, 9841388794, 9796808751, 9751694424, 9706042289, 9659842581, 9613097868, 9565804465, 9517958643, 9469556589,
  9420587978, 9371055365, 9320954781, 9270282167, 9219033410, 9167204330, 9114790679, 9061788137, 9008185385, 8953984891,
  8899182112, 8843772424, 8787751122, 8731113419, 8673942217, 8616305887, 8558023086, 8499103420, 8439526604, 8379287133,
  8318394787, 8256828472, 8194582388, 8131745645, 8068217043, 8003990395, 7939059418, 7873417667, 7807058579, 7739975469,
  7672178626, 7603643880, 7534364101, 7464331964, 7393558014, 7322016563, 7249699811, 7176618457, 7102745553, 7028130281,
  6952725772, 6876503759, 6799455226, 6721570883, 6642841221, 6563277338, 6482848310, 6401543842, 6319353379, 6236266027,
  6152293082, 6067400514, 5981576451, 5894808687, 5807118947, 5718478063, 5628820632, 5538187184, 5446551224, 5353875616,
  5260186197, 5165422783, 5069620773, 4972705745, 4874698873, 4775571336, 4675302281, 4573875766, 4471267483, 4367451918,
  4262410137, 4156118464, 4048552356, 3939688042, 3829493163, 3717963629, 3605044052, 3490702542, 3374905475, 3257617045,
  3138798980, 3018411415, 2896410702, 2772751312, 2647383795, 2520266578, 2391327657, 2260505076, 2127731627, 1992933584,
  1856030021, 1716932237, 1575541346, 1431751396, 1285430815, 1136438042, 984610206, 829756698, 671653566, 510027000,
  344541640, 174769858, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 392 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 262 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 73604304 74174880 1000000 tailC_130_1024 262 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 152992595337 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    152992595337 * 570576 ^ 40 ≤ 28 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 28 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 392, (runPrimalTours 392 130 1024 40 (gsInitList180 392)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 392) (b := 130) (epsP := 1024) (s_sub_b := 262) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 73604304) (bp := 74174880) (p := 570576) (q := 1000000)
    (D := 1000000000) (A := 152992595337) (B := 28) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 392 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 220) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 392 172 44000 3 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 220) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 392 172 44000 17 u130 = c172_out := by
  have ha0 : runPrimalTours 392 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 392 172 44000 17 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 392 172 44000 t u130) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 392 172 44000 14 3 u130).trans
        ((congrArg (runPrimalTours 392 172 44000 3) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 392 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 392 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 118042106 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 392 W14_D_FIN W14_EPS_172 (runCone 392 w14OuterCone c172_out) = 118042106 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 118042106 D24 (33714530 * 33714530) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 392 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 392 392 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 392 392 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 392, (gsSchedUQ24_180 392 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 392 w14OuterStages = (runPrimalTours 392 172 W14_EPS_172 17 (runPrimalTours 392 130 W14_EPS_PRE 40 (gsInitList180 392))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 392 w14OuterStages = (runPrimalTours 392 172 44000 17 (runPrimalTours 392 130 1024 40 (gsInitList180 392))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 392 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 392) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 392) (le_refl 392)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 392) (le_refl 392)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 118042106 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 392 W14_D_FIN W14_EPS_172
            (runCone 392 w14OuterCone (gsSchedUQ24_180 392 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 392 W14_D_FIN W14_EPS_172 (runCone 392 w14OuterCone c172_out) := hmono_n
      _ = 118042106 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((118042106 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((33714530 * 33714530 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
