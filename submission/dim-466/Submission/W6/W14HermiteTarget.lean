import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 466` Hermite Multiplier (`gamma = 636539 / 10000 = 63.653900`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x24` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `139366965` (`gamma_exact = 63.653813 <= 63.653900`).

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
def W14_GAMMA_NUM : Nat := 636539
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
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
[0, 1174537920, 2344024064, 3508458432, 4667841024, 5822171840, 6971450880, 8115678144, 9254853632, 10388977344,
  11518049280, 12642069440, 13761037824, 14874954432, 15983819264, 17087632320, 18186393600, 19280103104, 20368760832, 21452366784,
  22530920960, 23604423360, 24672873984, 25736272832, 26794619904, 27847915200, 28896158720, 29939350464, 30977490432, 32010578624,
  33038615040, 34061599680, 35079532544, 36092413632, 37100242944, 38103020480, 39100746240, 40093420224, 41081042432, 42063612864,
  43041131520, 44013598400, 44981013504, 45943376832, 46900688384, 47852948160, 48800156160, 49742312384, 50679416832, 51611469504,
  52538470400, 53460419520, 54377316864, 55289162432, 56195956224, 57097698240, 57994388480, 58886026944, 59772613632, 60654148544,
  61530631680, 62402063040, 63268442624, 64129770432, 64986046464, 65837270720, 66683443200, 67524563904, 68360632832, 69191649984,
  70017615360, 70838528960, 71654390784, 72465200832, 73270959104, 74071665600, 74867320320, 75657923264, 76443474432, 77223973824,
  77999421440, 78769817280, 79535161344, 80295453632, 81050694144, 81800882880, 82546019840, 83286105024, 84021138432, 84751120064,
  85476049920, 86195928000, 86910754304, 87620528832, 88325251584, 89024922560, 89719541760, 90409109184, 91093624832, 91773088704,
  92447500800, 93116861120, 93781169664, 94440426432, 95094631424, 95743784640, 96387886080, 97026935744, 97660933632, 98289879744,
  98913774080, 99532616640, 100146407424, 100755146432, 101358833664, 101957469120, 102551052800, 103139584704, 103723064832, 104301493184,
  104874869760, 105443194560, 106006467584, 106564688832, 107117858304, 107665976000, 108209041920, 108747056064, 109280018432, 109807929024,
  110330787840, 110848594880, 111361350144, 111869053632, 112371705344, 112869305280, 113361853440, 113849349824, 114331794432, 114809187264,
  115281528320, 115748817600, 116211055104, 116668240832, 117120374784, 117567456960, 118009487360, 118446465984, 118878392832, 119305267904,
  119727091200, 120143862720, 120555582464, 120962250432, 121363866624, 121760431040, 122151943680, 122538404544, 122919813632, 123296170944,
  123667476480, 124033730240, 124394932224, 124751082432, 125102180864, 125448227520, 125789222400, 126125165504, 126456056832, 126781896384,
  127102684160, 127418420160, 127729104384, 128034736832, 128335317504, 128630846400, 128921323520, 129206748864, 129487122432, 129762444224,
  130032714240, 130297932480, 130558098944, 130813213632, 131063276544, 131308287680, 131548247040, 131783154624, 132013010432, 132237814464,
  132457566720, 132672267200, 132881915904, 133086512832, 133286057984, 133480551360, 133669992960, 133854382784, 134033720832, 134208007104,
  134377241600, 134541424320, 134700555264, 134854634432, 135003661824, 135147637440, 135286561280, 135420433344, 135549253632, 135673022144,
  135791738880, 135905403840, 136014017024, 136117578432, 136216088064, 136309545920, 136397952000, 136481306304, 136559608832, 136632859584,
  136701058560, 136764205760, 136822301184, 136875344832, 136923336704, 136966276800, 137004165120, 137037001664, 137064786432, 137087519424,
  137105200640, 137117830080, 137125407744, 137127933632, 137125407744, 137117830080, 137105200640, 137087519424, 137064786432, 137037001664,
  137004165120, 136966276800, 136923336704, 136875344832, 136822301184, 136764205760, 136701058560, 136632859584, 136559608832, 136481306304,
  136397952000, 136309545920, 136216088064, 136117578432, 136014017024, 135905403840, 135791738880, 135673022144, 135549253632, 135420433344,
  135286561280, 135147637440, 135003661824, 134854634432, 134700555264, 134541424320, 134377241600, 134208007104, 134033720832, 133854382784,
  133669992960, 133480551360, 133286057984, 133086512832, 132881915904, 132672267200, 132457566720, 132237814464, 132013010432, 131783154624,
  131548247040, 131308287680, 131063276544, 130813213632, 130558098944, 130297932480, 130032714240, 129762444224, 129487122432, 129206748864,
  128921323520, 128630846400, 128335317504, 128034736832, 127729104384, 127418420160, 127102684160, 126781896384, 126456056832, 126125165504,
  125789222400, 125448227520, 125102180864, 124751082432, 124394932224, 124033730240, 123667476480, 123296170944, 122919813632, 122538404544,
  122151943680, 121760431040, 121363866624, 120962250432, 120555582464, 120143862720, 119727091200, 119305267904, 118878392832, 118446465984,
  118009487360, 117567456960, 117120374784, 116668240832, 116211055104, 115748817600, 115281528320, 114809187264, 114331794432, 113849349824,
  113361853440, 112869305280, 112371705344, 111869053632, 111361350144, 110848594880, 110330787840, 109807929024, 109280018432, 108747056064,
  108209041920, 107665976000, 107117858304, 106564688832, 106006467584, 105443194560, 104874869760, 104301493184, 103723064832, 103139584704,
  102551052800, 101957469120, 101358833664, 100755146432, 100146407424, 99532616640, 98913774080, 98289879744, 97660933632, 97026935744,
  96387886080, 95743784640, 95094631424, 94440426432, 93781169664, 93116861120, 92447500800, 91773088704, 91093624832, 90409109184,
  89719541760, 89024922560, 88325251584, 87620528832, 86910754304, 86195928000, 85476049920, 84751120064, 84021138432, 83286105024,
  82546019840, 81800882880, 81050694144, 80295453632, 79535161344, 78769817280, 77999421440, 77223973824, 76443474432, 75657923264,
  74867320320, 74071665600, 73270959104, 72465200832, 71654390784, 70838528960, 70017615360, 69191649984, 68360632832, 67524563904,
  66683443200, 65837270720, 64986046464, 64129770432, 63268442624, 62402063040, 61530631680, 60654148544, 59772613632, 58886026944,
  57994388480, 57097698240, 56195956224, 55289162432, 54377316864, 53460419520, 52538470400, 51611469504, 50679416832, 49742312384,
  48800156160, 47852948160, 46900688384, 45943376832, 44981013504, 44013598400, 43041131520, 42063612864, 41081042432, 40093420224,
  39100746240, 38103020480, 37100242944, 36092413632, 35079532544, 34061599680, 33038615040, 32010578624, 30977490432, 29939350464,
  28896158720, 27847915200, 26794619904, 25736272832, 24672873984, 23604423360, 22530920960, 21452366784, 20368760832, 19280103104,
  18186393600, 17087632320, 15983819264, 14874954432, 13761037824, 12642069440, 11518049280, 10388977344, 9254853632, 8115678144,
  6971450880, 5822171840, 4667841024, 3508458432, 2344024064, 1174537920, 0]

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
[0, 168500794, 336281762, 503342924, 669684302, 835305919, 1000207799, 1164389969, 1327852455, 1490595286,
  1652618491, 1813922101, 1974506148, 2134370663, 2293515681, 2451941236, 2609647363, 2766634099, 2922901480, 3078449544,
  3233278329, 3387387873, 3540778215, 3693449395, 3845401453, 3996634428, 4147148360, 4296943289, 4446019255, 4594376298,
  4742014457, 4888933771, 5035134278, 5180616016, 5325379022, 5469423332, 5612748982, 5755356006, 5897244436, 6038414304,
  6178865641, 6318598474, 6457612830, 6595908734, 6733486208, 6870345272, 7006485943, 7141908237, 7276612166, 7410597739,
  7543864963, 7676413839, 7808244367, 7939356542, 8069750355, 8199425792, 8328382836, 8456621464, 8584141649, 8710943357,
  8837026549, 8962391181, 9087037202, 9210964553, 9334173171, 9456662982, 9578433907, 9699485858, 9819818737, 9939432439,
  10058326847, 10176501835, 10293957266, 10410692991, 10526708848, 10642004663, 10756580247, 10870435397, 10983569891, 11095983492,
  11207675979, 11318647151, 11428896822, 11538424825, 11647231007, 11755315231, 11862677381, 11969317352, 12075235053, 12180430408,
  12284903355, 12388653845, 12491681843, 12593987327, 12695570286, 12796430723, 12896568652, 12995984097, 13094677095, 13192647692,
  13289895945, 13386421921, 13482225695, 13577307352, 13671666986, 13765304699, 13858220601, 13950414810, 14041887450, 14132638653,
  14222668557, 14311977307, 14400565054, 14488431953, 14575578165, 14662003856, 14747709196, 14832694359, 14916959524, 15000504872,
  15083330592, 15165436886, 15246823958, 15327492013, 15407441256, 15486671893, 15565184130, 15642978173, 15720054228, 15796412504,
  15872053209, 15946976548, 16021182726, 16094671943, 16167444397, 16239500282, 16310839790, 16381463109, 16451370421, 16520561904,
  16589037732, 16656798073, 16723843089, 16790172936, 16855787764, 16920687719, 16984872940, 17048343559, 17111099697, 17173141469,
  17234468978, 17295082320, 17354981579, 17414166830, 17472638136, 17530395548, 17587439106, 17643768838, 17699384758, 17754286867,
  17808475153, 17861949590, 17914710136, 17966756733, 18018089306, 18068707764, 18118611998, 18167801881, 18216277267, 18264037991,
  18311083866, 18357414685, 18403030219, 18447930216, 18492114402, 18535582475, 18578334111, 18620368957, 18661686633, 18702286732,
  18742168815, 18781332415, 18819777031, 18857502129, 18894507140, 18930791458, 18966354438, 19001195396, 19035313605, 19068708293,
  19101378644, 19133323792, 19164542820, 19195034757, 19224798575, 19253833184, 19282137431, 19309710093, 19336549875, 19362655402,
  19388025214, 19412657761, 19436551391, 19459704343, 19482114736, 19503780553, 19524699624, 19544869605, 19564287941, 19582956756,
  19600878217, 19618054372, 19634487107, 19650178356, 19665130014, 19679344660, 19692823512, 19705568397, 19717581104, 19728863385,
  19739416955, 19749243491, 19758344634, 19766721986, 19774377066, 19781311403, 19787526487, 19793023770, 19797804667, 19801870555,
  19805222725, 19807862478, 19809791076, 19811009743, 19811519665, 19811321939, 19810417673, 19808807936, 19806493758, 19803476130,
  19799756002, 19795334284, 19790211847, 19784389467, 19777867934, 19770647997, 19762730363, 19754115698, 19744804626, 19734798403,
  19724098803, 19712706191, 19700621002, 19687843512, 19674373954, 19660212633, 19645359690, 19629815220, 19613580004, 19596654036,
  19579037266, 19560729593, 19541730869, 19522040895, 19501659425, 19480586292, 19458821144, 19436363579, 19413213140, 19389369456,
  19364831960, 19339600030, 19313673132, 19287050527, 19259731862, 19231716426, 19203003295, 19173591483, 19143479941, 19112667555,
  19081153305, 19048935940, 19016014141, 18982386517, 18948051604, 18913008037, 18877254200, 18840788397, 18803608853, 18765713972,
  18727101948, 18687770484, 18647717614, 18606941182, 18565438765, 18523208157, 18480246705, 18436552050, 18392121279, 18346951664,
  18301040276, 18254384050, 18206979820, 18158824260, 18109913871, 18060245038, 18009813991, 17958616800, 17906649384, 17853907443,
  17800386681, 17746082408, 17690989726, 17635103516, 17578418424, 17520928843, 17462628904, 17403512447, 17343573011, 17282803804,
  17221197768, 17158747346, 17095444565, 17031280996, 16966247711, 16900335230, 16833533464, 16765831644, 16697218273, 16627680933,
  16557206218, 16485779577, 16413385113, 16340005340, 16265620817, 16190209700, 16113747078, 16036203255, 15958183783, 15879696586,
  15800728283, 15721259891, 15641299351, 15560843783, 15479983881, 15398545346, 15316608463, 15234170221, 15151227566, 15067777404,
  14983816596, 14899341961, 14814350272, 14728832355, 14642790796, 14556222228, 14469123233, 14381490345, 14293320043, 14204602566,
  14115340485, 14025530120, 13935167745, 13844249552, 13752765219, 13660717305, 13568101846, 13474914786, 13381152017, 13286809364,
  13191882583, 13096367359, 13000252377, 12903540110, 12806226020, 12708305489, 12609773816, 12510626220, 12410945607, 12310800355,
  12210009125, 12108581530, 12006497291, 11903750908, 11800352168, 11696279983, 11591528559, 11486187013, 11380154153, 11273423798,
  11165989672, 11057845338, 10948984240, 10839399700, 10729102016, 10618067026, 10506287608, 10393756446, 10280484094, 10166444873,
  10051630992, 9936053160, 9819684439, 9702574022, 9584675050, 9465959267, 9346417668, 9226040976, 9104819694, 8982764932,
  8859845778, 8736051952, 8611372912, 8485797779, 8359337863, 8231959151, 8103649787, 7974397582, 7844224278, 7713100724,
  7580961538, 7447847269, 7313731443, 7178576946, 7042409638, 6905169358, 6766891530, 6627501758, 6487021244, 6345421196,
  6202680791, 6058784120, 5913706909, 5767423680, 5619915537, 5471158845, 5321129104, 5169802590, 5017146993, 4863158275,
  4707781106, 4550983657, 4392732370, 4232991511, 4071722885, 3908886712, 3744439438, 3578335637, 3410525970, 3240968990,
  3069592835, 2896335705, 2721130572, 2543903915, 2364575044, 2183055533, 1999246821, 1813043348, 1624314019, 1432917870,
  1238692797, 1041449216, 840964605, 636967304, 429125534, 217018830, 0]

private def eVec130 : List Nat :=
[0, 10304388, 20566261, 30785294, 40961163, 51093550, 61182137, 71226614, 81226672, 91182004,
  101092309, 110957289, 120776649, 130550097, 140277346, 149958112, 159592112, 169179070, 178718711, 188210766,
  197654966, 207051047, 216398750, 225697817, 234947994, 244149031, 253300682, 262402702, 271454851, 280456893,
  289408593, 298309722, 307160051, 315959359, 324707423, 333404027, 342048956, 350642001, 359182953, 367671607,
  376107764, 384491224, 392821794, 401099280, 409323495, 417494254, 425611373, 433674674, 441683980, 449639119,
  457539919, 465386215, 473177842, 480914640, 488596449, 496223115, 503794486, 511310413, 518770749, 526175352,
  533524080, 540816796, 548053365, 555233656, 562357539, 569424888, 576435580, 583389494, 590286512, 597126519,
  603909402, 610635052, 617303362, 623914227, 630467545, 636963219, 643401150, 649781246, 656103415, 662367568,
  668573622, 674721498, 680811120, 686842420, 692815331, 698729794, 704585751, 710383149, 716121943, 721802086,
  727423541, 732986271, 738490245, 743935436, 749321819, 754649376, 759918090, 765127948, 770278943, 775371068,
  780404324, 785378712, 790294237, 795150908, 799948738, 804687742, 809367939, 813989351, 818552003, 823055924,
  827501144, 831887699, 836215624, 840484961, 844695752, 848848043, 852941882, 856977322, 860954415, 864873219,
  868733791, 872536195, 876280495, 879966756, 883595048, 887165442, 890678013, 894132835, 897529988, 900869552,
  904151609, 907376244, 910543545, 913653600, 916706500, 919702339, 922641210, 925523211, 928348441, 931117000,
  933828991, 936484518, 939083686, 941626603, 944113379, 946544125, 948918952, 951237976, 953501312, 955709077,
  957861389, 959958370, 962000140, 963986823, 965918543, 967795425, 969617598, 971385188, 973098326, 974757143,
  976361770, 977912340, 979408990, 980851852, 982241065, 983576766, 984859094, 986088188, 987264190, 988387241,
  989457483, 990475061, 991440119, 992352803, 993213259, 994021634, 994778076, 995482734, 996135758, 996737298,
  997287504, 997786530, 998234527, 998631649, 998978050, 999273884, 999519306, 999714472, 999859538, 999954662,
  1000000000, 999995711, 999941954, 999838886, 999686669, 999485461, 999235423, 998936716, 998589501, 998193940,
  997750195, 997258428, 996718803, 996131481, 995496627, 994814404, 994084976, 993308507, 992485163, 991615304,
  990699287, 989737467, 988730197, 987677827, 986580703, 985439170, 984253569, 983024239, 981751517, 980435736,
  979077228, 977676321, 976233342, 974748614, 973222458, 971655193, 970047135, 968398598, 966709893, 964981329,
  963213214, 961405850, 959559541, 957674585, 955751280, 953789921, 951790800, 949754209, 947680435, 945569764,
  943422481, 941238866, 939019199, 936763758, 934472818, 932146652, 929785531, 927389723, 924959496, 922495114,
  919996840, 917464935, 914899657, 912301264, 909670009, 907006146, 904309925, 901581596, 898821405, 896029598,
  893206418, 890352105, 887466900, 884551040, 881604761, 878628297, 875621880, 872585740, 869520107, 866425207,
  863301264, 860148504, 856967146, 853757412, 850519520, 847253685, 843960124, 840639048, 837290671, 833915202,
  830512849, 827083820, 823628318, 820146549, 816638714, 813105013, 809545646, 805960810, 802350701, 798715513,
  795055440, 791370672, 787661399, 783927811, 780170094, 776388434, 772583014, 768754018, 764901628, 761026022,
  757127380, 753205879, 749261694, 745295000, 741305971, 737294778, 733261591, 729206580, 725129913, 721031756,
  716912275, 712771633, 708609993, 704427517, 700224366, 696000697, 691756670, 687492440, 683208163, 678903993,
  674580084, 670236586, 665873652, 661491429, 657090068, 652669714, 648230514, 643772613, 639296155, 634801282,
  630288137, 625756859, 621207589, 616640464, 612055622, 607453199, 602833331, 598196152, 593558973, 588921794,
  584284615, 579647436, 575010257, 570373078, 565735899, 561098720, 556461541, 551824362, 547187183, 542550004,
  537912825, 533275646, 528638467, 524001288, 519364109, 514726930, 510089751, 505452572, 500815393, 496178214,
  491541035, 486903856, 482266677, 477629498, 472992319, 468355140, 463717961, 459080782, 454443603, 449806424,
  445169245, 440532066, 435894887, 431257708, 426620529, 421983350, 417346171, 412708992, 408071813, 403434634,
  398797455, 394160276, 389523097, 384885918, 380248739, 375611560, 370974381, 366337202, 361700023, 357062844,
  352425665, 347788486, 343151307, 338514128, 333876949, 329239770, 324602591, 319965412, 315328233, 310691054,
  306053875, 301416696, 296779517, 292142338, 287505159, 282867980, 278230800, 273593620, 268956440, 264319260,
  259682080, 255044900, 250407720, 245770540, 241133360, 236496180, 231859000, 227221820, 222584640, 217947460,
  213310280, 208673100, 204035920, 199398740, 194761560, 190124380, 185487200, 180850020, 176212840, 171575660,
  166938480, 162301300, 157664120, 153026940, 148389760, 143752580, 139115400, 134478220, 129841040, 125203860,
  120566680, 115929500, 111292320, 106655140, 102017960, 97380780, 92743600, 88106420, 83469240, 78832060,
  74194880, 69557700, 64920520, 60283340, 55646160, 51008980, 46371800, 41734620, 37097440, 32460260,
  27823080, 23185900, 18548720, 13911540, 9274360, 4637180, 0]

private def u130 : List Nat :=
[0, 168500795, 336281763, 503342925, 669684303, 835305920, 1000207800, 1164389970, 1327852456, 1490595288,
  1652618493, 1813922103, 1974506150, 2134370665, 2293515683, 2451941238, 2609647365, 2766634102, 2922901483, 3078449547,
  3233278332, 3387387876, 3540778218, 3693449398, 3845401456, 3996634431, 4147148364, 4296943293, 4446019259, 4594376302,
  4742014461, 4888933775, 5035134282, 5180616020, 5325379026, 5469423337, 5612748987, 5755356011, 5897244441, 6038414309,
  6178865646, 6318598479, 6457612835, 6595908739, 6733486213, 6870345278, 7006485949, 7141908243, 7276612172, 7410597745,
  7543864969, 7676413845, 7808244373, 7939356548, 8069750361, 8199425798, 8328382843, 8456621471, 8584141656, 8710943364,
  8837026556, 8962391188, 9087037209, 9210964560, 9334173178, 9456662989, 9578433914, 9699485866, 9819818745, 9939432447,
  10058326855, 10176501843, 10293957274, 10410692999, 10526708856, 10642004671, 10756580255, 10870435405, 10983569899, 11095983500,
  11207675988, 11318647160, 11428896831, 11538424834, 11647231016, 11755315240, 11862677390, 11969317361, 12075235062, 12180430417,
  12284903364, 12388653854, 12491681852, 12593987336, 12695570295, 12796430733, 12896568662, 12995984107, 13094677105, 13192647702,
  13289895955, 13386421931, 13482225705, 13577307362, 13671666996, 13765304709, 13858220611, 13950414820, 14041887460, 14132638663,
  14222668567, 14311977317, 14400565065, 14488431964, 14575578176, 14662003867, 14747709207, 14832694370, 14916959535, 15000504883,
  15083330603, 15165436897, 15246823969, 15327492024, 15407441267, 15486671904, 15565184141, 15642978184, 15720054239, 15796412515,
  15872053220, 15946976559, 16021182737, 16094671954, 16167444409, 16239500294, 16310839802, 16381463121, 16451370433, 16520561916,
  16589037744, 16656798085, 16723843101, 16790172948, 16855787776, 16920687731, 16984872952, 17048343571, 17111099709, 17173141481,
  17234468990, 17295082332, 17354981591, 17414166842, 17472638148, 17530395560, 17587439118, 17643768850, 17699384770, 17754286879,
  17808475165, 17861949602, 17914710148, 17966756745, 18018089318, 18068707776, 18118612010, 18167801893, 18216277279, 18264038003,
  18311083878, 18357414697, 18403030231, 18447930228, 18492114414, 18535582487, 18578334123, 18620368969, 18661686645, 18702286744,
  18742168827, 18781332427, 18819777043, 18857502141, 18894507152, 18930791470, 18966354450, 19001195408, 19035313617, 19068708305,
  19101378656, 19133323804, 19164542832, 19195034769, 19224798587, 19253833196, 19282137443, 19309710105, 19336549887, 19362655414,
  19388025226, 19412657773, 19436551403, 19459704355, 19482114748, 19503780565, 19524699636, 19544869617, 19564287953, 19582956768,
  19600878229, 19618054384, 19634487119, 19650178368, 19665130026, 19679344672, 19692823524, 19705568409, 19717581116, 19728863397,
  19739416967, 19749243503, 19758344646, 19766721998, 19774377078, 19781311415, 19787526499, 19793023782, 19797804679, 19801870567,
  19805222737, 19807862490, 19809791088, 19811009755, 19811519677, 19811321951, 19810417685, 19808807948, 19806493770, 19803476142,
  19799756014, 19795334296, 19790211859, 19784389479, 19777867946, 19770648009, 19762730375, 19754115710, 19744804638, 19734798415,
  19724098815, 19712706203, 19700621013, 19687843523, 19674373965, 19660212644, 19645359701, 19629815231, 19613580015, 19596654047,
  19579037277, 19560729604, 19541730880, 19522040906, 19501659436, 19480586303, 19458821155, 19436363590, 19413213151, 19389369467,
  19364831971, 19339600041, 19313673143, 19287050538, 19259731873, 19231716437, 19203003306, 19173591494, 19143479952, 19112667566,
  19081153315, 19048935950, 19016014151, 18982386527, 18948051614, 18913008047, 18877254210, 18840788407, 18803608863, 18765713982,
  18727101958, 18687770494, 18647717624, 18606941192, 18565438775, 18523208167, 18480246715, 18436552060, 18392121289, 18346951674,
  18301040286, 18254384060, 18206979829, 18158824269, 18109913880, 18060245047, 18009814000, 17958616809, 17906649393, 17853907452,
  17800386690, 17746082417, 17690989735, 17635103525, 17578418433, 17520928852, 17462628913, 17403512456, 17343573020, 17282803813,
  17221197777, 17158747355, 17095444573, 17031281004, 16966247719, 16900335238, 16833533472, 16765831652, 16697218281, 16627680941,
  16557206226, 16485779585, 16413385121, 16340005348, 16265620825, 16190209708, 16113747086, 16036203263, 15958183791, 15879696594,
  15800728291, 15721259898, 15641299358, 15560843790, 15479983888, 15398545353, 15316608470, 15234170228, 15151227573, 15067777411,
  14983816603, 14899341968, 14814350279, 14728832362, 14642790803, 14556222235, 14469123240, 14381490352, 14293320050, 14204602572,
  14115340491, 14025530126, 13935167751, 13844249558, 13752765225, 13660717311, 13568101852, 13474914792, 13381152023, 13286809370,
  13191882589, 13096367365, 13000252383, 12903540116, 12806226026, 12708305495, 12609773822, 12510626225, 12410945612, 12310800360,
  12210009130, 12108581535, 12006497296, 11903750913, 11800352173, 11696279988, 11591528564, 11486187018, 11380154158, 11273423803,
  11165989677, 11057845343, 10948984245, 10839399705, 10729102021, 10618067030, 10506287612, 10393756450, 10280484098, 10166444877,
  10051630996, 9936053164, 9819684443, 9702574026, 9584675054, 9465959271, 9346417672, 9226040980, 9104819698, 8982764936,
  8859845782, 8736051956, 8611372916, 8485797782, 8359337866, 8231959154, 8103649790, 7974397585, 7844224281, 7713100727,
  7580961541, 7447847272, 7313731446, 7178576949, 7042409641, 6905169361, 6766891533, 6627501761, 6487021247, 6345421199,
  6202680794, 6058784122, 5913706911, 5767423682, 5619915539, 5471158847, 5321129106, 5169802592, 5017146995, 4863158277,
  4707781108, 4550983659, 4392732372, 4232991513, 4071722887, 3908886714, 3744439440, 3578335639, 3410525972, 3240968991,
  3069592836, 2896335706, 2721130573, 2543903916, 2364575045, 2183055534, 1999246822, 1813043349, 1624314020, 1432917871,
  1238692798, 1041449217, 840964606, 636967305, 429125535, 217018831, 0]

private def c172_m0 : List Nat :=
[0, 139369612, 278146772, 416331589, 553924176, 690924648, 827333120, 963149709, 1098374534, 1233007714,
  1367049371, 1500499627, 1633358604, 1765626426, 1897303217, 2028389101, 2158884203, 2288788648, 2418102561, 2546826067,
  2674959290, 2802502356, 2929455387, 3055818508, 3181591840, 3306775506, 3431369626, 3555374320, 3678789707, 3801615903,
  3923853024, 4045501184, 4166560495, 4287031067, 4406913008, 4526206423, 4644911420, 4763028107, 4880556591, 4997496975,
  5113849359, 5229613839, 5344790508, 5459379455, 5573380764, 5686794519, 5799620799, 5911859678, 6023511226, 6134575507,
  6245052581, 6354942503, 6464245321, 6572961079, 6681089815, 6788631560, 6895586341, 7001954177, 7107735082, 7212929062,
  7317536118, 7421556244, 7524989428, 7627835650, 7730094883, 7831767091, 7932852230, 8033350248, 8133261084, 8232584669,
  8331320924, 8429469760, 8527031080, 8624004776, 8720390730, 8816188814, 8911398889, 9006020805, 9100054401, 9193499504,
  9286355928, 9378623475, 9470301935, 9561391084, 9651890685, 9741800486, 9831120221, 9919849610, 10007988356, 10095536148,
  10182492657, 10268857538, 10354630429, 10439810949, 10524398699, 10608393260, 10691794194, 10774601042, 10856813324, 10938430537,
  11019452156, 11099877630, 11179706385, 11258937819, 11337571303, 11415606181, 11493041764, 11569877335, 11646112143, 11721745402,
  11796776290, 11871203946, 11945027468, 12018245912, 12090858286, 12162863551, 12234260613, 12305048323, 12375225468, 12444790769,
  12513742871, 12582080339, 12649801642, 12716905145, 12783389082, 12849254821, 12914503711, 12979137085, 13043156256, 13106562878,
  13169358754, 13231545127, 13293123223, 13354094225, 13414459324, 13474219692, 13533376484, 13591930838, 13649883847, 13707236613,
  13763990220, 13820145735, 13875704205, 13930666635, 13985033984, 14038807248, 14091987457, 14144575516, 14196572285, 14247978716,
  14298795713, 14349024192, 14398665188, 14447719523, 14496187972, 14544071321, 14591370394, 14638085939, 14684218685, 14729769344,
  14774738608, 14819127152, 14862935660, 14906164798, 14948815184, 14990887415, 15032382101, 15073299833, 15113641244, 15153406885,
  15192597195, 15231212655, 15269253727, 15306721397, 15343615634, 15379936872, 15415685525, 15450861987, 15485466633, 15519499815,
  15552961867, 15585853101, 15618173774, 15649924157, 15681104499, 15711715028, 15741755951, 15771227453, 15800129660, 15828462714,
  15856226734, 15883421816, 15910048035, 15936105403, 15961593949, 15986513678, 16010864571, 16034646586, 16057859656, 16080503690,
  16102578573, 16124084124, 16145020178, 16165386545, 16185183008, 16204409324, 16223065225, 16241150925, 16258667035, 16275613108,
  16291988756, 16307793474, 16323026730, 16337688049, 16351776839, 16365292476, 16378234858, 16390603296, 16402397068, 16413615421,
  16424257567, 16434322686, 16443809923, 16452718489, 16461047458, 16468795867, 16475962718, 16482547080, 16488547876, 16493963992,
  16498794382, 16503037849, 16506693490, 16509760133, 16512236450, 16514121068, 16515412567, 16516109482, 16516210419, 16515713813,
  16514618048, 16512921457, 16510622318, 16507718986, 16504209627, 16500092348, 16495365198, 16490026362, 16484073866, 16477505368,
  16470318775, 16462511852, 16454082160, 16445027427, 16435345042, 16425032616, 16414087341, 16402506549, 16390287418, 16377427024,
  16363922365, 16349770316, 16334967622, 16319510937, 16303396796, 16286621612, 16269181680, 16251073130, 16232292089, 16212834386,
  16192695687, 16171871489, 16150357107, 16128147661, 16105238066, 16081623014, 16057296964, 16032254118, 16006488471, 15979993634,
  15952762895, 15924789190, 15896065067, 15866582649, 15836333587, 15805309006, 15773499467, 15740894820, 15707484153, 15673255668,
  15638196529, 15602292673, 15565528525, 15527886653, 15489347238, 15449886440, 15410041277, 15369810045, 15329191012, 15288182438,
  15246844162, 15205203430, 15163165820, 15120729530, 15077888472, 15034645070, 14990997465, 14946943776, 14902482104, 14857606141,
  14812318337, 14766616733, 14720499346, 14673964175, 14627004675, 14579614216, 14531799840, 14483568674, 14434900107, 14385787280,
  14336246740, 14286271596, 14235864386, 14185046801, 14133783065, 14082066034, 14029898200, 13977286990, 13924220199, 13870695397,
  13816710116, 13762261878, 13707348163, 13651971525, 13596129416, 13539814082, 13483022867, 13425758359, 13368017869, 13309809318,
  13251119323, 13191928898, 13132245981, 13072067689, 13011484714, 12950322753, 12888662090, 12826499709, 12763832555, 12700657529,
  12636971490, 12572771253, 12508053589, 12442809319, 12377041028, 12310745344, 12243918846, 12176558063, 12108659473, 12040213309,
  11971222140, 11901682282, 11831590004, 11760941495, 11689726428, 11617947359, 11545600320, 11472681250, 11399186037, 11325110502,
  11250450396, 11175201399, 11099352192, 11022905243, 10945856009, 10868199866, 10789932109, 10711047951, 10631630293, 10551747508,
  10471218251, 10390052130, 10308228859, 10225742932, 10142604130, 10058791359, 9974298819, 9889215620, 9803440563, 9716967460,
  9629790028, 9541901822, 9453296279, 9363966713, 9273923415, 9183142214, 9091615979, 8999337386, 8906316981, 8812529075,
  8717965868, 8622638059, 8526518699, 8429656972, 8332006008, 8233537540, 8134242551, 8034111752, 7933135635, 7831325297,
  7728649814, 7625098891, 7520661973, 7415328165, 7309108764, 7201969741, 7093899223, 6984885004, 6874948809, 6764061469,
  6652157583, 6539277679, 6425395264, 6310473201, 6194537327, 6077527458, 5959478992, 5840317509, 5720064181, 5598690189,
  5476174678, 5352501707, 5227646968, 5101584948, 4974296711, 4845758582, 4715946019, 4584835250, 4452393915, 4318617925,
  4183451892, 4046863927, 3908820404, 3769285519, 3628220998, 3485586977, 3341339808, 3195433963, 3047819991, 2898456319,
  2747270943, 2594201907, 2439182003, 2282137505, 2122987487, 1961643248, 1798005901, 1631969495, 1463402459, 1292163230,
  1118088938, 940988975, 760639387, 576766366, 389034551, 197016314, 0]

private def c172_out : List Nat :=
[0, 139366967, 278141496, 416323698, 553913684, 690911570, 827317471, 963131504, 1098353788, 1232984443,
  1367023590, 1500471350, 1633327847, 1765593204, 1897267545, 2028350995, 2158843678, 2288745719, 2418057244, 2546778377,
  2674909243, 2802449967, 2929400672, 3055761482, 3181532519, 3306713905, 3431305761, 3555308207, 3678721361, 3801545341,
  3923780261, 4045426236, 4166483378, 4286951796, 4406831599, 4526122893, 4644825784, 4762940382, 4880466792, 4997405118,
  5113755460, 5229517914, 5344692573, 5459279526, 5573278857, 5686690650, 5799514984, 5911751933, 6023401567, 6134463951,
  6244939144, 6354827200, 6464128169, 6572842094, 6680969013, 6788508957, 6895461953, 7001828020, 7107607172, 7212799415,
  7317404750, 7421423171, 7524854666, 7627699216, 7729956793, 7831627361, 7932710876, 8033207286, 8133116531, 8232438541,
  8331173237, 8429320530, 8526880323, 8623852508, 8720236968, 8816033573, 8911242185, 9005862655, 9099894821, 9193338509,
  9286193535, 9378459700, 9470136794, 9561224593, 9651722860, 9741631343, 9830949776, 9919677879, 10007815355, 10095361893,
  10182317164, 10268680823, 10354452508, 10439631838, 10524218414, 10608211817, 10691611608, 10774417329, 10856628500, 10938244618,
  11019265158, 11099689569, 11179517277, 11258747679, 11337380148, 11415414025, 11492848624, 11569683227, 11645917082, 11721549404,
  11796579370, 11871006120, 11944828752, 12018046321, 12090657836, 12162662257, 12234058491, 12304845388, 12375021736, 12444586255,
  12513537591, 12581874308, 12649594876, 12716697659, 12783180891, 12849045941, 12914294157, 12978926872, 13042945399, 13106351392,
  13169146653, 13231332426, 13292909937, 13353880369, 13414244912, 13474004739, 13533161004, 13591714845, 13649667356, 13707019638,
  13763772775, 13819927833, 13875485860, 13930447861, 13984814795, 14038587657, 14091767478, 14144355162, 14196351570, 14247757652,
  14298574314, 14348802471, 14398443158, 14447497197, 14495965363, 14543848442, 14591147257, 14637862557, 14683995071, 14729545510,
  14774514567, 14818902916, 14862711241, 14905940209, 14948590437, 14990662522, 15032157074, 15073074684, 15113415985, 15153181528,
  15192371751, 15230987136, 15269028144, 15306495763, 15343389959, 15379711168, 15415459803, 15450636259, 15485240909, 15519274107,
  15552736186, 15585627458, 15617948181, 15649698624, 15680879037, 15711489648, 15741530663, 15771002268, 15799904589, 15828237767,
  15856001921, 15883197148, 15909823522, 15935881056, 15961369778, 15986289693, 16010640782, 16034423003, 16057636289, 16080280549,
  16102355668, 16123861465, 16144797774, 16165164406, 16184961143, 16204187743, 16222843938, 16240929941, 16258446364, 16275392759,
  16291768738, 16307573797, 16322807402, 16337469080, 16351558238, 16365074252, 16378017020, 16390385853, 16402180029, 16413398794,
  16424041362, 16434106911, 16443594587, 16452503600, 16460833025, 16468581899, 16475749223, 16482334066, 16488335352, 16493751966,
  16498582863, 16502826845, 16506483009, 16509550183, 16512027039, 16513912204, 16515204258, 16515901736, 16516003243, 16515507215,
  16514412037, 16512716040, 16510417503, 16507514781, 16504006039, 16499889385, 16495162867, 16489824671, 16483872822, 16477304979,
  16470119048, 16462312794, 16453883779, 16444829730, 16435148036, 16424836309, 16413891740, 16402311660, 16390093249, 16377233581,
  16363729655, 16349578347, 16334776400, 16319320469, 16303207089, 16286432673, 16268993516, 16250885747, 16232105494, 16212648585,
  16192510687, 16171687297, 16150173729, 16127965103, 16105056335, 16081442117, 16057116906, 16032074906, 16006310111, 15979816132,
  15952586257, 15924613422, 15895890176, 15866408640, 15836160466, 15805136779, 15773328140, 15740724400, 15707314645, 15673087079,
  15638028865, 15602125939, 15565362727, 15527721796, 15489183328, 15449723483, 15409879273, 15369648994, 15329030914, 15288023293,
  15246685970, 15205046191, 15163009534, 15120574197, 15077734092, 15034491643, 14990844991, 14946792255, 14902331536, 14857456525,
  14812169674, 14766469023, 14720352589, 14673818371, 14626859824, 14579470318, 14531656895, 14483426682, 14434759068, 14385647194,
  14336107607, 14286133416, 14235727159, 14184910527, 14133647744, 14081931666, 14029764785, 13977154528, 13924088690, 13870564841,
  13816580513, 13762133228, 13707220466, 13651844781, 13596003625, 13539689244, 13482898982, 13425635427, 13367895890, 13309688292,
  13250999250, 13191809778, 13132127814, 13071950475, 13011368453, 12950207445, 12888547735, 12826386307, 12763720106, 12700546033,
  12636860947, 12572661663, 12507944952, 12442701635, 12376934297, 12310639566, 12243814021, 12176454191, 12108556554, 12040111343,
  11971121127, 11901582222, 11831490897, 11760843341, 11689629227, 11617851111, 11545505025, 11472586908, 11399092648, 11325018066,
  11250358913, 11175110869, 11099262615, 11022816619, 10945768338, 10868113148, 10789846344, 10710963139, 10631546434, 10551664602,
  10471136298, 10389971130, 10308148812, 10225663838, 10142525989, 10058714171, 9974222584, 9889140338, 9803366234, 9716894084,
  9629717605, 9541830352, 9453225762, 9363897149, 9273854804, 9183074556, 9091549274, 8999271634, 8906252182, 8812465229,
  8717902975, 8622576118, 8526457711, 8429596937, 8331946926, 8233479411, 8134185375, 8034055529, 7933080365, 7831270980,
  7728596450, 7625046480, 7520610515, 7415277660, 7309059212, 7201921141, 7093851575, 6984838309, 6874903067, 6764016680,
  6652113747, 6539234796, 6425353334, 6310432224, 6194497303, 6077488386, 5959440873, 5840280343, 5720027968, 5598654929,
  5476140371, 5352468353, 5227614567, 5101553500, 4974266216, 4845729040, 4715917429, 4584807613, 4452367231, 4318592194,
  4183427114, 4046840102, 3908797532, 3769263600, 3628200032, 3485566964, 3341320748, 3195415856, 3047802837, 2898440118,
  2747255695, 2594187612, 2439168661, 2282125116, 2122976051, 1961632765, 1797996371, 1631960918, 1463394835, 1292156559,
  1118083220, 940984210, 760635575, 576763507, 389032645, 197015361, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 466 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 336 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 87072678 87747660 1000000 tailC_130_1024 336 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 206487367323 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    206487367323 * 674982 ^ 60 ≤ 12 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 12 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 466, (runPrimalTours 466 130 1024 60 (gsInitList180 466)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 466) (b := 130) (epsP := 1024) (s_sub_b := 336) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 87072678) (bp := 87747660) (p := 674982) (q := 1000000)
    (D := 1000000000) (A := 206487367323) (B := 12) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 466 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 294) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 466 172 44000 10 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 294) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 466 172 44000 24 u130 = c172_out := by
  have ha0 : runPrimalTours 466 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 466 172 44000 24 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 466 172 44000 t u130) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 466 172 44000 14 10 u130).trans
        ((congrArg (runPrimalTours 466 172 44000 10) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 466 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 466 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 139366965 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 466 W14_D_FIN W14_EPS_172 (runCone 466 w14OuterCone c172_out) = 139366965 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 139366965 D24 (636539 * 636539) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 466 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 466 466 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 466 466 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 466, (gsSchedUQ24_180 466 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 466 w14OuterStages = (runPrimalTours 466 172 W14_EPS_172 24 (runPrimalTours 466 130 W14_EPS_PRE 60 (gsInitList180 466))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 466 w14OuterStages = (runPrimalTours 466 172 44000 24 (runPrimalTours 466 130 1024 60 (gsInitList180 466))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 466 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 466) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 466) (le_refl 466)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 466) (le_refl 466)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 139366965 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 466 W14_D_FIN W14_EPS_172
            (runCone 466 w14OuterCone (gsSchedUQ24_180 466 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 466 W14_D_FIN W14_EPS_172 (runCone 466 w14OuterCone c172_out) := hmono_n
      _ = 139366965 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((139366965 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((636539 * 636539 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
