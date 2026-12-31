import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 485` Hermite Multiplier (`gamma = 751749 / 10000 = 75.174900`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 171x5 -> 172x24` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `144948909` (`gamma_exact = 75.174653 <= 75.174900`).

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
def W14_GAMMA_NUM : Nat := 751749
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
[0, 1222529792, 2440007808, 3652434048, 4859808512, 6062131200, 7259402112, 8451621248, 9638788608, 10820904192,
  11997968000, 13169980032, 14336940288, 15498848768, 16655705472, 17807510400, 18954263552, 20095964928, 21232614528, 22364212352,
  23490758400, 24612252672, 25728695168, 26840085888, 27946424832, 29047712000, 30143947392, 31235131008, 32321262848, 33402342912,
  34478371200, 35549347712, 36615272448, 37676145408, 38731966592, 39782736000, 40828453632, 41869119488, 42904733568, 43935295872,
  44960806400, 45981265152, 46996672128, 48007027328, 49012330752, 50012582400, 51007782272, 51997930368, 52983026688, 53963071232,
  54938064000, 55908004992, 56872894208, 57832731648, 58787517312, 59737251200, 60681933312, 61621563648, 62556142208, 63485668992,
  64410144000, 65329567232, 66243938688, 67153258368, 68057526272, 68956742400, 69850906752, 70740019328, 71624080128, 72503089152,
  73377046400, 74245951872, 75109805568, 75968607488, 76822357632, 77671056000, 78514702592, 79353297408, 80186840448, 81015331712,
  81838771200, 82657158912, 83470494848, 84278779008, 85082011392, 85880192000, 86673320832, 87461397888, 88244423168, 89022396672,
  89795318400, 90563188352, 91326006528, 92083772928, 92836487552, 93584150400, 94326761472, 95064320768, 95796828288, 96524284032,
  97246688000, 97964040192, 98676340608, 99383589248, 100085786112, 100782931200, 101475024512, 102162066048, 102844055808, 103520993792,
  104192880000, 104859714432, 105521497088, 106178227968, 106829907072, 107476534400, 108118109952, 108754633728, 109386105728, 110012525952,
  110633894400, 111250211072, 111861475968, 112467689088, 113068850432, 113664960000, 114256017792, 114842023808, 115422978048, 115998880512,
  116569731200, 117135530112, 117696277248, 118251972608, 118802616192, 119348208000, 119888748032, 120424236288, 120954672768, 121480057472,
  122000390400, 122515671552, 123025900928, 123531078528, 124031204352, 124526278400, 125016300672, 125501271168, 125981189888, 126456056832,
  126925872000, 127390635392, 127850347008, 128305006848, 128754614912, 129199171200, 129638675712, 130073128448, 130502529408, 130926878592,
  131346176000, 131760421632, 132169615488, 132573757568, 132972847872, 133366886400, 133755873152, 134139808128, 134518691328, 134892522752,
  135261302400, 135625030272, 135983706368, 136337330688, 136685903232, 137029424000, 137367892992, 137701310208, 138029675648, 138352989312,
  138671251200, 138984461312, 139292619648, 139595726208, 139893780992, 140186784000, 140474735232, 140757634688, 141035482368, 141308278272,
  141576022400, 141838714752, 142096355328, 142348944128, 142596481152, 142838966400, 143076399872, 143308781568, 143536111488, 143758389632,
  143975616000, 144187790592, 144394913408, 144596984448, 144794003712, 144985971200, 145172886912, 145354750848, 145531563008, 145703323392,
  145870032000, 146031688832, 146188293888, 146339847168, 146486348672, 146627798400, 146764196352, 146895542528, 147021836928, 147143079552,
  147259270400, 147370409472, 147476496768, 147577532288, 147673516032, 147764448000, 147850328192, 147931156608, 148006933248, 148077658112,
  148143331200, 148203952512, 148259522048, 148310039808, 148355505792, 148395920000, 148431282432, 148461593088, 148486851968, 148507059072,
  148522214400, 148532317952, 148537369728, 148537369728, 148532317952, 148522214400, 148507059072, 148486851968, 148461593088, 148431282432,
  148395920000, 148355505792, 148310039808, 148259522048, 148203952512, 148143331200, 148077658112, 148006933248, 147931156608, 147850328192,
  147764448000, 147673516032, 147577532288, 147476496768, 147370409472, 147259270400, 147143079552, 147021836928, 146895542528, 146764196352,
  146627798400, 146486348672, 146339847168, 146188293888, 146031688832, 145870032000, 145703323392, 145531563008, 145354750848, 145172886912,
  144985971200, 144794003712, 144596984448, 144394913408, 144187790592, 143975616000, 143758389632, 143536111488, 143308781568, 143076399872,
  142838966400, 142596481152, 142348944128, 142096355328, 141838714752, 141576022400, 141308278272, 141035482368, 140757634688, 140474735232,
  140186784000, 139893780992, 139595726208, 139292619648, 138984461312, 138671251200, 138352989312, 138029675648, 137701310208, 137367892992,
  137029424000, 136685903232, 136337330688, 135983706368, 135625030272, 135261302400, 134892522752, 134518691328, 134139808128, 133755873152,
  133366886400, 132972847872, 132573757568, 132169615488, 131760421632, 131346176000, 130926878592, 130502529408, 130073128448, 129638675712,
  129199171200, 128754614912, 128305006848, 127850347008, 127390635392, 126925872000, 126456056832, 125981189888, 125501271168, 125016300672,
  124526278400, 124031204352, 123531078528, 123025900928, 122515671552, 122000390400, 121480057472, 120954672768, 120424236288, 119888748032,
  119348208000, 118802616192, 118251972608, 117696277248, 117135530112, 116569731200, 115998880512, 115422978048, 114842023808, 114256017792,
  113664960000, 113068850432, 112467689088, 111861475968, 111250211072, 110633894400, 110012525952, 109386105728, 108754633728, 108118109952,
  107476534400, 106829907072, 106178227968, 105521497088, 104859714432, 104192880000, 103520993792, 102844055808, 102162066048, 101475024512,
  100782931200, 100085786112, 99383589248, 98676340608, 97964040192, 97246688000, 96524284032, 95796828288, 95064320768, 94326761472,
  93584150400, 92836487552, 92083772928, 91326006528, 90563188352, 89795318400, 89022396672, 88244423168, 87461397888, 86673320832,
  85880192000, 85082011392, 84278779008, 83470494848, 82657158912, 81838771200, 81015331712, 80186840448, 79353297408, 78514702592,
  77671056000, 76822357632, 75968607488, 75109805568, 74245951872, 73377046400, 72503089152, 71624080128, 70740019328, 69850906752,
  68956742400, 68057526272, 67153258368, 66243938688, 65329567232, 64410144000, 63485668992, 62556142208, 61621563648, 60681933312,
  59737251200, 58787517312, 57832731648, 56872894208, 55908004992, 54938064000, 53963071232, 52983026688, 51997930368, 51007782272,
  50012582400, 49012330752, 48007027328, 46996672128, 45981265152, 44960806400, 43935295872, 42904733568, 41869119488, 40828453632,
  39782736000, 38731966592, 37676145408, 36615272448, 35549347712, 34478371200, 33402342912, 32321262848, 31235131008, 30143947392,
  29047712000, 27946424832, 26840085888, 25728695168, 24612252672, 23490758400, 22364212352, 21232614528, 20095964928, 18954263552,
  17807510400, 16655705472, 15498848768, 14336940288, 13169980032, 11997968000, 10820904192, 9638788608, 8451621248, 7259402112,
  6062131200, 4859808512, 3652434048, 2440007808, 1222529792, 0]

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
[0, 175296341, 349872746, 523729208, 696865721, 869282281, 1040978885, 1211955531, 1382212219, 1551748949,
  1720565725, 1888662550, 2056039430, 2222696372, 2388633385, 2553850479, 2718347666, 2882124959, 3045182373, 3207519923,
  3369137628, 3530035506, 3690213578, 3849671866, 4008410393, 4166429183, 4323728263, 4480307659, 4636167400, 4791307515,
  4945728035, 5099428992, 5252410418, 5404672346, 5556214811, 5707037848, 5857141494, 6006525785, 6155190759, 6303136454,
  6450362908, 6596870161, 6742658251, 6887727219, 7032077104, 7175707946, 7318619785, 7460812661, 7602286614, 7743041683,
  7883077907, 8022395324, 8160993972, 8298873888, 8436035109, 8572477669, 8708201603, 8843206943, 8977493722, 9111061969,
  9243911712, 9376042978, 9507455792, 9638150176, 9768126150, 9897383731, 10025922935, 10153743774, 10280846257, 10407230391,
  10532896177, 10657843615, 10782072700, 10905583423, 11028375770, 11150449724, 11271805262, 11392442357, 11512360975, 11631561077,
  11750042619, 11867805550, 11984849812, 12101175340, 12216782061, 12331669896, 12445838757, 12559288546, 12672019158, 12784030476,
  12895322374, 13005894715, 13115747350, 13224880117, 13333292842, 13440985336, 13547957396, 13654208801, 13759739312, 13864548709,
  13968636791, 14072003373, 14174648286, 14276571378, 14377772512, 14478251572, 14578008453, 14677043064, 14775355329, 14872945186,
  14969812586, 15065957494, 15161379888, 15256079758, 15350057105, 15443311944, 15535844299, 15627654207, 15718741714, 15809106877,
  15898749763, 15987670447, 16075869014, 16163345558, 16250100182, 16336132994, 16421444113, 16506033663, 16589901776, 16673048590,
  16755474250, 16837178907, 16918162716, 16998425838, 17077968439, 17156790689, 17234892762, 17312274837, 17388937095, 17464879725,
  17540102930, 17614606912, 17688391877, 17761458030, 17833805577, 17905434724, 17976345677, 18046538642, 18116013828, 18184771443,
  18252811692, 18320134780, 18386740907, 18452630271, 18517803066, 18582259484, 18645999713, 18709023935, 18771332328, 18832925066,
  18893802317, 18953964243, 19013411000, 19072142738, 19130159603, 19187461734, 19244049263, 19299922311, 19355080993, 19409525412,
  19463255664, 19516271833, 19568573994, 19620162210, 19671036532, 19721197000, 19770643642, 19819376472, 19867395491, 19914700687,
  19961292034, 20007169490, 20052332997, 20096782480, 20140517848, 20183538992, 20225845785, 20267438082, 20308315716, 20348478501,
  20387926230, 20426658674, 20464675582, 20501976678, 20538561661, 20574430207, 20609581963, 20644016549, 20677733558, 20710732551,
  20743013061, 20774574587, 20805416595, 20835538516, 20864939744, 20893619634, 20921577502, 20948812621, 20975324219, 21001111480,
  21026173538, 21050509476, 21074118323, 21096999051, 21119150570, 21140571727, 21161261299, 21181217991, 21200440428, 21218927150,
  21236676607, 21253687147, 21269957009, 21285484312, 21300267039, 21314303020, 21327589911, 21340125157, 21351910882, 21362949253,
  21373242318, 21382791963, 21391600122, 21399668690, 21407000246, 21413596008, 21419457803, 21424587420, 21428986611, 21432657091,
  21435600537, 21437818590, 21439312852, 21440084842, 21440136089, 21439468083, 21438082276, 21435980083, 21433162881, 21429631961,
  21425388624, 21420434132, 21414769709, 21408396541, 21401315725, 21393528369, 21385035542, 21375838275, 21365937557, 21355334339,
  21344029531, 21332024004, 21319318534, 21305913911, 21291810884, 21277010160, 21261512405, 21245318243, 21228428930, 21210846240,
  21192570538, 21173602259, 21153941680, 21133589032, 21112544621, 21090808588, 21068381028, 21045262722, 21021453664, 20996953804,
  20971763041, 20945881227, 20919308164, 20892043604, 20864087381, 20835439143, 20806098488, 20776064959, 20745338185, 20713917599,
  20681802579, 20648992591, 20615486896, 20581285141, 20546386615, 20510790394, 20474495492, 20437500860, 20399805384, 20361408044,
  20322307589, 20282502700, 20241991986, 20200773983, 20158847326, 20116210399, 20072861506, 20028798872, 19984020901, 19938525787,
  19892311233, 19845375273, 19797715751, 19749330244, 19700216546, 19650372004, 19599794259, 19548480398, 19496427693, 19443633215,
  19390093899, 19335806579, 19280767929, 19224974450, 19168422527, 19111108390, 19053028109, 18994177603, 18934552572, 18874148720,
  18812961357, 18750985585, 18688216285, 18624648103, 18560275433, 18495092404, 18429092857, 18362270331, 18294618034, 18226128908,
  18156795396, 18086609525, 18015562866, 17943646491, 17870850920, 17797166064, 17722581154, 17647084693, 17570664263, 17493306458,
  17414996727, 17335719173, 17255456310, 17174188697, 17091894490, 17008548778, 16924121865, 16839219303, 16753849016, 16667997623,
  16581646141, 16494802511, 16407463853, 16319720861, 16231399236, 16142579263, 16053257931, 15963432186, 15873098934, 15782255036,
  15690897311, 15599022532, 15506621525, 15413696876, 15320245218, 15226263133, 15131747155, 15036693763, 14941093196, 14844948025,
  14748254570, 14651009105, 14553207822, 14454840399, 14355909395, 14256410846, 14156340696, 14055694837, 13954469094, 13852659223,
  13750260909, 13647262837, 13543667480, 13439470300, 13334666679, 13229251916, 13123221230, 13016657527, 12909629185, 12801954865,
  12693644180, 12584676851, 12475047378, 12364765548, 12253810273, 12142175759, 12029951123, 11917035173, 11803421728, 11689104512,
  11574077088, 11458332900, 11341865270, 11224684496, 11106766416, 10988103908, 10868689656, 10748534214, 10627611903, 10505914932,
  10383454010, 10260202199, 10136208692, 10011426630, 9885827757, 9759403068, 9632143286, 9504038914, 9375101062, 9245298818,
  9114621902, 8983059772, 8850601549, 8717258543, 8582996741, 8447804287, 8311668992, 8174612598, 8036605954, 7897583678,
  7757586319, 7616587403, 7474549816, 7331499418, 7187376048, 7042215130, 6895942268, 6748578664, 6600095526, 6450472031,
  6299692270, 6147731969, 5994565650, 5840174417, 5684534635, 5527621804, 5369412200, 5209873513, 5049001705, 4886741446,
  4723060907, 4557926530, 4391302581, 4223150865, 4053431602, 3882101238, 3709114347, 3534421590, 3357981520, 3179722275,
  2999582055, 2817493832, 2633384085, 2447172124, 2258769523, 2068077721, 1874991158, 1679378739, 1481099500, 1279991337,
  1075864666, 868496965, 657616574, 442891714, 223901920, 0]

private def eVec130 : List Nat :=
[0, 9748049, 19459045, 29132691, 38768693, 48366758, 57926600, 67447931, 76930470, 86373936,
  95778053, 105142547, 114467147, 123751585, 132995595, 142198916, 151361288, 160482455, 169562164, 178600163,
  187596205, 196550045, 205461442, 214330157, 223155953, 231938597, 240677859, 249373512, 258025330, 266633093,
  275196580, 283715578, 292189871, 300619250, 309003507, 317342438, 325635840, 333883515, 342085266, 350240900,
  358350226, 366413057, 374429206, 382398491, 390320734, 398195756, 406023384, 413803446, 421535773, 429220199,
  436856561, 444444698, 451984451, 459475666, 466918189, 474311870, 481656562, 488952119, 496198400, 503395264,
  510542574, 517640195, 524687996, 531685846, 538633619, 545531190, 552378436, 559175239, 565921481, 572617047,
  579261826, 585855706, 592398582, 598890347, 605330900, 611720139, 618057968, 624344291, 630579014, 636762046,
  642893300, 648972688, 655000128, 660975536, 666898834, 672769945, 678588793, 684355306, 690069413, 695731046,
  701340139, 706896627, 712400448, 717851544, 723249856, 728595328, 733887908, 739127543, 744314184, 749447787,
  754528309, 759555712, 764529963, 769451030, 774318888, 779133512, 783894883, 788602985, 793257804, 797859332,
  802407562, 806902490, 811344118, 815732448, 820067487, 824349244, 828577732, 832752966, 836874965, 840943749,
  844959344, 848921776, 852831074, 856687270, 860490400, 864240501, 867937614, 871581780, 875173045, 878711456,
  882197063, 885629920, 889010079, 892337598, 895612537, 898834956, 902004919, 905122492, 908187742, 911200740,
  914161556, 917070265, 919926942, 922731666, 925484516, 928185572, 930834919, 933432641, 935978825, 938473560,
  940916936, 943309044, 945649978, 947939833, 950178705, 952366693, 954503897, 956590417, 958626357, 960611819,
  962546910, 964431736, 966266406, 968051028, 969785713, 971470574, 973105724, 974691276, 976227347, 977714053,
  979151513, 980539844, 981879167, 983169604, 984411276, 985604306, 986748820, 987844940, 988892795, 989892511,
  990844215, 991748037, 992604106, 993412552, 994173508, 994887104, 995553474, 996172752, 996745071, 997270568,
  997749377, 998181635, 998567479, 998907048, 999200479, 999447911, 999649484, 999805339, 999915615, 999980455,
  1000000000, 999974392, 999903774, 999788290, 999628082, 999423296, 999174076, 998880567, 998542913, 998161262,
  997735760, 997266552, 996753785, 996197607, 995598166, 994955609, 994270083, 993541739, 992770723, 991957186,
  991101275, 990203141, 989262933, 988280801, 987256894, 986191363, 985084358, 983936029, 982746694, 981516669,
  980246267, 978935798, 977585570, 976195890, 974767060, 973299382, 971793155, 970248675, 968666237, 967046132,
  965388651, 963694080, 961962705, 960194810, 958390674, 956550578, 954674797, 952763606, 950817277, 948836081,
  946820286, 944770158, 942685961, 940567957, 938416407, 936231567, 934013696, 931763045, 929479868, 927164415,
  924816934, 922437672, 920026872, 917584778, 915111630, 912607668, 910073127, 907508244, 904913252, 902288382,
  899633864, 896949926, 894236795, 891494696, 888723850, 885924479, 883096803, 880241039, 877357404, 874446111,
  871507373, 868541402, 865548408, 862528597, 859482176, 856409351, 853310323, 850185295, 847034466, 843858036,
  840656200, 837429155, 834177095, 830900211, 827598694, 824272735, 820922522, 817548239, 814150074, 810728210,
  807282828, 803814110, 800322236, 796807383, 793269728, 789709447, 786126714, 782521701, 778894580, 775245521,
  771574692, 767882261, 764168395, 760433257, 756677013, 752899823, 749101850, 745283252, 741444190, 737584820,
  733705298, 729805779, 725886418, 721947366, 717988776, 714010797, 710013579, 705997270, 701962016, 697907964,
  693835258, 689744041, 685634456, 681506644, 677360745, 673196899, 669015243, 664815914, 660599050, 656364783,
  652113249, 647844579, 643558907, 639256362, 634937074, 630601173, 626248786, 621880039, 617495059, 613093971,
  608676898, 604243964, 599795289, 595330997, 590851206, 586356036, 581845605, 577335174, 572824743, 568314312,
  563803881, 559293450, 554783019, 550272588, 545762157, 541251726, 536741295, 532230864, 527720433, 523210002,
  518699571, 514189140, 509678709, 505168278, 500657847, 496147416, 491636985, 487126554, 482616123, 478105692,
  473595261, 469084830, 464574399, 460063968, 455553537, 451043106, 446532675, 442022244, 437511813, 433001382,
  428490951, 423980520, 419470089, 414959658, 410449227, 405938796, 401428365, 396917934, 392407503, 387897072,
  383386641, 378876210, 374365779, 369855348, 365344917, 360834486, 356324055, 351813624, 347303193, 342792762,
  338282331, 333771900, 329261469, 324751038, 320240607, 315730176, 311219745, 306709314, 302198883, 297688452,
  293178021, 288667590, 284157159, 279646728, 275136297, 270625866, 266115435, 261605004, 257094573, 252584142,
  248073711, 243563280, 239052849, 234542418, 230031987, 225521556, 221011125, 216500694, 211990263, 207479832,
  202969401, 198458970, 193948539, 189438108, 184927677, 180417246, 175906815, 171396384, 166885953, 162375522,
  157865091, 153354660, 148844229, 144333798, 139823367, 135312936, 130802505, 126292074, 121781643, 117271212,
  112760781, 108250350, 103739919, 99229488, 94719057, 90208626, 85698195, 81187764, 76677333, 72166902,
  67656471, 63146040, 58635609, 54125178, 49614747, 45104316, 40593885, 36083454, 31573023, 27062592,
  22552160, 18041728, 13531296, 9020864, 4510432, 0]

private def u130 : List Nat :=
[0, 175296342, 349872747, 523729209, 696865722, 869282282, 1040978886, 1211955532, 1382212220, 1551748950,
  1720565726, 1888662551, 2056039431, 2222696373, 2388633386, 2553850480, 2718347667, 2882124960, 3045182374, 3207519924,
  3369137629, 3530035507, 3690213579, 3849671867, 4008410394, 4166429184, 4323728264, 4480307660, 4636167401, 4791307516,
  4945728036, 5099428993, 5252410419, 5404672347, 5556214812, 5707037849, 5857141495, 6006525786, 6155190760, 6303136455,
  6450362909, 6596870162, 6742658252, 6887727220, 7032077105, 7175707947, 7318619786, 7460812662, 7602286615, 7743041684,
  7883077908, 8022395325, 8160993973, 8298873889, 8436035110, 8572477670, 8708201604, 8843206944, 8977493723, 9111061970,
  9243911713, 9376042979, 9507455793, 9638150177, 9768126151, 9897383732, 10025922936, 10153743775, 10280846258, 10407230392,
  10532896178, 10657843616, 10782072701, 10905583424, 11028375771, 11150449725, 11271805263, 11392442358, 11512360976, 11631561078,
  11750042620, 11867805551, 11984849813, 12101175341, 12216782062, 12331669897, 12445838758, 12559288547, 12672019159, 12784030477,
  12895322375, 13005894716, 13115747351, 13224880118, 13333292843, 13440985337, 13547957397, 13654208802, 13759739313, 13864548710,
  13968636792, 14072003374, 14174648287, 14276571379, 14377772513, 14478251573, 14578008454, 14677043065, 14775355330, 14872945187,
  14969812587, 15065957495, 15161379889, 15256079759, 15350057106, 15443311945, 15535844300, 15627654208, 15718741715, 15809106878,
  15898749764, 15987670448, 16075869015, 16163345559, 16250100183, 16336132995, 16421444114, 16506033664, 16589901777, 16673048591,
  16755474251, 16837178908, 16918162717, 16998425839, 17077968440, 17156790690, 17234892763, 17312274838, 17388937096, 17464879726,
  17540102931, 17614606913, 17688391878, 17761458031, 17833805578, 17905434725, 17976345678, 18046538643, 18116013829, 18184771444,
  18252811693, 18320134781, 18386740908, 18452630272, 18517803067, 18582259485, 18645999714, 18709023936, 18771332329, 18832925067,
  18893802318, 18953964244, 19013411001, 19072142739, 19130159604, 19187461735, 19244049264, 19299922312, 19355080994, 19409525413,
  19463255665, 19516271834, 19568573995, 19620162211, 19671036533, 19721197001, 19770643643, 19819376473, 19867395492, 19914700688,
  19961292035, 20007169491, 20052332998, 20096782481, 20140517849, 20183538993, 20225845786, 20267438083, 20308315717, 20348478502,
  20387926231, 20426658675, 20464675583, 20501976679, 20538561662, 20574430208, 20609581964, 20644016550, 20677733559, 20710732552,
  20743013062, 20774574588, 20805416596, 20835538517, 20864939745, 20893619635, 20921577503, 20948812622, 20975324220, 21001111481,
  21026173539, 21050509477, 21074118324, 21096999052, 21119150571, 21140571728, 21161261300, 21181217992, 21200440429, 21218927151,
  21236676608, 21253687148, 21269957010, 21285484313, 21300267040, 21314303021, 21327589912, 21340125158, 21351910883, 21362949254,
  21373242319, 21382791964, 21391600123, 21399668691, 21407000247, 21413596009, 21419457804, 21424587421, 21428986612, 21432657092,
  21435600538, 21437818591, 21439312853, 21440084843, 21440136090, 21439468084, 21438082277, 21435980084, 21433162882, 21429631962,
  21425388625, 21420434133, 21414769710, 21408396542, 21401315726, 21393528370, 21385035543, 21375838276, 21365937558, 21355334340,
  21344029532, 21332024005, 21319318535, 21305913912, 21291810885, 21277010161, 21261512406, 21245318244, 21228428931, 21210846241,
  21192570539, 21173602260, 21153941681, 21133589033, 21112544622, 21090808589, 21068381029, 21045262723, 21021453665, 20996953805,
  20971763042, 20945881228, 20919308165, 20892043605, 20864087382, 20835439144, 20806098489, 20776064960, 20745338186, 20713917600,
  20681802580, 20648992592, 20615486897, 20581285142, 20546386616, 20510790395, 20474495493, 20437500861, 20399805385, 20361408045,
  20322307590, 20282502701, 20241991987, 20200773984, 20158847327, 20116210400, 20072861507, 20028798873, 19984020902, 19938525788,
  19892311234, 19845375274, 19797715752, 19749330245, 19700216547, 19650372005, 19599794260, 19548480399, 19496427694, 19443633216,
  19390093900, 19335806580, 19280767930, 19224974451, 19168422528, 19111108391, 19053028110, 18994177604, 18934552573, 18874148721,
  18812961358, 18750985586, 18688216286, 18624648104, 18560275434, 18495092405, 18429092858, 18362270332, 18294618035, 18226128909,
  18156795397, 18086609526, 18015562867, 17943646492, 17870850921, 17797166065, 17722581155, 17647084694, 17570664264, 17493306459,
  17414996728, 17335719174, 17255456311, 17174188698, 17091894491, 17008548779, 16924121866, 16839219304, 16753849017, 16667997624,
  16581646142, 16494802512, 16407463854, 16319720862, 16231399237, 16142579264, 16053257932, 15963432187, 15873098935, 15782255037,
  15690897312, 15599022533, 15506621526, 15413696877, 15320245219, 15226263134, 15131747156, 15036693764, 14941093197, 14844948026,
  14748254571, 14651009106, 14553207823, 14454840400, 14355909396, 14256410847, 14156340697, 14055694838, 13954469095, 13852659224,
  13750260910, 13647262838, 13543667481, 13439470301, 13334666680, 13229251917, 13123221231, 13016657528, 12909629186, 12801954866,
  12693644181, 12584676852, 12475047379, 12364765549, 12253810274, 12142175760, 12029951124, 11917035174, 11803421729, 11689104513,
  11574077089, 11458332901, 11341865271, 11224684497, 11106766417, 10988103909, 10868689657, 10748534215, 10627611904, 10505914933,
  10383454011, 10260202200, 10136208693, 10011426631, 9885827758, 9759403069, 9632143287, 9504038915, 9375101063, 9245298819,
  9114621903, 8983059773, 8850601550, 8717258544, 8582996742, 8447804288, 8311668993, 8174612599, 8036605955, 7897583679,
  7757586320, 7616587404, 7474549817, 7331499419, 7187376049, 7042215131, 6895942269, 6748578665, 6600095527, 6450472032,
  6299692271, 6147731970, 5994565651, 5840174418, 5684534636, 5527621805, 5369412201, 5209873514, 5049001706, 4886741447,
  4723060908, 4557926531, 4391302582, 4223150866, 4053431603, 3882101239, 3709114348, 3534421591, 3357981521, 3179722276,
  2999582056, 2817493833, 2633384086, 2447172125, 2258769524, 2068077722, 1874991159, 1679378740, 1481099501, 1279991338,
  1075864667, 868496966, 657616575, 442891715, 223901921, 0]

private def c171_out : List Nat :=
[0, 147516815, 294426848, 440730098, 586426571, 731516277, 875999231, 1019875455, 1163144974, 1305807819,
  1447864025, 1589313632, 1730156683, 1870393226, 2010023313, 2149047001, 2287464349, 2425275422, 2562480286, 2699079013,
  2835071677, 2970458355, 3105239127, 3239414078, 3372983295, 3505946865, 3638304880, 3770057433, 3901204619, 4031746536,
  4161683283, 4291014962, 4419741676, 4547863530, 4675380629, 4802293081, 4928600994, 5054304478, 5179403642, 5303898598,
  5427789457, 5551076331, 5673759332, 5795838572, 5917314164, 6038186219, 6158454850, 6278120168, 6397182284, 6515641309,
  6633497352, 6750750522, 6867400926, 6983448670, 7098893859, 7213736596, 7327976982, 7441615120, 7554651116, 7667085074,
  7778917095, 7890147276, 8000775713, 8110802497, 8220227716, 8329051455, 8437273798, 8544894825, 8651914612, 8758333230,
  8864150746, 8969367221, 9073982713, 9177997274, 9281410951, 9384223786, 9486435815, 9588047069, 9689057573, 9789467345,
  9889276398, 9988484737, 10087092364, 10185099274, 10282505453, 10379310882, 10475515532, 10571119367, 10666122344, 10760524410,
  10854325504, 10947525556, 11040124487, 11132122209, 11223518624, 11314313623, 11404507088, 11494098891, 11583088893, 11671476943,
  11759262878, 11846446525, 11933027697, 12019006194, 12104381805, 12189154304, 12273323451, 12356888992, 12439850659, 12522208168,
  12603961220, 12685109499, 12765652673, 12845590391, 12924922286, 13003647972, 13081767042, 13159279071, 13236183614, 13312480203,
  13388168349, 13463247539, 13537717236, 13611576878, 13684825877, 13757463616, 13829489451, 13900902708, 13971702681, 14041888632,
  14111459787, 14180415336, 14248754430, 14316476180, 14383579652, 14450063866, 14515927793, 14581170351, 14645790399, 14709786735,
  14773158089, 14835903115, 14898020384, 14959508373, 15020365453, 15080589863, 15140183045, 15199146423, 15257481401, 15315189727,
  15372273296, 15428733441, 15484571477, 15539788674, 15594386310, 15648365644, 15701727918, 15754474354, 15806606131, 15858124435,
  15909030433, 15959325275, 16009010092, 16058085969, 16106553948, 16154415104, 16201670549, 16248321267, 16294368196, 16339812366,
  16384654760, 16428896371, 16472538312, 16515581482, 16558026730, 16599874918, 16641126943, 16681783628, 16721845777, 16761314173,
  16800189581, 16838472746, 16876164425, 16913265355, 16949776223, 16985697697, 17021030456, 17055775159, 17089932507, 17123503121,
  17156487504, 17188886205, 17220699753, 17251929202, 17282574582, 17312636393, 17342115113, 17371011201, 17399325093, 17427057206,
  17454207935, 17480777654, 17506766681, 17532175347, 17557003963, 17581252816, 17604922172, 17628012275, 17650523310, 17672455477,
  17693808952, 17714583888, 17734780416, 17754398606, 17773438541, 17791900281, 17809783862, 17827089296, 17843816571, 17859965649,
  17875536467, 17890528897, 17904942826, 17918778115, 17932034598, 17944712084, 17956810354, 17968329675, 17979270712, 17989633068,
  17999416401, 18008620255, 18017244144, 18025287641, 18032750199, 18039631240, 18045930710, 18051647965, 18056782327, 18061333086,
  18065299498, 18068680786, 18071476137, 18073684804, 18075305903, 18076338512, 18076781674, 18076634497, 18075895946, 18074564945,
  18072640487, 18070121413, 18067006860, 18063295694, 18058986624, 18054078313, 18048569377, 18042458386, 18035743982, 18028424634,
  18020498760, 18011964726, 18002820844, 17993065500, 17982696893, 17971713162, 17960112385, 17947892780, 17935052402, 17921588938,
  17907500323, 17892784351, 17877438610, 17861460855, 17844848501, 17827599185, 17809710124, 17791178673, 17772002036, 17752177310,
  17731701516, 17710571551, 17688784180, 17666336077, 17643223797, 17619443771, 17594992312, 17569865565, 17544059674, 17517570482,
  17490393670, 17462524746, 17433959037, 17404691672, 17374717577, 17344031450, 17312627756, 17280500701, 17247644284, 17214052117,
  17179717487, 17144633327, 17108792181, 17072186162, 17034806912, 16996645543, 16957692598, 16917937908, 16877370535, 16835978652,
  16793749386, 16750668631, 16706720762, 16661888283, 16616151300, 16569485875, 16522434381, 16474995086, 16427166250, 16379007712,
  16330546717, 16281688845, 16232432293, 16182770972, 16132707308, 16082239441, 16031365490, 15980083555, 15928387329, 15876279263,
  15823757397, 15770819748, 15717464315, 15663684553, 15609473831, 15554839193, 15499787765, 15444298935, 15388365845, 15332005043,
  15275209636, 15217982164, 15160344317, 15102260319, 15043723026, 14984734929, 14925303457, 14865416404, 14805071340, 14744265796,
  14682997295, 14621263318, 14559066418, 14496404047, 14433268451, 14369656974, 14305572204, 14241011452, 14175982639, 14110472382,
  14044461694, 13977958515, 13910959961, 13843556724, 13775574501, 13707093575, 13638110932, 13568623515, 13498628227, 13428121926,
  13357101427, 13285563500, 13213498968, 13140910414, 13067794467, 12994147706, 12919966661, 12845247808, 12769981382, 12694169951,
  12617809830, 12540897290, 12463428519, 12385393190, 12306793859, 12227626557, 12147887225, 12067571750, 11986675952, 11905195584,
  11823126324, 11740456854, 11657189642, 11573320145, 11488843739, 11403755719, 11318051299, 11231813379, 11145110332, 11057760813,
  10969774429, 10881130896, 10791824707, 10701865643, 10611232610, 10519919808, 10428016347, 10335421028, 10242127663, 10148129969,
  10053421501, 9957995695, 9861845867, 9764982306, 9667380842, 9569034345, 9469935490, 9370094823, 9269486654, 9168103184,
  9065955112, 8963015490, 8859333500, 8754862273, 8649573542, 8543458291, 8436507230, 8328710851, 8220080251, 8110584505,
  8000213319, 7888956139, 7776802069, 7663762406, 7549803120, 7434912339, 7319077858, 7202321401, 7084613799, 6965889651,
  6846189485, 6725486807, 6603744482, 6480988345, 6357158213, 6232289485, 6106307739, 5979234149, 5851039894, 5721704121,
  5591210888, 5459535887, 5326653605, 5192545106, 5057186715, 4920553889, 4782622858, 4643361261, 4502765009, 4360778714,
  4217370486, 4072506701, 3926151553, 3778266770, 3628812487, 3477745056, 3325018949, 3170584714, 3014400779, 2856395141,
  2696505842, 2534665675, 2370800914, 2204830633, 2036666131, 1866208522, 1693351854, 1517964555, 1339905064, 1159010510,
  975090285, 787920435, 597227152, 402675075, 203836576, 0]

private def c172_m0 : List Nat :=
[0, 144949254, 289304478, 433065724, 576233049, 718806513, 860786180, 1002172118, 1142964400, 1283163100,
  1422768298, 1561780075, 1700198517, 1838023712, 1975255752, 2111894731, 2247940746, 2383393897, 2518254286, 2652522018,
  2786197198, 2919279939, 3051770350, 3183668544, 3314974635, 3445688740, 3575810975, 3705341459, 3834280312, 3962627655,
  4090383610, 4217548300, 4344121848, 4470104378, 4595496014, 4720296882, 4844507106, 4968126812, 5091156124, 5213595167,
  5335444066, 5456702945, 5577371926, 5697451133, 5816940687, 5935840709, 6054151319, 6171872635, 6289004774, 6405547852,
  6521501983, 6636867278, 6751643848, 6865831801, 6979431243, 7092442280, 7204865022, 7316699574, 7427946041, 7538604521,
  7648675111, 7758157904, 7867052989, 7975360450, 8083080371, 8190212831, 8296757904, 8402715660, 8508086164, 8612869475,
  8717065648, 8820674731, 8923696768, 9026131797, 9127979850, 9229240953, 9329915125, 9430002380, 9529502724, 9628416158,
  9726742676, 9824482266, 9921634909, 10018200577, 10114179234, 10209570836, 10304375331, 10398592659, 10492222750, 10585265525,
  10677720896, 10769588765, 10860869024, 10951561555, 11041666230, 11131182910, 11220111445, 11308451674, 11396203424, 11483366510,
  11569940733, 11655925883, 11741321736, 11826128055, 11910344588, 11993971069, 12077007218, 12159452738, 12241307318, 12322570629,
  12403242327, 12483322048, 12562809413, 12641704021, 12720005454, 12797713274, 12874827022, 12951346218, 13027270359, 13102598920,
  13177331351, 13251467076, 13325005494, 13397945976, 13470287865, 13542030474, 13613173085, 13683714946, 13753655272, 13822993240,
  13891727990, 13959858620, 14027384186, 14094303696, 14160616110, 14226320335, 14291415221, 14355899556, 14419772061, 14483031381,
  14545676080, 14607704628, 14669115389, 14729906598, 14790079622, 14849635811, 14908576496, 14966902992, 15024616952, 15081720179,
  15138213916, 15194099389, 15249377781, 15304050283, 15358118067, 15411582288, 15464444083, 15516704545, 15568364777, 15619425862,
  15669888867, 15719754839, 15769024783, 15817699659, 15865780461, 15913268220, 15960163841, 16006468184, 16052182200, 16097306794,
  16141842882, 16185791498, 16229153465, 16271929557, 16314120560, 16355727298, 16396750519, 16437190953, 16477049311, 16516326285,
  16555022549, 16593138789, 16630675670, 16667633809, 16704013804, 16739816265, 16775041782, 16809690988, 16843764435, 16877262561,
  16910185847, 16942534755, 16974310272, 17005512366, 17036141470, 17066197999, 17095682348, 17124594890, 17152935979, 17180705947,
  17207905107, 17234533716, 17260592044, 17286080341, 17310998834, 17335347731, 17359127216, 17382337415, 17404978471, 17427050502,
  17448553604, 17469487851, 17489853257, 17509649850, 17528877635, 17547536593, 17565626681, 17583147833, 17600099958, 17616482941,
  17632296601, 17647540772, 17662215264, 17676319861, 17689854320, 17702818372, 17715212231, 17727036509, 17738290758, 17748974590,
  17759087501, 17768628957, 17777598485, 17785995491, 17793819352, 17801069967, 17807746645, 17813848665, 17819375273, 17824325683,
  17828699073, 17832494589, 17835711441, 17838348703, 17840405414, 17841880574, 17842773252, 17843082372, 17842806819, 17841945547,
  17840497360, 17838461353, 17835836356, 17832621040, 17828814032, 17824413912, 17819419215, 17813828547, 17807640343, 17800852987,
  17793464811, 17785474095, 17776879192, 17767678269, 17757869433, 17747450732, 17736420352, 17724776318, 17712516289, 17699638171,
  17686139729, 17672018526, 17657272287, 17641898403, 17625894484, 17609257723, 17591985450, 17574074845, 17555522983, 17536326862,
  17516483357, 17495989213, 17474841084, 17453035505, 17430568889, 17407437532, 17383637562, 17359165107, 17334015995, 17308185894,
  17281670300, 17254464527, 17226563695, 17197962720, 17168656294, 17138638875, 17107904666, 17076447661, 17044261472, 17011339386,
  16977674340, 16943258882, 16908085133, 16872144745, 16835428844, 16797927990, 16759632034, 16720530062, 16680610278, 16639859846,
  16598264701, 16555809270, 16512476119, 16468245430, 16423093364, 16377556933, 16331634432, 16285324130, 16238624287, 16191594742,
  16144262741, 16096533863, 16048406305, 15999873978, 15950939307, 15901600433, 15851855476, 15801702535, 15751135303, 15700156231,
  15648763358, 15596954703, 15544728264, 15492077495, 15438995767, 15385490122, 15331567687, 15277207851, 15222403755, 15167171946,
  15111505533, 15055407055, 14998898202, 14941943197, 14884534897, 14826675794, 14768373315, 14709615255, 14650399185, 14590722635,
  14530583128, 14469978144, 14408910238, 14347376861, 14285370259, 14222887776, 14159931999, 14096500241, 14032600421, 13968219158,
  13903337464, 13837963279, 13772093718, 13705819475, 13638966246, 13571614314, 13503760665, 13435402242, 13366535947, 13297158640,
  13227267135, 13156858202, 13085922664, 13014463104, 12942476151, 12869958384, 12796906333, 12723316474, 12649179042, 12574496605,
  12499265478, 12423481932, 12347142154, 12270235819, 12192765482, 12114727174, 12036116836, 11956930355, 11877163551, 11796812176,
  11715871910, 11634331434, 11552193216, 11469452713, 11386105301, 11302146275, 11217570848, 11132461922, 11046887868, 10960667343,
  10873809953, 10786295414, 10698118219, 10609288149, 10519784110, 10429600302, 10338825835, 10247359509, 10155195138, 10062326437,
  9968746962, 9874450150, 9779429316, 9683694749, 9587222279, 9490004776, 9392034915, 9293323241, 9193844066, 9093589590,
  8992570512, 8890759884, 8788206888, 8684864655, 8580704918, 8475718661, 8369896594, 8263229208, 8155727601, 8047360849,
  7938118657, 7827990470, 7716965394, 7605054725, 7492224433, 7378462646, 7263757159, 7148129695, 7031551087, 6913955933,
  6795384761, 6675811077, 6555197745, 6433570602, 6310869464, 6187129730, 6062276978, 5936332382, 5809267121, 5681060342,
  5551696103, 5421150096, 5289396807, 5156417302, 5022187905, 4886684073, 4749882035, 4611749432, 4472282174, 4331424873,
  4189145639, 4045410848, 3900184694, 3753428905, 3605103616, 3455165179, 3303568066, 3150262825, 2995207884, 2838331239,
  2679570934, 2518859761, 2356123994, 2191282707, 2024247199, 1854918584, 1683190910, 1508932605, 1332002108, 1152236548,
  969445317, 783404461, 593840171, 400417088, 202707582, 0]

private def c172_out : List Nat :=
[0, 144948910, 289303792, 433064698, 576231684, 718804811, 860784143, 1002169748, 1142961698, 1283160069,
  1422764939, 1561776390, 1700194508, 1838019381, 1975251101, 2111889761, 2247935459, 2383388295, 2518248371, 2652515792,
  2786190663, 2919273096, 3051763202, 3183661093, 3314966883, 3445680688, 3575802625, 3705332813, 3834271372, 3962618423,
  4090374088, 4217538489, 4344111750, 4470093995, 4595485349, 4720285936, 4844495882, 4968115311, 5091144348, 5213583118,
  5335431746, 5456690356, 5577359070, 5697438012, 5816927303, 5935827064, 6054137415, 6171858474, 6288990358, 6405533183,
  6521487063, 6636852109, 6751628432, 6865816140, 6979415338, 7092426133, 7204848635, 7316682950, 7427929181, 7538587428,
  7648657787, 7758140351, 7867035208, 7975342444, 8083062141, 8190194379, 8296739233, 8402696772, 8508067060, 8612850157,
  8717046118, 8820654991, 8923676820, 9026111643, 9127959492, 9229220393, 9329894365, 9429981422, 9529481570, 9628394810,
  9726721136, 9824460536, 9921612991, 10018178472, 10114156945, 10209548365, 10304352680, 10398569830, 10492199745, 10585242346,
  10677697544, 10769565242, 10860845332, 10951537697, 11041642207, 11131158724, 11220087099, 11308427170, 11396178763, 11483341694,
  11569915764, 11655900763, 11741296467, 11826102639, 11910319027, 11993945365, 12076981373, 12159426754, 12241281197, 12322544373,
  12403215938, 12483295528, 12562782763, 12641677244, 12719978552, 12797686248, 12874799874, 12951318950, 13027242974, 13102571419,
  13177303736, 13251439349, 13324977657, 13397918031, 13470259814, 13542002318, 13613144826, 13683686586, 13753626813, 13822964684,
  13891699339, 13959829876, 14027355350, 14094274771, 14160587098, 14226291238, 14291386041, 14355870294, 14419742719, 14483001961,
  14545646583, 14607675056, 14669085744, 14729876882, 14790049837, 14849605959, 14908546579, 14966873011, 15024586909, 15081690076,
  15138183755, 15194069172, 15249347510, 15304019959, 15358087691, 15411551862, 15464413609, 15516674025, 15568334212, 15619395254,
  15669858218, 15719724151, 15768994057, 15817668896, 15865749664, 15913237390, 15960132980, 16006437294, 16052151282, 16097275850,
  16141811913, 16185760506, 16229122451, 16271898523, 16314089508, 16355696229, 16396719435, 16437159855, 16477018200, 16516295163,
  16554991418, 16593107649, 16630644523, 16667602656, 16703982647, 16739785105, 16775010621, 16809659828, 16843733277, 16877231406,
  16910154697, 16942503611, 16974279136, 17005481238, 17036110353, 17066166894, 17095651256, 17124563812, 17152904916, 17180674901,
  17207874079, 17234502708, 17260561057, 17286049376, 17310967893, 17335316814, 17359096325, 17382306552, 17404947636, 17427019696,
  17448522829, 17469457109, 17489822549, 17509619177, 17528846998, 17547505993, 17565596120, 17583117312, 17600069478, 17616452503,
  17632266206, 17647510422, 17662184960, 17676289604, 17689824111, 17702788212, 17715182122, 17727006451, 17738260753, 17748944639,
  17759057604, 17768599116, 17777568700, 17785965764, 17793789684, 17801040359, 17807717098, 17813819180, 17819345852, 17824296326,
  17828669781, 17832465363, 17835682283, 17838319614, 17840376394, 17841851625, 17842744374, 17843053567, 17842778088, 17841916891,
  17840468779, 17838432849, 17835807930, 17832592693, 17828785764, 17824385725, 17819391109, 17813800523, 17807612402, 17800825130,
  17793437039, 17785446409, 17776851593, 17767650758, 17757842011, 17747423400, 17736393110, 17724749168, 17712489231, 17699611206,
  17686112859, 17671991751, 17657245608, 17641871821, 17625868000, 17609231337, 17591959164, 17574048659, 17555496898, 17536300879,
  17516457477, 17495963437, 17474815412, 17453009938, 17430543428, 17407412177, 17383612315, 17359139968, 17333990966, 17308160975,
  17281645491, 17254439830, 17226539111, 17197938249, 17168631937, 17138614633, 17107880539, 17076423650, 17044237578, 17011315610,
  16977650682, 16943235343, 16908061714, 16872121447, 16835405667, 16797904935, 16759609102, 16720507254, 16680587594, 16639837286,
  16598242267, 16555786962, 16512453938, 16468223377, 16423071439, 16377535136, 16331612764, 16285302591, 16238602877, 16191573461,
  16144241588, 16096512838, 16048385408, 15999853209, 15950918667, 15901579922, 15851835093, 15801682280, 15751115176, 15700136232,
  15648743488, 15596934961, 15544708650, 15492058010, 15438976410, 15385470894, 15331548588, 15277188880, 15222384912, 15167153232,
  15111486947, 15055388597, 14998879872, 14941924996, 14884516825, 14826657850, 14768355500, 14709597569, 14650381627, 14590705205,
  14530565826, 14469960971, 14408893193, 14347359944, 14285353470, 14222871115, 14159915467, 14096483837, 14032584146, 13968203011,
  13903321445, 13837947388, 13772077956, 13705803841, 13638950740, 13571598936, 13503745415, 13435387120, 13366520954, 13297143775,
  13227252398, 13156843593, 13085908183, 13014448751, 12942461926, 12869944287, 12796892364, 12723302633, 12649165329, 12574483020,
  12499252021, 12423468603, 12347128954, 12270222747, 12192752538, 12114714358, 12036104148, 11956917795, 11877151119, 11796799873,
  11715859735, 11634319387, 11552181297, 11469440922, 11386093638, 11302134740, 11217559442, 11132450644, 11046876719, 10960656322,
  10873799060, 10786284649, 10698107582, 10609277640, 10519773729, 10429590049, 10338815710, 10247349513, 10155185270, 10062316698,
  9968737352, 9874440668, 9779419962, 9683685523, 9587213181, 9489995806, 9392026073, 9293314528, 9193835481, 9093581133,
  8992562183, 8890751683, 8788198815, 8684856710, 8580697101, 8475710972, 8369889033, 8263221776, 8155720298, 8047353674,
  7938111610, 7827983551, 7716958603, 7605048062, 7492217898, 7378456239, 7263750880, 7148123545, 7031545065, 6913950039,
  6795378995, 6675805439, 6555192236, 6433565221, 6310864211, 6187124605, 6062271981, 5936327513, 5809262380, 5681055729,
  5551691618, 5421145739, 5289392579, 5156413202, 5022183933, 4886680229, 4749878320, 4611745845, 4472278715, 4331421542,
  4189142436, 4045407773, 3900181747, 3753426086, 3605100925, 3455162616, 3303565631, 3150260518, 2995205705, 2838329189,
  2679569012, 2518857967, 2356122328, 2191281169, 2024245789, 1854917302, 1683189756, 1508931579, 1332001210, 1152235778,
  969444675, 783403947, 593839786, 400416831, 202707454, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 485 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 355 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 89806962 90503140 1000000 tailC_130_1024 355 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 221404041121 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    221404041121 * 696178 ^ 80 ≤ 1 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 485, (runPrimalTours 485 130 1024 80 (gsInitList180 485)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 485) (b := 130) (epsP := 1024) (s_sub_b := 355) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 89806962) (bp := 90503140) (p := 696178) (q := 1000000)
    (D := 1000000000) (A := 221404041121) (B := 1) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c171_all : runPrimalTours 485 171 44000 5 u130 = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 314) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 485 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 313) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 485 172 44000 10 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 313) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 485 172 44000 24 c171_out = c172_out := by
  have ha0 : runPrimalTours 485 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 485 172 44000 24 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 485 172 44000 t c171_out) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 485 172 44000 14 10 c171_out).trans
        ((congrArg (runPrimalTours 485 172 44000 10) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 485 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 485 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 144948909 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 485 W14_D_FIN W14_EPS_172 (runCone 485 w14OuterCone c172_out) = 144948909 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 144948909 D24 (751749 * 751749) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 485 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 485 485 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 485 485 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 485, (gsSchedUQ24_180 485 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 485 w14OuterStages = (runPrimalTours 485 172 W14_EPS_172 24 (runPrimalTours 485 171 W14_EPS_172 5 (runPrimalTours 485 130 W14_EPS_PRE 80 (gsInitList180 485)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 485 w14OuterStages = (runPrimalTours 485 172 44000 24 (runPrimalTours 485 171 44000 5 (runPrimalTours 485 130 1024 80 (gsInitList180 485)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 485, (runPrimalTours 485 171 44000 5 (runPrimalTours 485 130 1024 80 (gsInitList180 485))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 485 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 485) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 485) (le_refl 485)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 485) (le_refl 485)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 144948909 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 485 W14_D_FIN W14_EPS_172
            (runCone 485 w14OuterCone (gsSchedUQ24_180 485 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 485 W14_D_FIN W14_EPS_172 (runCone 485 w14OuterCone c172_out) := hmono_n
      _ = 144948909 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((144948909 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((751749 * 751749 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
