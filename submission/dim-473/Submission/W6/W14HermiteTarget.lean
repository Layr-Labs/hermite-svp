import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 473` Hermite Multiplier (`gamma = 676689 / 10000 = 67.668900`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 171x6 -> 172x21` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `141419364` (`gamma_exact = 67.668818 <= 67.668900`).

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
def W14_GAMMA_NUM : Nat := 676689
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 171 6 W14_EPS_172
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
[0, 1192219136, 2379386496, 3561502080, 4738565888, 5910577920, 7077538176, 8239446656, 9396303360, 10548108288,
  11694861440, 12836562816, 13973212416, 15104810240, 16231356288, 17352850560, 18469293056, 19580683776, 20687022720, 21788309888,
  22884545280, 23975728896, 25061860736, 26142940800, 27218969088, 28289945600, 29355870336, 30416743296, 31472564480, 32523333888,
  33569051520, 34609717376, 35645331456, 36675893760, 37701404288, 38721863040, 39737270016, 40747625216, 41752928640, 42753180288,
  43748380160, 44738528256, 45723624576, 46703669120, 47678661888, 48648602880, 49613492096, 50573329536, 51528115200, 52477849088,
  53422531200, 54362161536, 55296740096, 56226266880, 57150741888, 58070165120, 58984536576, 59893856256, 60798124160, 61697340288,
  62591504640, 63480617216, 64364678016, 65243687040, 66117644288, 66986549760, 67850403456, 68709205376, 69562955520, 70411653888,
  71255300480, 72093895296, 72927438336, 73755929600, 74579369088, 75397756800, 76211092736, 77019376896, 77822609280, 78620789888,
  79413918720, 80201995776, 80985021056, 81762994560, 82535916288, 83303786240, 84066604416, 84824370816, 85577085440, 86324748288,
  87067359360, 87804918656, 88537426176, 89264881920, 89987285888, 90704638080, 91416938496, 92124187136, 92826384000, 93523529088,
  94215622400, 94902663936, 95584653696, 96261591680, 96933477888, 97600312320, 98262094976, 98918825856, 99570504960, 100217132288,
  100858707840, 101495231616, 102126703616, 102753123840, 103374492288, 103990808960, 104602073856, 105208286976, 105809448320, 106405557888,
  106996615680, 107582621696, 108163575936, 108739478400, 109310329088, 109876128000, 110436875136, 110992570496, 111543214080, 112088805888,
  112629345920, 113164834176, 113695270656, 114220655360, 114740988288, 115256269440, 115766498816, 116271676416, 116771802240, 117266876288,
  117756898560, 118241869056, 118721787776, 119196654720, 119666469888, 120131233280, 120590944896, 121045604736, 121495212800, 121939769088,
  122379273600, 122813726336, 123243127296, 123667476480, 124086773888, 124501019520, 124910213376, 125314355456, 125713445760, 126107484288,
  126496471040, 126880406016, 127259289216, 127633120640, 128001900288, 128365628160, 128724304256, 129077928576, 129426501120, 129770021888,
  130108490880, 130441908096, 130770273536, 131093587200, 131411849088, 131725059200, 132033217536, 132336324096, 132634378880, 132927381888,
  133215333120, 133498232576, 133776080256, 134048876160, 134316620288, 134579312640, 134836953216, 135089542016, 135337079040, 135579564288,
  135816997760, 136049379456, 136276709376, 136498987520, 136716213888, 136928388480, 137135511296, 137337582336, 137534601600, 137726569088,
  137913484800, 138095348736, 138272160896, 138443921280, 138610629888, 138772286720, 138928891776, 139080445056, 139226946560, 139368396288,
  139504794240, 139636140416, 139762434816, 139883677440, 139999868288, 140111007360, 140217094656, 140318130176, 140414113920, 140505045888,
  140590926080, 140671754496, 140747531136, 140818256000, 140883929088, 140944550400, 141000119936, 141050637696, 141096103680, 141136517888,
  141171880320, 141202190976, 141227449856, 141247656960, 141262812288, 141272915840, 141277967616, 141277967616, 141272915840, 141262812288,
  141247656960, 141227449856, 141202190976, 141171880320, 141136517888, 141096103680, 141050637696, 141000119936, 140944550400, 140883929088,
  140818256000, 140747531136, 140671754496, 140590926080, 140505045888, 140414113920, 140318130176, 140217094656, 140111007360, 139999868288,
  139883677440, 139762434816, 139636140416, 139504794240, 139368396288, 139226946560, 139080445056, 138928891776, 138772286720, 138610629888,
  138443921280, 138272160896, 138095348736, 137913484800, 137726569088, 137534601600, 137337582336, 137135511296, 136928388480, 136716213888,
  136498987520, 136276709376, 136049379456, 135816997760, 135579564288, 135337079040, 135089542016, 134836953216, 134579312640, 134316620288,
  134048876160, 133776080256, 133498232576, 133215333120, 132927381888, 132634378880, 132336324096, 132033217536, 131725059200, 131411849088,
  131093587200, 130770273536, 130441908096, 130108490880, 129770021888, 129426501120, 129077928576, 128724304256, 128365628160, 128001900288,
  127633120640, 127259289216, 126880406016, 126496471040, 126107484288, 125713445760, 125314355456, 124910213376, 124501019520, 124086773888,
  123667476480, 123243127296, 122813726336, 122379273600, 121939769088, 121495212800, 121045604736, 120590944896, 120131233280, 119666469888,
  119196654720, 118721787776, 118241869056, 117756898560, 117266876288, 116771802240, 116271676416, 115766498816, 115256269440, 114740988288,
  114220655360, 113695270656, 113164834176, 112629345920, 112088805888, 111543214080, 110992570496, 110436875136, 109876128000, 109310329088,
  108739478400, 108163575936, 107582621696, 106996615680, 106405557888, 105809448320, 105208286976, 104602073856, 103990808960, 103374492288,
  102753123840, 102126703616, 101495231616, 100858707840, 100217132288, 99570504960, 98918825856, 98262094976, 97600312320, 96933477888,
  96261591680, 95584653696, 94902663936, 94215622400, 93523529088, 92826384000, 92124187136, 91416938496, 90704638080, 89987285888,
  89264881920, 88537426176, 87804918656, 87067359360, 86324748288, 85577085440, 84824370816, 84066604416, 83303786240, 82535916288,
  81762994560, 80985021056, 80201995776, 79413918720, 78620789888, 77822609280, 77019376896, 76211092736, 75397756800, 74579369088,
  73755929600, 72927438336, 72093895296, 71255300480, 70411653888, 69562955520, 68709205376, 67850403456, 66986549760, 66117644288,
  65243687040, 64364678016, 63480617216, 62591504640, 61697340288, 60798124160, 59893856256, 58984536576, 58070165120, 57150741888,
  56226266880, 55296740096, 54362161536, 53422531200, 52477849088, 51528115200, 50573329536, 49613492096, 48648602880, 47678661888,
  46703669120, 45723624576, 44738528256, 43748380160, 42753180288, 41752928640, 40747625216, 39737270016, 38721863040, 37701404288,
  36675893760, 35645331456, 34609717376, 33569051520, 32523333888, 31472564480, 30416743296, 29355870336, 28289945600, 27218969088,
  26142940800, 25061860736, 23975728896, 22884545280, 21788309888, 20687022720, 19580683776, 18469293056, 17352850560, 16231356288,
  15104810240, 13973212416, 12836562816, 11694861440, 10548108288, 9396303360, 8239446656, 7077538176, 5910577920, 4738565888,
  3561502080, 2379386496, 1192219136, 0]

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
[0, 171003749, 341287569, 510851470, 679695463, 847819562, 1015223782, 1181908139, 1347872650, 1513117334,
  1677642212, 1841447306, 2004532639, 2166898236, 2328544122, 2489470325, 2649676872, 2809163794, 2967931120, 3125978883,
  3283307115, 3439915849, 3595805120, 3750974964, 3905425416, 4059156513, 4212168293, 4364460794, 4516034054, 4666888113,
  4817023010, 4966438784, 5115135475, 5263113124, 5410371770, 5556911453, 5702732212, 5847834087, 5992217117, 6135881340,
  6278826794, 6421053516, 6562561543, 6703350909, 6843421649, 6982773796, 7121407381, 7259322434, 7396518983, 7532997055,
  7668756675, 7803797865, 7938120645, 8071725033, 8204611044, 8336778690, 8468227980, 8598958920, 8728971513, 8858265757,
  8986841648, 9114699177, 9241838331, 9368259092, 9493961437, 9618945338, 9743210762, 9866757671, 9989586019, 10111695756,
  10233086824, 10353759158, 10473712686, 10592947328, 10711462995, 10829259591, 10946337009, 11062695133, 11178333837, 11293252984,
  11407452425, 11520931999, 11633691530, 11745730831, 11857049697, 11967647908, 12077525225, 12186681429, 12295116317, 12402829705,
  12509821424, 12616091322, 12721639262, 12826465128, 12930568815, 13033950232, 13136609303, 13238545966, 13339760172, 13440251886,
  13540021086, 13639067762, 13737391916, 13834993561, 13931872723, 14028029437, 14123463751, 14218175721, 14312165413, 14405432903,
  14497978277, 14589801628, 14680903058, 14771282677, 14860940602, 14949876958, 15038091877, 15125585498, 15212357965, 15298409428,
  15383740043, 15468349972, 15552239379, 15635408436, 15717857316, 15799586197, 15880595261, 15960884697, 16040454708, 16119305497,
  16197437268, 16274850227, 16351544580, 16427520533, 16502778293, 16577318064, 16651140056, 16724244477, 16796631533, 16868301427,
  16939254360, 17009490530, 17079010132, 17147813357, 17215900392, 17283271420, 17349926619, 17415866163, 17481090220, 17545598952,
  17609392515, 17672471060, 17734834732, 17796483670, 17857418005, 17917637860, 17977143348, 18035934573, 18094011631, 18151374607,
  18208023574, 18263958596, 18319179724, 18373686999, 18427480447, 18480560084, 18532925909, 18584577911, 18635516065, 18685740327,
  18735250640, 18784046930, 18832129104, 18879497055, 18926150654, 18972089757, 19017314197, 19061823788, 19105618324, 19148697575,
  19191061289, 19232709191, 19273640981, 19313856333, 19353354895, 19392136288, 19430200103, 19467545902, 19504173218, 19540081550,
  19575270365, 19609739093, 19643487128, 19676513825, 19708818499, 19740400424, 19771258829, 19801392896, 19830801760, 19859484504,
  19887440158, 19914667692, 19941166018, 19966933982, 19991970361, 20016273859, 20039843102, 20062676631, 20084772894, 20106130240,
  20126746909, 20146621018, 20165750551, 20184133338, 20201767035, 20218649088, 20234781619, 20250166796, 20264806667, 20278703119,
  20291858084, 20304273458, 20315951820, 20326894389, 20337102990, 20346579413, 20355325411, 20363342697, 20370632950, 20377197809,
  20383038877, 20388157674, 20392555727, 20396234527, 20399195527, 20401440141, 20402969746, 20403785632, 20403889101, 20403281415,
  20401963799, 20399937438, 20397203429, 20393762880, 20389616860, 20384766399, 20379212487, 20372956075, 20365998073, 20358339352,
  20349980689, 20340922873, 20331166652, 20320712734, 20309561785, 20297714429, 20285171923, 20271936040, 20258007144, 20243385671,
  20228071898, 20212066057, 20195368453, 20177979227, 20159898474, 20141126974, 20121664723, 20101511669, 20080667712, 20059132704,
  20036906447, 20013988693, 19990379276, 19966077845, 19941083996, 19915397274, 19889017306, 19861943526, 19834175313, 19805712131,
  19776553243, 19746698295, 19716146575, 19684897160, 19652949065, 19620301240, 19586952571, 19552902037, 19518148388, 19482690305,
  19446526397, 19409655201, 19372075351, 19333785230, 19294783144, 19255067316, 19214636152, 19173487844, 19131620096, 19089030942,
  19045718227, 19001679527, 18956912635, 18911414900, 18865183962, 18818216908, 18770511009, 18722063338, 18672870828, 18622930315,
  18572238471, 18520791799, 18468586683, 18415619352, 18361885878, 18307382178, 18252103954, 18196046908, 18139206351, 18081577385,
  18023154892, 17963933517, 17903907653, 17843071431, 17781418691, 17718942971, 17655637480, 17591495160, 17526508455, 17460669390,
  17393969538, 17326399970, 17257951205, 17188613155, 17118375052, 17047225398, 16975151775, 16902140776, 16828177851, 16753247104,
  16677331048, 16600410242, 16522462841, 16443463936, 16363383829, 16282828074, 16201804593, 16120300007, 16038295332, 15955798509,
  15872806657, 15789410472, 15705435653, 15620962487, 15535987961, 15450509023, 15364522577, 15278025486, 15191014567, 15103486595,
  15015432394, 14926854552, 14837749700, 14748114422, 14657945250, 14567238665, 14475984904, 14384186540, 14291839891, 14198941233,
  14105486756, 14011466139, 13916881941, 13821730198, 13726006855, 13629707803, 13532828866, 13435365802, 13337314294, 13238663028,
  13139414478, 13039564105, 12939107290, 12838039333, 12736355453, 12634138556, 12531457020, 12428129507, 12324165629, 12219545107,
  12114262440, 12008327416, 11901718947, 11794431240, 11686553411, 11577984268, 11468717630, 11358747221, 11248066603, 11136669221,
  11024548397, 10911714430, 10798143156, 10683827454, 10568760008, 10452951373, 10336375868, 10219025704, 10100911589, 9982006585,
  9862359885, 9741924629, 9620672563, 9498594681, 9375681705, 9251924139, 9127333093, 9001877656, 8875547546, 8748332223,
  8620220806, 8491224607, 8361309612, 8230463964, 8098675475, 7965965887, 7832306050, 7697630581, 7561980028, 7425327919,
  7287637139, 7148933547, 7009156983, 6868342871, 6726416816, 6583400018, 6439263687, 6293986999, 6147554044, 5999940549,
  5851121037, 5701076610, 5549783634, 5397217610, 5243354813, 5088162932, 4931637931, 4773724479, 4614390747, 4453603177,
  4291326034, 4127521125, 3962148669, 3795165111, 3626525026, 3456179075, 3284085812, 3110173373, 2934379960, 2756638544,
  2576875603, 2395010448, 2210954653, 2024609658, 1835869902, 1644604290, 1450671857, 1253910501, 1054130636, 851109741,
  644576156, 434198102, 219555114, 0]

private def eVec130 : List Nat :=
[0, 10092477, 20144564, 30155946, 40126310, 50055349, 59942756, 69788230, 79591472, 89352186,
  99070080, 108744865, 118376255, 127963968, 137507725, 147007250, 156462270, 165872516, 175237721, 184557622,
  193831960, 203060479, 212242924, 221379047, 230468599, 239511337, 248507021, 257455413, 266356279, 275209388,
  284014512, 292771426, 301479908, 310139740, 318750706, 327312595, 335825196, 344288303, 352701714, 361065227,
  369378646, 377641777, 385854429, 394016413, 402127545, 410187642, 418196525, 426154018, 434059947, 441914143,
  449716437, 457466666, 465164666, 472810281, 480403352, 487943728, 495431259, 502865795, 510247194, 517575312,
  524850011, 532071154, 539238608, 546352241, 553411926, 560417537, 567368950, 574266047, 581108708, 587896820,
  594630269, 601308947, 607932746, 614501562, 621015292, 627473837, 633877100, 640224988, 646517407, 652754268,
  658935485, 665060973, 671130650, 677144436, 683102254, 689004029, 694849689, 700639165, 706372394, 712049316,
  717669877, 723234024, 728741712, 734192897, 739587541, 744925609, 750207070, 755431896, 760600065, 765711556,
  770766354, 775764446, 780705823, 785590480, 790418415, 795189629, 799904128, 804561918, 809163012, 813707424,
  818195171, 822626275, 827000758, 831318648, 835579974, 839784769, 843933069, 848024910, 852060335, 856039387,
  859962112, 863828559, 867638779, 871392828, 875090761, 878732637, 882318518, 885848467, 889322551, 892740838,
  896103399, 899410306, 902661635, 905857463, 908997869, 912082935, 915112743, 918087380, 921006932, 923871489,
  926681142, 929435984, 932136110, 934781617, 937372602, 939909166, 942391410, 944819439, 947193356, 949513269,
  951779287, 953991517, 956150073, 958255065, 960306610, 962304822, 964249817, 966141715, 967980635, 969766698,
  971500026, 973180743, 974808973, 976384842, 977908477, 979380006, 980799558, 982167265, 983483257, 984747667,
  985960629, 987122276, 988232744, 989292171, 990300693, 991258448, 992165576, 993022217, 993828511, 994584601,
  995290628, 995946736, 996553070, 997109773, 997616992, 998074872, 998483560, 998843204, 999153953, 999415954,
  999629357, 999794312, 999910971, 999979483, 1000000000, 999972675, 999897660, 999775109, 999605174, 999388011,
  999123773, 998812615, 998454693, 998050162, 997599179, 997101900, 996558481, 995969079, 995333853, 994652959,
  993926556, 993154802, 992337856, 991475875, 990569020, 989617450, 988621507, 987581535, 986497870, 985370851,
  984200809, 982988076, 981732980, 980435848, 979097002, 977716764, 976295451, 974833380, 973330865, 971788215,
  970205741, 968583749, 966922542, 965222422, 963483688, 961706638, 959891566, 958038765, 956148525, 954221134,
  952256877, 950256039, 948218900, 946145740, 944036836, 941892463, 939712894, 937498399, 935249248, 932965706,
  930648039, 928296508, 925911375, 923492897, 921041332, 918556934, 916039955, 913490645, 910909255, 908296030,
  905651215, 902975054, 900267787, 897529654, 894760892, 891961737, 889132422, 886273180, 883384240, 880465832,
  877518182, 874541515, 871536053, 868502019, 865439633, 862349112, 859230672, 856084530, 852910897, 849709985,
  846482004, 843227162, 839945666, 836637721, 833303531, 829943296, 826557219, 823145496, 819708326, 816245905,
  812758426, 809246082, 805709065, 802147565, 798561769, 794951865, 791318038, 787660472, 783979350, 780274853,
  776547160, 772796451, 769022902, 765226689, 761407985, 757566966, 753703801, 749818661, 745911716, 741983133,
  738033078, 734061716, 730069213, 726055729, 722021427, 717966467, 713891007, 709795206, 705679219, 701543203,
  697387310, 693211695, 689016508, 684801900, 680568021, 676315019, 672043041, 667752233, 663442740, 659114706,
  654768272, 650403581, 646020774, 641619989, 637201364, 632765038, 628311146, 623839823, 619351203, 614845420,
  610322606, 605782891, 601226405, 596653278, 592063638, 587473998, 582884358, 578294718, 573705078, 569115438,
  564525798, 559936158, 555346518, 550756878, 546167238, 541577598, 536987958, 532398318, 527808678, 523219038,
  518629398, 514039758, 509450118, 504860478, 500270838, 495681198, 491091558, 486501918, 481912278, 477322638,
  472732998, 468143358, 463553718, 458964078, 454374438, 449784798, 445195158, 440605518, 436015878, 431426238,
  426836598, 422246958, 417657318, 413067678, 408478038, 403888398, 399298758, 394709118, 390119478, 385529838,
  380940198, 376350558, 371760918, 367171278, 362581638, 357991998, 353402357, 348812716, 344223075, 339633434,
  335043793, 330454152, 325864511, 321274870, 316685229, 312095588, 307505947, 302916306, 298326665, 293737024,
  289147383, 284557742, 279968101, 275378460, 270788819, 266199178, 261609537, 257019896, 252430255, 247840614,
  243250973, 238661332, 234071691, 229482050, 224892409, 220302768, 215713127, 211123486, 206533845, 201944204,
  197354563, 192764922, 188175281, 183585640, 178995999, 174406358, 169816717, 165227076, 160637435, 156047794,
  151458153, 146868512, 142278871, 137689230, 133099589, 128509948, 123920307, 119330666, 114741025, 110151384,
  105561743, 100972102, 96382461, 91792820, 87203179, 82613538, 78023897, 73434256, 68844615, 64254974,
  59665333, 55075692, 50486051, 45896410, 41306769, 36717128, 32127487, 27537846, 22948205, 18358564,
  13768923, 9179282, 4589641, 0]

private def u130 : List Nat :=
[0, 171003750, 341287570, 510851471, 679695465, 847819564, 1015223784, 1181908141, 1347872652, 1513117337,
  1677642215, 1841447309, 2004532642, 2166898240, 2328544126, 2489470329, 2649676876, 2809163799, 2967931125, 3125978888,
  3283307120, 3439915855, 3595805126, 3750974970, 3905425422, 4059156519, 4212168300, 4364460801, 4516034061, 4666888120,
  4817023018, 4966438792, 5115135483, 5263113132, 5410371778, 5556911462, 5702732221, 5847834096, 5992217126, 6135881350,
  6278826804, 6421053526, 6562561553, 6703350919, 6843421660, 6982773807, 7121407392, 7259322445, 7396518994, 7532997067,
  7668756687, 7803797877, 7938120657, 8071725045, 8204611057, 8336778703, 8468227993, 8598958933, 8728971526, 8858265770,
  8986841662, 9114699191, 9241838345, 9368259106, 9493961451, 9618945353, 9743210777, 9866757686, 9989586034, 10111695771,
  10233086839, 10353759174, 10473712702, 10592947344, 10711463011, 10829259607, 10946337025, 11062695150, 11178333854, 11293253001,
  11407452442, 11520932016, 11633691547, 11745730848, 11857049715, 11967647926, 12077525243, 12186681447, 12295116335, 12402829723,
  12509821442, 12616091341, 12721639281, 12826465147, 12930568834, 13033950251, 13136609322, 13238545985, 13339760192, 13440251906,
  13540021106, 13639067782, 13737391936, 13834993581, 13931872743, 14028029457, 14123463771, 14218175742, 14312165434, 14405432924,
  14497978298, 14589801649, 14680903079, 14771282698, 14860940623, 14949876979, 15038091899, 15125585520, 15212357987, 15298409450,
  15383740065, 15468349994, 15552239401, 15635408458, 15717857338, 15799586219, 15880595284, 15960884720, 16040454731, 16119305520,
  16197437291, 16274850250, 16351544603, 16427520556, 16502778316, 16577318087, 16651140079, 16724244500, 16796631557, 16868301451,
  16939254384, 17009490554, 17079010156, 17147813381, 17215900416, 17283271444, 17349926643, 17415866187, 17481090244, 17545598976,
  17609392539, 17672471084, 17734834756, 17796483694, 17857418030, 17917637885, 17977143373, 18035934598, 18094011656, 18151374632,
  18208023599, 18263958621, 18319179749, 18373687024, 18427480472, 18480560109, 18532925934, 18584577936, 18635516090, 18685740352,
  18735250665, 18784046955, 18832129129, 18879497080, 18926150679, 18972089782, 19017314222, 19061823813, 19105618349, 19148697600,
  19191061314, 19232709216, 19273641006, 19313856358, 19353354920, 19392136313, 19430200128, 19467545927, 19504173243, 19540081575,
  19575270390, 19609739118, 19643487153, 19676513850, 19708818524, 19740400449, 19771258854, 19801392921, 19830801785, 19859484529,
  19887440183, 19914667717, 19941166043, 19966934007, 19991970386, 20016273884, 20039843127, 20062676656, 20084772919, 20106130265,
  20126746934, 20146621043, 20165750576, 20184133363, 20201767060, 20218649113, 20234781644, 20250166821, 20264806692, 20278703144,
  20291858109, 20304273483, 20315951845, 20326894414, 20337103015, 20346579438, 20355325436, 20363342722, 20370632975, 20377197834,
  20383038902, 20388157699, 20392555752, 20396234552, 20399195552, 20401440166, 20402969770, 20403785656, 20403889125, 20403281439,
  20401963823, 20399937462, 20397203453, 20393762904, 20389616884, 20384766423, 20379212511, 20372956099, 20365998097, 20358339376,
  20349980713, 20340922897, 20331166676, 20320712758, 20309561809, 20297714452, 20285171946, 20271936063, 20258007167, 20243385694,
  20228071921, 20212066080, 20195368476, 20177979250, 20159898497, 20141126997, 20121664746, 20101511692, 20080667735, 20059132727,
  20036906469, 20013988715, 19990379298, 19966077867, 19941084018, 19915397296, 19889017328, 19861943548, 19834175335, 19805712153,
  19776553265, 19746698317, 19716146596, 19684897181, 19652949086, 19620301261, 19586952592, 19552902058, 19518148409, 19482690326,
  19446526418, 19409655222, 19372075372, 19333785251, 19294783164, 19255067336, 19214636172, 19173487864, 19131620116, 19089030962,
  19045718247, 19001679547, 18956912655, 18911414920, 18865183982, 18818216927, 18770511028, 18722063357, 18672870847, 18622930334,
  18572238490, 18520791818, 18468586702, 18415619371, 18361885897, 18307382196, 18252103972, 18196046926, 18139206369, 18081577403,
  18023154910, 17963933535, 17903907671, 17843071449, 17781418709, 17718942988, 17655637497, 17591495177, 17526508472, 17460669407,
  17393969555, 17326399987, 17257951222, 17188613172, 17118375068, 17047225414, 16975151791, 16902140792, 16828177867, 16753247120,
  16677331064, 16600410258, 16522462857, 16443463951, 16363383844, 16282828089, 16201804608, 16120300022, 16038295347, 15955798524,
  15872806672, 15789410486, 15705435667, 15620962501, 15535987975, 15450509037, 15364522591, 15278025500, 15191014581, 15103486609,
  15015432407, 14926854565, 14837749713, 14748114435, 14657945263, 14567238678, 14475984917, 14384186553, 14291839904, 14198941245,
  14105486768, 14011466151, 13916881953, 13821730210, 13726006867, 13629707815, 13532828878, 13435365814, 13337314305, 13238663039,
  13139414489, 13039564116, 12939107301, 12838039344, 12736355464, 12634138567, 12531457030, 12428129517, 12324165639, 12219545117,
  12114262450, 12008327426, 11901718957, 11794431250, 11686553421, 11577984277, 11468717639, 11358747230, 11248066612, 11136669230,
  11024548406, 10911714439, 10798143165, 10683827463, 10568760016, 10452951381, 10336375876, 10219025712, 10100911597, 9982006593,
  9862359893, 9741924637, 9620672570, 9498594688, 9375681712, 9251924146, 9127333100, 9001877663, 8875547553, 8748332230,
  8620220813, 8491224613, 8361309618, 8230463970, 8098675481, 7965965893, 7832306056, 7697630587, 7561980034, 7425327925,
  7287637144, 7148933552, 7009156988, 6868342876, 6726416821, 6583400023, 6439263692, 6293987004, 6147554049, 5999940553,
  5851121041, 5701076614, 5549783638, 5397217614, 5243354817, 5088162936, 4931637935, 4773724482, 4614390750, 4453603180,
  4291326037, 4127521128, 3962148672, 3795165114, 3626525029, 3456179078, 3284085814, 3110173375, 2934379962, 2756638546,
  2576875605, 2395010450, 2210954655, 2024609660, 1835869904, 1644604291, 1450671858, 1253910502, 1054130637, 851109742,
  644576157, 434198103, 219555115, 0]

private def c171_out : List Nat :=
[0, 142833858, 285067293, 426700375, 567733178, 708165780, 847998261, 987230706, 1125863201, 1263895835,
  1401328699, 1538161891, 1674395508, 1810029649, 1945064416, 2079499911, 2213336240, 2346573510, 2479211830, 2611251310,
  2742692062, 2873534198, 3003777832, 3133423079, 3262470055, 3390918876, 3518769659, 3646022520, 3772677578, 3898734950,
  4024194754, 4149057108, 4273322128, 4396989932, 4520060636, 4642534355, 4764411205, 4885691299, 5006374751, 5126461672,
  5245952172, 5364846360, 5483144343, 5600846226, 5717952112, 5834462106, 5950376316, 6065694846, 6180417798, 6294545270,
  6408077358, 6521014154, 6633355746, 6745102219, 6856253656, 6966810136, 7076771735, 7186138522, 7294910563, 7403087919,
  7510670645, 7617658792, 7724052405, 7829851523, 7935056180, 8039666404, 8143682217, 8247103634, 8349930666, 8452163314,
  8553801577, 8654845445, 8755294901, 8855149922, 8954410475, 9053076519, 9151148006, 9248624880, 9345507074, 9441794514,
  9537487114, 9632584782, 9727087414, 9820994896, 9914307103, 10007023902, 10099145148, 10190670683, 10281600339, 10371933936,
  10461671279, 10550812163, 10639356369, 10727303664, 10814653802, 10901406521, 10987561546, 11073118585, 11158077331, 11242437460,
  11326198633, 11409360491, 11491922658, 11573884739, 11655246321, 11736006969, 11816166230, 11895723627, 11974678662, 12053030813,
  12130779535, 12207924256, 12284464378, 12360399277, 12435728298, 12510450757, 12584565940, 12658073098, 12730971447, 12803260168,
  12874938402, 12946005249, 13016459766, 13086300963, 13155527800, 13224139184, 13292133965, 13359510929, 13426268796, 13492406209,
  13557921728, 13622813820, 13687080844, 13750721029, 13813735783, 13876126495, 13937894537, 13999041622, 14059569612, 14119479807,
  14178773489, 14237451895, 14295516271, 14352967844, 14409807823, 14466037399, 14521657718, 14576669935, 14631075186, 14684874589,
  14738069244, 14790660206, 14842648486, 14894035128, 14944821214, 14995007697, 15044595487, 15093585583, 15141978938, 15189776516,
  15236979401, 15283588462, 15329604520, 15375028407, 15419860994, 15464103073, 15507755420, 15550818791, 15593293922, 15635181532,
  15676482349, 15717197082, 15757326392, 15796870919, 15835831315, 15874208213, 15912002288, 15949214132, 15985844224, 16021893086,
  16057361220, 16092249655, 16126558396, 16160287916, 16193438669, 16226011087, 16258005582, 16289422546, 16320262349, 16350525340,
  16380211813, 16409322075, 16437856411, 16465815085, 16493198340, 16520006395, 16546239411, 16571897565, 16596981009, 16621489874,
  16645424267, 16668784234, 16691569836, 16713781111, 16735418072, 16756480708, 16776968985, 16796882842, 16816222195, 16834986894,
  16853176803, 16870791762, 16887831584, 16904296056, 16920184937, 16935498474, 16950237311, 16964401029, 16977989266, 16991001545,
  17003437359, 17015296261, 17026577683, 17037281027, 17047406220, 17056952597, 17065919460, 17074306080, 17082111693, 17089335502,
  17095976675, 17102034446, 17107507911, 17112396130, 17116698126, 17120412989, 17123539664, 17126077057, 17128024143, 17129379745,
  17130142980, 17130312697, 17129887587, 17128866294, 17127247417, 17125029508, 17122211191, 17118790917, 17114767088, 17110138052,
  17104902103, 17099057611, 17092602757, 17085535664, 17077854393, 17069557143, 17060641955, 17051106498, 17040948691, 17030166312,
  17018756932, 17006718290, 16994047785, 16980743039, 16966801251, 16952219762, 16936995760, 16921126326, 16904608466, 16887439060,
  16869614859, 16851132522, 16831988587, 16812179471, 16791701472, 16770550721, 16748723347, 16726215177, 16703021878, 16679138944,
  16654561687, 16629285222, 16603304459, 16576614083, 16549208545, 16521082037, 16492228544, 16462641664, 16432314670, 16401240481,
  16369411628, 16336820210, 16303457856, 16269315663, 16234384163, 16198653173, 16162111741, 16124748027, 16086549146, 16047500978,
  16007587885, 15966792359, 15925094493, 15882470336, 15839460109, 15796062081, 15752274512, 15708157241, 15663737514, 15618920910,
  15573705626, 15528085573, 15482063176, 15435636576, 15388803893, 15341563226, 15293908268, 15245841470, 15197360871, 15148464490,
  15099150325, 15049411830, 14999242376, 14948649006, 14897638845, 14846191283, 14794299461, 14741979927, 14689225788, 14636039584,
  14582443005, 14528400275, 14473904250, 14418957421, 14363567216, 14307721431, 14251417635, 14194653359, 14137426126, 14079733416,
  14021577784, 13962956681, 13903862353, 13844292144, 13784248642, 13723729158, 13662741612, 13601272623, 13539303203, 13476841292,
  13413884006, 13350522037, 13286581082, 13222141424, 13157200049, 13091753900, 13025799880, 12959334847, 12892355616, 12824858957,
  12756835693, 12688288407, 12619213728, 12549608235, 12479468458, 12408790873, 12337565715, 12265795552, 12193476699, 12120605427,
  12047177924, 11973183863, 11898625800, 11823499766, 11747801702, 11671527495, 11594672965, 11517233865, 11439205873, 11360577671,
  11281351727, 11201523498, 11121088360, 11040041608, 10958378456, 10876181804, 10793520024, 10710211773, 10626266657, 10541664392,
  10456399471, 10370481675, 10283889910, 10196618376, 10108756183, 10020202131, 9930950034, 9840993607, 9750326407, 9658941869,
  9566833309, 9474011016, 9380450820, 9286145591, 9191088004, 9095288605, 8998721704, 8901379502, 8803272698, 8704374344,
  8604733622, 8504303663, 8403056200, 8300982217, 8198072424, 8094317312, 7989727979, 7884273501, 7777943583, 7670727670,
  7562614868, 7453616473, 7343698455, 7232848942, 7121055729, 7008340540, 6894674206, 6779991326, 6664332428, 6547671018,
  6429969961, 6311255092, 6191466228, 6070638768, 5948698290, 5825665968, 5701512981, 5576218476, 5449766511, 5322132778,
  5193291763, 5063224532, 4931907409, 4799315851, 4665426087, 4530205758, 4393650774, 4255705747, 4116338787, 3975516270,
  3833202390, 3689358875, 3543945860, 3396919697, 3248234858, 3097841891, 2945699224, 2791734854, 2635886823, 2478087924,
  2318264431, 2156335418, 1992212184, 1825795843, 1656980443, 1485634412, 1311616189, 1134762903, 954883946, 771755364,
  585103348, 394592539, 199795308, 0]

private def c172_m0 : List Nat :=
[0, 141419493, 282245832, 422479111, 562119427, 701166880, 839621573, 977483609, 1114753095, 1251430142,
  1387514861, 1523007364, 1657907766, 1792216182, 1925932730, 2059057528, 2191590696, 2323532355, 2454882627, 2585641635,
  2715809503, 2845386354, 2974372313, 3102767504, 3230572053, 3357786085, 3484409724, 3610443096, 3735886324, 3860739533,
  3985002846, 4108676386, 4231760274, 4354254631, 4476159577, 4597475231, 4718201710, 4838339129, 4957887601, 5076847239,
  5195218153, 5313000451, 5430194239, 5546799624, 5662816714, 5778245616, 5893086434, 6007339267, 6121004211, 6234081359,
  6346570800, 6458472619, 6569786899, 6680513719, 6790653153, 6900205272, 7009170140, 7117547816, 7225338354, 7332541804,
  7439158210, 7545187609, 7650630033, 7755485508, 7859754053, 7963435682, 8066530402, 8169038213, 8270959109, 8372293078,
  8473040101, 8573200150, 8672773190, 8771759176, 8870158057, 8967969771, 9065194250, 9161831414, 9257881175, 9353343435,
  9448218086, 9542505011, 9636204080, 9729315156, 9821838089, 9913772717, 10005118867, 10095876353, 10186044978, 10275624531,
  10364614788, 10453015512, 10540826452, 10628047341, 10714677899, 10800717830, 10886166821, 10971024545, 11055290657, 11138964794,
  11222046575, 11304535601, 11386431453, 11467733693, 11548441862, 11628555480, 11708074045, 11786997030, 11865323886, 11943054038,
  12020186884, 12096721795, 12172658114, 12247995154, 12322732197, 12396868492, 12470403253, 12543335657, 12615664844, 12687389913,
  12758509918, 12829023869, 12898930725, 12968229393, 13036918723, 13104997504, 13172464455, 13239318222, 13305557369, 13371180366,
  13436185578, 13500571239, 13564338716, 13627489359, 13690024500, 13751945452, 13813253869, 13873951554, 13934039751, 13993519685,
  14052392539, 14110659503, 14168321751, 14225380436, 14281836696, 14337691625, 14392946325, 14447601879, 14501659354, 14555119797,
  14607984213, 14660253562, 14711928838, 14763011072, 14813501169, 14863399989, 14912708483, 14961427556, 15009558123, 15057101220,
  15104057668, 15150428243, 15196213730, 15241414953, 15286032660, 15330067580, 15373520425, 15416391887, 15458682641, 15500393371,
  15541524743, 15582077374, 15622051862, 15661448816, 15700268827, 15738512528, 15776180471, 15813273094, 15849790878, 15885734285,
  15921104302, 15955900896, 15990124502, 16023775534, 16056854386, 16089361432, 16121297025, 16152661499, 16183455165, 16213678281,
  16243331117, 16272413922, 16300926925, 16328870332, 16356244327, 16383049038, 16409284606, 16434951150, 16460048766, 16484577528,
  16508537450, 16531928559, 16554750861, 16577004337, 16598688944, 16619804615, 16640351260, 16660328763, 16679736944, 16698575637,
  16716844652, 16734543772, 16751672755, 16768231332, 16784219717, 16799638521, 16814487297, 16828765657, 16842473096, 16855609081,
  16868173138, 16880164674, 16891583066, 16902428212, 16912699422, 16922395975, 16931517117, 16940062061, 16948029986, 16955420037,
  16962231425, 16968463224, 16974114472, 16979184170, 16983671386, 16987575045, 16990894032, 16993627301, 16995773655, 16997332190,
  16998301735, 16998680962, 16998468497, 16997662921, 16996262768, 16994266645, 16991672986, 16988480176, 16984686547, 16980290378,
  16975290023, 16969683648, 16963469361, 16956645210, 16949209380, 16941159897, 16932494419, 16923210853, 16913306964, 16902780313,
  16891628628, 16879849298, 16867439934, 16854397728, 16840720011, 16826403962, 16811446656, 16795845092, 16779596145, 16762696559,
  16745142988, 16726931968, 16708059912, 16688523115, 16668317705, 16647439811, 16625885261, 16603649721, 16580728689, 16557117479,
  16532811211, 16507804800, 16482092939, 16455670085, 16428530441, 16400668002, 16372076379, 16342748859, 16312678379, 16281857488,
  16250278307, 16217932488, 16184811156, 16150904871, 16116203484, 16080696082, 16044370869, 16007215007, 15969214433, 15930353573,
  15890614994, 15849978878, 15808421385, 15766479527, 15724151599, 15681435870, 15638330600, 15594895628, 15551158200, 15507023895,
  15462490910, 15417553156, 15372213058, 15326468757, 15280318373, 15233760005, 15186787346, 15139402847, 15091604547, 15043390465,
  14994758599, 14945702403, 14896215248, 14846304176, 14795976314, 14745211051, 14694001528, 14642364292, 14590292452, 14537788547,
  14484874267, 14431513835, 14377700108, 14323435578, 14268727672, 14213564185, 14157942688, 14101860711, 14045315777, 13988305366,
  13930832033, 13872893229, 13814481200, 13755593290, 13696232086, 13636394901, 13576089654, 13515302964, 13454015843, 13392236231,
  13329961243, 13267281573, 13204022917, 13140265558, 13076006482, 13011242632, 12945970910, 12880188175, 12813891243, 12747076883,
  12679735918, 12611870931, 12543478551, 12474555357, 12405097879, 12335102593, 12264559734, 12193471870, 12121835316, 12049646343,
  11976901138, 11903589376, 11829713612, 11755269877, 11680254112, 11604662204, 11528489973, 11451733171, 11374387478, 11296441575,
  11217897930, 11138752000, 11058999161, 10978634708, 10897653854, 10816139501, 10734160020, 10651534068, 10568271251, 10484351285,
  10399768663, 10314533166, 10228623700, 10142034465, 10054854571, 9966982818, 9878413019, 9789138891, 9699153989, 9608451750,
  9517025489, 9424885495, 9332007598, 9238384668, 9144009380, 9048892279, 8953007677, 8856347774, 8758923269, 8660707214,
  8561748791, 8462001131, 8361435967, 8260044283, 8157816789, 8054743976, 7950836942, 7846064763, 7740417144, 7633883530,
  7526453027, 7418136931, 7308901212, 7198733998, 7087623084, 6975590193, 6862606158, 6748605577, 6633628978, 6517649867,
  6400631108, 6282598538, 6163491973, 6043346812, 5922088633, 5799738610, 5676267922, 5551655716, 5425886050, 5298934616,
  5170775900, 5041390968, 4910756144, 4778846885, 4645639420, 4511101390, 4375228705, 4237965977, 4099281316, 3959141098,
  3817509517, 3674348301, 3529617585, 3383273721, 3235271180, 3085560512, 2934100144, 2780818072, 2625652340, 2468535740,
  2309394546, 2148147832, 1984706897, 1818972855, 1650839754, 1480176022, 1306840098, 1130669111, 951472453, 769026170,
  583056453, 393227942, 199113009, 0]

private def c172_out : List Nat :=
[0, 141419365, 282245577, 422478729, 562118919, 701166248, 839620817, 977482730, 1114752093, 1251429018,
  1387513616, 1523005999, 1657906281, 1792214578, 1925931007, 2059055687, 2191588738, 2323530281, 2454880438, 2585639331,
  2715807084, 2845383821, 2974369667, 3102764746, 3230569184, 3357783105, 3484406634, 3610439897, 3735883017, 3860736119,
  3984999325, 4108672759, 4231756542, 4354250795, 4476155638, 4597471189, 4718197565, 4838334882, 4957883254, 5076842792,
  5195213607, 5312995807, 5430189497, 5546794784, 5662811778, 5778240585, 5893081308, 6007334047, 6120998898, 6234075954,
  6346565303, 6458467031, 6569781220, 6680507950, 6790647296, 6900199327, 7009164107, 7117541696, 7225332149, 7332535514,
  7439151835, 7545181150, 7650623491, 7755478884, 7859747348, 7963428897, 8066523537, 8169031269, 8270952087, 8372285979,
  8473032926, 8573192899, 8672765864, 8771751776, 8870150583, 8967962225, 9065186632, 9161823725, 9257873415, 9353335605,
  9448210187, 9542497043, 9636196045, 9729307054, 9821829921, 9913764484, 10005110569, 10095867992, 10186036554, 10275616045,
  10364606241, 10453006905, 10540817785, 10628038615, 10714669115, 10800708988, 10886157923, 10971015591, 11055281647, 11138955729,
  11222037456, 11304526429, 11386422229, 11467724417, 11548432535, 11628546103, 11708064618, 11786987555, 11865314363, 11943044468,
  12020177268, 12096712134, 12172648409, 12247985405, 12322722405, 12396858657, 12470393376, 12543325739, 12615654886, 12687379915,
  12758499881, 12829013793, 12898920611, 12968219242, 13036908536, 13104987281, 13172454197, 13239307930, 13305547044, 13371170009,
  13436175189, 13500560819, 13564328266, 13627478880, 13690013992, 13751934916, 13813243306, 13873940965, 13934029136, 13993509044,
  14052381873, 14110648813, 14168311037, 14225369700, 14281825938, 14337680846, 14392935525, 14447591059, 14501648514, 14555108939,
  14607973337, 14660242668, 14711917927, 14763000145, 14813490227, 14863389032, 14912697512, 14961416572, 15009547126, 15057090211,
  15104046647, 15150417211, 15196202687, 15241403900, 15286021597, 15330056508, 15373509345, 15416380800, 15458671546, 15500382269,
  15541513634, 15582066259, 15622040742, 15661437692, 15700257700, 15738501398, 15776169338, 15813261959, 15849779741, 15885723147,
  15921093163, 15955889757, 15990113363, 16023764396, 16056843249, 16089350297, 16121285893, 16152650370, 16183444040, 16213667160,
  16243320001, 16272402812, 16300915821, 16328859234, 16356233236, 16383037954, 16409273530, 16434940082, 16460037707, 16484566478,
  16508526409, 16531917528, 16554739840, 16576993327, 16598677945, 16619793628, 16640340286, 16660317802, 16679725996, 16698564703,
  16716833732, 16734532867, 16751661865, 16768220457, 16784208858, 16799627679, 16814476472, 16828754849, 16842462306, 16855598309,
  16868162385, 16880153941, 16891572353, 16902417519, 16912688750, 16922385324, 16931506487, 16940051452, 16948019399, 16955409473,
  16962220884, 16968452706, 16974103978, 16979173700, 16983660941, 16987564625, 16990883637, 16993616931, 16995763311, 16997321872,
  16998291444, 16998670698, 16998458261, 16997652713, 16996252588, 16994256493, 16991662863, 16988470082, 16984676483, 16980280344,
  16975280019, 16969673675, 16963459419, 16956635299, 16949199501, 16941150050, 16932484605, 16923201072, 16913297216, 16902770599,
  16891618948, 16879839652, 16867430322, 16854388151, 16840710469, 16826394456, 16811437186, 16795835658, 16779586747, 16762687198,
  16745133665, 16726922683, 16708050664, 16688513905, 16668308534, 16647430679, 16625876168, 16603640668, 16580719676, 16557108506,
  16532802278, 16507795908, 16482084088, 16455661275, 16428521673, 16400659276, 16372067695, 16342740218, 16312669781, 16281848933,
  16250269795, 16217924019, 16184802730, 16150896489, 16116195147, 16080687790, 16044362622, 16007206806, 15969206278, 15930345464,
  15890606931, 15849970861, 15808413414, 15766471602, 15724143721, 15681428039, 15638322816, 15594887891, 15551150510, 15507016251,
  15462483312, 15417545605, 15372205554, 15326461300, 15280310962, 15233752641, 15186780029, 15139395577, 15091597324, 15043383288,
  14994751468, 14945695319, 14896208211, 14846297186, 14795969371, 14745204155, 14693994679, 14642357490, 14590285697, 14537781839,
  14484867605, 14431507220, 14377693540, 14323429057, 14268721198, 14213557758, 14157936307, 14101854377, 14045309490, 13988299126,
  13930825840, 13872887082, 13814475099, 13755587235, 13696226078, 13636388939, 13576083739, 13515297095, 13454010021, 13392230455,
  13329955514, 13267275890, 13204017280, 13140259968, 13076000938, 13011237135, 12945965460, 12880182772, 12813885886, 12747071573,
  12679730654, 12611865714, 12543473381, 12474550234, 12405092802, 12335097563, 12264554750, 12193466932, 12121830425, 12049641498,
  11976896340, 11903584625, 11829708907, 11755265219, 11680249500, 11604657638, 11528485454, 11451728699, 11374383053, 11296437197,
  11217893599, 11138747716, 11058994924, 10978630518, 10897649711, 10816135404, 10734155970, 10651530064, 10568267294, 10484347374,
  10399764798, 10314529347, 10228619927, 10142030738, 10054850890, 9966979184, 9878409432, 9789135351, 9699150496, 9608448304,
  9517022089, 9424882142, 9332004292, 9238381408, 9144006166, 9048889112, 8953004557, 8856344701, 8758920243, 8660704234,
  8561745858, 8461998245, 8361433128, 8260041490, 8157814042, 8054741276, 7950834289, 7846062157, 7740414585, 7633881018,
  7526450561, 7418134511, 7308898839, 7198731672, 7087620804, 6975587960, 6862603971, 6748603436, 6633626883, 6517647819,
  6400629107, 6282596584, 6163490066, 6043344951, 5922086819, 5799736843, 5676266202, 5551654042, 5425884422, 5298933034,
  5170774365, 5041389479, 4910754701, 4778845489, 4645638071, 4511100087, 4375227448, 4237964766, 4099280152, 3959139980,
  3817508446, 3674347276, 3529616606, 3383272788, 3235270294, 3085559673, 2934099352, 2780817327, 2625651642, 2468535089,
  2309393942, 2148147275, 1984706387, 1818972391, 1650839336, 1480175651, 1306839773, 1130668832, 951472220, 769025983,
  583056313, 393227849, 199112963, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 473 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 343 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 88109580 88792600 1000000 tailC_130_1024 343 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 211925948457 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    211925948457 * 683020 ^ 60 ≤ 25 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 25 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 473, (runPrimalTours 473 130 1024 60 (gsInitList180 473)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 473) (b := 130) (epsP := 1024) (s_sub_b := 343) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 88109580) (bp := 88792600) (p := 683020) (q := 1000000)
    (D := 1000000000) (A := 211925948457) (B := 25) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c171_all : runPrimalTours 473 171 44000 6 u130 = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 302) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 473 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 301) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 473 172 44000 7 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 301) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 473 172 44000 21 c171_out = c172_out := by
  have ha0 : runPrimalTours 473 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 473 172 44000 21 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 473 172 44000 t c171_out) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 473 172 44000 14 7 c171_out).trans
        ((congrArg (runPrimalTours 473 172 44000 7) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 473 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 473 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 141419364 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 473 W14_D_FIN W14_EPS_172 (runCone 473 w14OuterCone c172_out) = 141419364 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 141419364 D24 (676689 * 676689) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 473 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 473 473 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 473 473 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 473, (gsSchedUQ24_180 473 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 473 w14OuterStages = (runPrimalTours 473 172 W14_EPS_172 21 (runPrimalTours 473 171 W14_EPS_172 6 (runPrimalTours 473 130 W14_EPS_PRE 60 (gsInitList180 473)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 473 w14OuterStages = (runPrimalTours 473 172 44000 21 (runPrimalTours 473 171 44000 6 (runPrimalTours 473 130 1024 60 (gsInitList180 473)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 473, (runPrimalTours 473 171 44000 6 (runPrimalTours 473 130 1024 60 (gsInitList180 473))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 473 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 473) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 473) (le_refl 473)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 473) (le_refl 473)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 141419364 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 473 W14_D_FIN W14_EPS_172
            (runCone 473 w14OuterCone (gsSchedUQ24_180 473 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 473 W14_D_FIN W14_EPS_172 (runCone 473 w14OuterCone c172_out) := hmono_n
      _ = 141419364 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((141419364 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((676689 * 676689 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
