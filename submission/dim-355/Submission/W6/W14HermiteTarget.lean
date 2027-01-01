import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 355` Hermite Multiplier (`gamma = 24450712 / 1000000 = 24.450712`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x15` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `107262084` (`gamma_exact = 24.450709 <= 24.450712`).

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
def W14_GAMMA_NUM : Nat := 24450712
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 15 W14_EPS_172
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
[0, 894164352, 1783276928, 2667337728, 3546346752, 4420304000, 5289209472, 6153063168, 7011865088, 7865615232,
  8714313600, 9557960192, 10396555008, 11230098048, 12058589312, 12882028800, 13700416512, 14513752448, 15322036608, 16125268992,
  16923449600, 17716578432, 18504655488, 19287680768, 20065654272, 20838576000, 21606445952, 22369264128, 23127030528, 23879745152,
  24627408000, 25370019072, 26107578368, 26840085888, 27567541632, 28289945600, 29007297792, 29719598208, 30426846848, 31129043712,
  31826188800, 32518282112, 33205323648, 33887313408, 34564251392, 35236137600, 35902972032, 36564754688, 37221485568, 37873164672,
  38519792000, 39161367552, 39797891328, 40429363328, 41055783552, 41677152000, 42293468672, 42904733568, 43510946688, 44112108032,
  44708217600, 45299275392, 45885281408, 46466235648, 47042138112, 47612988800, 48178787712, 48739534848, 49295230208, 49845873792,
  50391465600, 50932005632, 51467493888, 51997930368, 52523315072, 53043648000, 53558929152, 54069158528, 54574336128, 55074461952,
  55569536000, 56059558272, 56544528768, 57024447488, 57499314432, 57969129600, 58433892992, 58893604608, 59348264448, 59797872512,
  60242428800, 60681933312, 61116386048, 61545787008, 61970136192, 62389433600, 62803679232, 63212873088, 63617015168, 64016105472,
  64410144000, 64799130752, 65183065728, 65561948928, 65935780352, 66304560000, 66668287872, 67026963968, 67380588288, 67729160832,
  68072681600, 68411150592, 68744567808, 69072933248, 69396246912, 69714508800, 70027718912, 70335877248, 70638983808, 70937038592,
  71230041600, 71517992832, 71800892288, 72078739968, 72351535872, 72619280000, 72881972352, 73139612928, 73392201728, 73639738752,
  73882224000, 74119657472, 74352039168, 74579369088, 74801647232, 75018873600, 75231048192, 75438171008, 75640242048, 75837261312,
  76029228800, 76216144512, 76398008448, 76574820608, 76746580992, 76913289600, 77074946432, 77231551488, 77383104768, 77529606272,
  77671056000, 77807453952, 77938800128, 78065094528, 78186337152, 78302528000, 78413667072, 78519754368, 78620789888, 78716773632,
  78807705600, 78893585792, 78974414208, 79050190848, 79120915712, 79186588800, 79247210112, 79302779648, 79353297408, 79398763392,
  79439177600, 79474540032, 79504850688, 79530109568, 79550316672, 79565472000, 79575575552, 79580627328, 79580627328, 79575575552,
  79565472000, 79550316672, 79530109568, 79504850688, 79474540032, 79439177600, 79398763392, 79353297408, 79302779648, 79247210112,
  79186588800, 79120915712, 79050190848, 78974414208, 78893585792, 78807705600, 78716773632, 78620789888, 78519754368, 78413667072,
  78302528000, 78186337152, 78065094528, 77938800128, 77807453952, 77671056000, 77529606272, 77383104768, 77231551488, 77074946432,
  76913289600, 76746580992, 76574820608, 76398008448, 76216144512, 76029228800, 75837261312, 75640242048, 75438171008, 75231048192,
  75018873600, 74801647232, 74579369088, 74352039168, 74119657472, 73882224000, 73639738752, 73392201728, 73139612928, 72881972352,
  72619280000, 72351535872, 72078739968, 71800892288, 71517992832, 71230041600, 70937038592, 70638983808, 70335877248, 70027718912,
  69714508800, 69396246912, 69072933248, 68744567808, 68411150592, 68072681600, 67729160832, 67380588288, 67026963968, 66668287872,
  66304560000, 65935780352, 65561948928, 65183065728, 64799130752, 64410144000, 64016105472, 63617015168, 63212873088, 62803679232,
  62389433600, 61970136192, 61545787008, 61116386048, 60681933312, 60242428800, 59797872512, 59348264448, 58893604608, 58433892992,
  57969129600, 57499314432, 57024447488, 56544528768, 56059558272, 55569536000, 55074461952, 54574336128, 54069158528, 53558929152,
  53043648000, 52523315072, 51997930368, 51467493888, 50932005632, 50391465600, 49845873792, 49295230208, 48739534848, 48178787712,
  47612988800, 47042138112, 46466235648, 45885281408, 45299275392, 44708217600, 44112108032, 43510946688, 42904733568, 42293468672,
  41677152000, 41055783552, 40429363328, 39797891328, 39161367552, 38519792000, 37873164672, 37221485568, 36564754688, 35902972032,
  35236137600, 34564251392, 33887313408, 33205323648, 32518282112, 31826188800, 31129043712, 30426846848, 29719598208, 29007297792,
  28289945600, 27567541632, 26840085888, 26107578368, 25370019072, 24627408000, 23879745152, 23127030528, 22369264128, 21606445952,
  20838576000, 20065654272, 19287680768, 18504655488, 17716578432, 16923449600, 16125268992, 15322036608, 14513752448, 13700416512,
  12882028800, 12058589312, 11230098048, 10396555008, 9557960192, 8714313600, 7865615232, 7011865088, 6153063168, 5289209472,
  4420304000, 3546346752, 2667337728, 1783276928, 894164352, 0]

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
[0, 128903176, 257085504, 384547145, 511288265, 637309034, 762609626, 887190220, 1011050997, 1134192146,
  1256613870, 1378316371, 1499299855, 1619564527, 1739110593, 1857938259, 1976047731, 2093439215, 2210112920, 2326069054,
  2441307823, 2555829430, 2669634076, 2782721959, 2895093273, 3006748210, 3117686958, 3227909699, 3337416611, 3446207868,
  3554283638, 3661644083, 3768289359, 3874219616, 3979435000, 4083935650, 4187721698, 4290793266, 4393150467, 4494793405,
  4595722176, 4695936864, 4795437544, 4894224279, 4992297120, 5089656107, 5186301268, 5282232617, 5377450155, 5471953870,
  5565743737, 5658819712, 5751181738, 5842829740, 5933763627, 6023983290, 6113488602, 6202279418, 6290355571, 6377716875,
  6464363123, 6550294086, 6635509513, 6720009128, 6803792630, 6886859695, 6969209970, 7050843075, 7131758603, 7211956115,
  7291435144, 7370195189, 7448235716, 7525556156, 7602155903, 7678034312, 7753190699, 7827624337, 7901334454, 7974320234,
  8046580811, 8118115268, 8188922634, 8259001881, 8328351919, 8396971595, 8464859686, 8532014897, 8598435853, 8664121094,
  8729069070, 8793278129, 8856746510, 8919472332, 8981453578, 9042688078, 9103173488, 9162907253, 9221891497, 9280128387,
  9337619971, 9394368135, 9450374813, 9505641900, 9560171975, 9613966256, 9667026570, 9719354706, 9770952416, 9821821415,
  9871963380, 9921379952, 9970072733, 10018043242, 10065293008, 10111823521, 10157636233, 10202732559, 10247113876, 10290781475,
  10333736657, 10375980684, 10417514780, 10458340131, 10498457834, 10537868997, 10576574689, 10614575941, 10651873742, 10688469043,
  10724362754, 10759555746, 10794048795, 10827842691, 10860938183, 10893335978, 10925036742, 10956041099, 10986350305, 11015966134,
  11044888951, 11073119191, 11100657131, 11127503002, 11153657110, 11179119596, 11203890555, 11227970768, 11251360230, 11274058889,
  11296066645, 11317383350, 11338008806, 11357942765, 11377185061, 11395735342, 11413593206, 11430758196, 11447229941, 11463007874,
  11478091373, 11492479904, 11506172728, 11519169492, 11531469485, 11543071783, 11553975400, 11564179287, 11573682330, 11582483509,
  11590581573, 11597975203, 11604663008, 11610643524, 11615915386, 11620476978, 11624326604, 11627462489, 11629883037, 11631586442,
  11632570407, 11632832966, 11632371963, 11631184975, 11629269796, 11626623773, 11623244547, 11619129205, 11614275019, 11608679060,
  11602338263, 11595249462, 11587409331, 11578814372, 11569460968, 11559345350, 11548463588, 11536811601, 11524385089, 11511179756,
  11497190912, 11482413659, 11466842878, 11450473215, 11433299064, 11415314554, 11396513526, 11376889519, 11356435741, 11335145134,
  11313010141, 11290022789, 11266174649, 11241456793, 11215859741, 11189373404, 11161987013, 11133689071, 11104467160, 11074307874,
  11043196662, 11011117627, 10978053283, 10943984189, 10908888501, 10872741308, 10835512914, 10797808871, 10759637103, 10720984229,
  10681831266, 10642186155, 10602046016, 10561501543, 10520378437, 10478756983, 10436634170, 10394006944, 10350872211, 10307226832,
  10263067626, 10218391366, 10173188878, 10127462748, 10081209609, 10034426043, 9987108584, 9939253711, 9890851663, 9841905011,
  9792410075, 9742363129, 9691760365, 9640591461, 9588858976, 9536558946, 9483687315, 9430239975, 9376212751, 9321601399,
  9266401604, 9210602051, 9154205213, 9097206552, 9039601450, 8981385206, 8922553039, 8863187855, 8803358032, 8742882231,
  8681770065, 8620001255, 8557570301, 8494486990, 8430730234, 8366294239, 8301268122, 8235550691, 8169135765, 8102017068,
  8034188163, 7965642494, 7896373383, 7826391128, 7755671567, 7684207578, 7611991845, 7539034922, 7465311130, 7390812678,
  7315550275, 7239496983, 7162701995, 7085118452, 7006718098, 6927491928, 6847430665, 6766524812, 6684785479, 6602181754,
  6518703357, 6434339746, 6349080042, 6262935555, 6175872272, 6087878337, 5998941561, 5909083686, 5818275561, 5726451804,
  5633652964, 5539852567, 5445013499, 5349161620, 5252236769, 5154274370, 5055200027, 4955034942, 4853750323, 4751325347,
  4647744105, 4542982323, 4437014523, 4329821809, 4221380546, 4111666234, 4000655149, 3888314981, 3774641692, 3659579952,
  3543097932, 3425162074, 3305736644, 3184783447, 3062262703, 2938130858, 2812342486, 2684848248, 2555606697, 2424545971,
  2291604270, 2156714566, 2019803338, 1880789896, 1739585814, 1596092531, 1450204487, 1301790587, 1150709867, 996800223,
  839872071, 679702889, 516021017, 348494676, 176703401, 0]

private def eVec130 : List Nat :=
[0, 15301055, 30490653, 45568297, 60533507, 75385815, 90124769, 104749929, 119260868, 133657174,
  147938447, 162104300, 176154360, 190088264, 203905664, 217606224, 231189618, 244655533, 258003669, 271233736,
  284345456, 297338562, 310212799, 322967921, 335603695, 348119898, 360516317, 372792749, 384949003, 396984895,
  408900254, 420694917, 432368732, 443921555, 455353251, 466663697, 477852777, 488920383, 499866418, 510690793,
  521393427, 531974248, 542433191, 552770202, 562985232, 573078242, 583049200, 592898081, 602624870, 612229558,
  621712141, 631072626, 640311027, 649427361, 658421656, 667293946, 676044270, 684672676, 693179216, 701563950,
  709826944, 717968270, 725988007, 733886238, 741663054, 749318551, 756852830, 764265999, 771558169, 778729461,
  785779996, 792709904, 799519319, 806208379, 812777229, 819226018, 825554899, 831764032, 837853578, 843823706,
  849674588, 855406401, 861019325, 866513546, 871889254, 877146641, 882285905, 887307249, 892210876, 896996997,
  901665825, 906217575, 910652469, 914970730, 919172586, 923258267, 927228007, 931082043, 934821265, 938446558,
  941958796, 945358850, 948647583, 951825850, 954894502, 957854382, 960706327, 963451166, 966089725, 968622819,
  971051261, 973375855, 975597401, 977716691, 979734512, 981651644, 983468861, 985186933, 986806621, 988328684,
  989753871, 991082928, 992316594, 993455604, 994500685, 995452559, 996311944, 997079552, 997756088, 998342252,
  998838741, 999246243, 999565443, 999797021, 999941650, 1000000000, 999972734, 999860510, 999663983, 999383800,
  999020605, 998575037, 998047729, 997439310, 996750405, 995981631, 995133604, 994206933, 993202223, 992120075,
  990961084, 989725841, 988414933, 987028941, 985568444, 984034014, 982426221, 980745628, 978992795, 977168279,
  975272630, 973306396, 971270120, 969164340, 966989592, 964746405, 962435307, 960056819, 957611459, 955099744,
  952522182, 949879280, 947171541, 944399464, 941563543, 938664270, 935702132, 932677613, 929591192, 926443345,
  923234546, 919965262, 916635960, 913247101, 909799142, 906292539, 902727743, 899105202, 895425359, 891688655,
  887895528, 884046412, 880141737, 876181931, 872167418, 868098619, 863975951, 859799829, 855570664, 851288864,
  846954833, 842568974, 838131685, 833643362, 829104398, 824515181, 819876099, 815187536, 810449871, 805663482,
  800828745, 795946030, 791015708, 786038145, 781013703, 775942744, 770825625, 765662701, 760454325, 755200846,
  749902612, 744559966, 739173250, 733742803, 728268962, 722752060, 717192429, 711632798, 706073167, 700513536,
  694953905, 689394274, 683834643, 678275012, 672715381, 667155750, 661596119, 656036488, 650476857, 644917226,
  639357595, 633797964, 628238333, 622678702, 617119071, 611559440, 605999809, 600440178, 594880547, 589320916,
  583761285, 578201654, 572642023, 567082392, 561522761, 555963130, 550403499, 544843868, 539284237, 533724606,
  528164975, 522605344, 517045713, 511486082, 505926451, 500366820, 494807189, 489247558, 483687927, 478128296,
  472568665, 467009034, 461449403, 455889772, 450330141, 444770510, 439210879, 433651248, 428091617, 422531986,
  416972355, 411412724, 405853093, 400293462, 394733831, 389174200, 383614569, 378054938, 372495307, 366935676,
  361376045, 355816414, 350256783, 344697152, 339137521, 333577890, 328018259, 322458628, 316898997, 311339366,
  305779735, 300220104, 294660473, 289100842, 283541211, 277981580, 272421949, 266862318, 261302687, 255743056,
  250183425, 244623794, 239064163, 233504532, 227944901, 222385270, 216825639, 211266008, 205706377, 200146746,
  194587115, 189027484, 183467853, 177908222, 172348591, 166788960, 161229328, 155669696, 150110064, 144550432,
  138990800, 133431168, 127871536, 122311904, 116752272, 111192640, 105633008, 100073376, 94513744, 88954112,
  83394480, 77834848, 72275216, 66715584, 61155952, 55596320, 50036688, 44477056, 38917424, 33357792,
  27798160, 22238528, 16678896, 11119264, 5559632, 0]

private def u130 : List Nat :=
[0, 128903177, 257085505, 384547146, 511288266, 637309035, 762609627, 887190221, 1011050998, 1134192147,
  1256613871, 1378316372, 1499299856, 1619564528, 1739110594, 1857938260, 1976047732, 2093439216, 2210112921, 2326069055,
  2441307824, 2555829431, 2669634077, 2782721960, 2895093274, 3006748211, 3117686959, 3227909700, 3337416612, 3446207869,
  3554283639, 3661644084, 3768289360, 3874219617, 3979435001, 4083935651, 4187721699, 4290793267, 4393150468, 4494793406,
  4595722177, 4695936865, 4795437545, 4894224280, 4992297121, 5089656108, 5186301269, 5282232618, 5377450156, 5471953871,
  5565743738, 5658819713, 5751181739, 5842829741, 5933763628, 6023983291, 6113488603, 6202279419, 6290355572, 6377716876,
  6464363124, 6550294087, 6635509514, 6720009129, 6803792631, 6886859696, 6969209971, 7050843076, 7131758604, 7211956116,
  7291435145, 7370195190, 7448235717, 7525556157, 7602155904, 7678034313, 7753190700, 7827624338, 7901334455, 7974320235,
  8046580812, 8118115269, 8188922635, 8259001882, 8328351920, 8396971596, 8464859687, 8532014898, 8598435854, 8664121095,
  8729069071, 8793278130, 8856746511, 8919472333, 8981453579, 9042688079, 9103173489, 9162907254, 9221891498, 9280128388,
  9337619972, 9394368136, 9450374814, 9505641901, 9560171976, 9613966257, 9667026571, 9719354707, 9770952417, 9821821416,
  9871963381, 9921379953, 9970072734, 10018043243, 10065293009, 10111823522, 10157636234, 10202732560, 10247113877, 10290781476,
  10333736658, 10375980685, 10417514781, 10458340132, 10498457835, 10537868998, 10576574690, 10614575942, 10651873743, 10688469044,
  10724362755, 10759555747, 10794048796, 10827842692, 10860938184, 10893335979, 10925036743, 10956041100, 10986350306, 11015966135,
  11044888952, 11073119192, 11100657132, 11127503003, 11153657111, 11179119597, 11203890556, 11227970769, 11251360231, 11274058890,
  11296066646, 11317383351, 11338008807, 11357942766, 11377185062, 11395735343, 11413593207, 11430758197, 11447229942, 11463007875,
  11478091374, 11492479905, 11506172729, 11519169493, 11531469486, 11543071784, 11553975401, 11564179288, 11573682331, 11582483510,
  11590581574, 11597975204, 11604663009, 11610643525, 11615915387, 11620476979, 11624326605, 11627462490, 11629883038, 11631586443,
  11632570408, 11632832967, 11632371964, 11631184976, 11629269797, 11626623774, 11623244548, 11619129206, 11614275020, 11608679061,
  11602338264, 11595249463, 11587409332, 11578814373, 11569460969, 11559345351, 11548463589, 11536811602, 11524385090, 11511179757,
  11497190913, 11482413660, 11466842879, 11450473216, 11433299065, 11415314555, 11396513527, 11376889520, 11356435742, 11335145135,
  11313010142, 11290022790, 11266174650, 11241456794, 11215859742, 11189373405, 11161987014, 11133689072, 11104467161, 11074307875,
  11043196663, 11011117628, 10978053284, 10943984190, 10908888502, 10872741309, 10835512915, 10797808872, 10759637104, 10720984230,
  10681831267, 10642186156, 10602046017, 10561501544, 10520378438, 10478756984, 10436634171, 10394006945, 10350872212, 10307226833,
  10263067627, 10218391367, 10173188879, 10127462749, 10081209610, 10034426044, 9987108585, 9939253712, 9890851664, 9841905012,
  9792410076, 9742363130, 9691760366, 9640591462, 9588858977, 9536558947, 9483687316, 9430239976, 9376212752, 9321601400,
  9266401605, 9210602052, 9154205214, 9097206553, 9039601451, 8981385207, 8922553040, 8863187856, 8803358033, 8742882232,
  8681770066, 8620001256, 8557570302, 8494486991, 8430730235, 8366294240, 8301268123, 8235550692, 8169135766, 8102017069,
  8034188164, 7965642495, 7896373384, 7826391129, 7755671568, 7684207579, 7611991846, 7539034923, 7465311131, 7390812679,
  7315550276, 7239496984, 7162701996, 7085118453, 7006718099, 6927491929, 6847430666, 6766524813, 6684785480, 6602181755,
  6518703358, 6434339747, 6349080043, 6262935556, 6175872273, 6087878338, 5998941562, 5909083687, 5818275562, 5726451805,
  5633652965, 5539852568, 5445013500, 5349161621, 5252236770, 5154274371, 5055200028, 4955034943, 4853750324, 4751325348,
  4647744106, 4542982324, 4437014524, 4329821810, 4221380547, 4111666235, 4000655150, 3888314982, 3774641693, 3659579953,
  3543097933, 3425162075, 3305736645, 3184783448, 3062262704, 2938130859, 2812342487, 2684848249, 2555606698, 2424545972,
  2291604271, 2156714567, 2019803339, 1880789897, 1739585815, 1596092532, 1450204488, 1301790588, 1150709868, 996800224,
  839872072, 679702890, 516021018, 348494677, 176703402, 0]

private def c172_m0 : List Nat :=
[0, 107262086, 213919109, 319970078, 425413953, 530249641, 634475992, 738091794, 841095767, 943486557,
  1045262728, 1146422750, 1246964986, 1346887672, 1446192176, 1544879846, 1642952014, 1740409994, 1837255440, 1933490155,
  2029115382, 2124132347, 2218542233, 2312346230, 2405545511, 2498141230, 2590134525, 2681526489, 2772318225, 2862510816,
  2952105328, 3041102809, 3129504263, 3217310651, 3304522967, 3391142242, 3477169380, 3562605242, 3647450778, 3731706894,
  3815374505, 3898454646, 3980948139, 4062855759, 4144178292, 4224916561, 4305071315, 4384643283, 4463633176, 4542041687,
  4619869490, 4697117269, 4773785691, 4849875373, 4925386912, 5000320918, 5074677982, 5148458737, 5221663734, 5294293411,
  5366348250, 5437828712, 5508735785, 5579069435, 5648830098, 5718018187, 5786634097, 5854678201, 5922150853, 5989052386,
  6055383112, 6121143288, 6186333185, 6250953052, 6315003117, 6378483586, 6441394644, 6503736419, 6565509051, 6626712659,
  6687347340, 6747413168, 6806910156, 6865838332, 6924197701, 6981988244, 7039209919, 7095862659, 7151946373, 7207460945,
  7262406196, 7316781959, 7370588045, 7423824236, 7476490290, 7528585938, 7580111395, 7631067272, 7681453121, 7731268554,
  7780513067, 7829186126, 7877287258, 7924815870, 7971771338, 8018153560, 8063961847, 8109195477, 8153853696, 8197935717,
  8241440720, 8284367850, 8326716317, 8368485195, 8409673523, 8450280301, 8490304598, 8529745338, 8568601406, 8606871756,
  8644555192, 8681650810, 8718157438, 8754073748, 8789398367, 8824129875, 8858266807, 8891807768, 8924751194, 8957095469,
  8988838926, 9019979843, 9050516574, 9080447286, 9109770086, 9138483022, 9166584280, 9194071885, 9220943496, 9247197019,
  9272830219, 9297840658, 9322226063, 9345983823, 9369111549, 9391606433, 9413465807, 9434686850, 9455266636, 9475202164,
  9494490309, 9513127816, 9531111339, 9548437413, 9565102450, 9581102747, 9596434432, 9611093633, 9625076178, 9638377734,
  9650993798, 9662919684, 9674150512, 9684681198, 9694506433, 9703620676, 9712018130, 9719692789, 9726638264, 9732847843,
  9738314462, 9743030670, 9746988588, 9750179868, 9752595635, 9754226450, 9755062164, 9755091863, 9754303750, 9752684989,
  9750221517, 9746897759, 9742696282, 9737597268, 9731576877, 9725172121, 9718381296, 9711202670, 9703634503, 9695736634,
  9687536308, 9678939105, 9669943222, 9660542570, 9650739575, 9640532377, 9629919095, 9618897830, 9607462273, 9595614876,
  9583353679, 9570676699, 9557581935, 9544062842, 9530112789, 9515738820, 9500948061, 9485719900, 9470047479, 9453947346,
  9437412608, 9420445805, 9403068627, 9385245298, 9366968674, 9348241247, 9329070444, 9309444060, 9289359665, 9268814790,
  9247806959, 9226333651, 9204397420, 9181995718, 9159120791, 9135769983, 9111945882, 9087645799, 9062877655, 9037628067,
  9011878049, 8985635539, 8958897654, 8931755086, 8904033532, 8875813276, 8847091302, 8817864554, 8788129935, 8757884303,
  8727124473, 8695847216, 8664043353, 8631715468, 8598860190, 8565474099, 8531553723, 8497095539, 8462089782, 8426539020,
  8390439568, 8353787697, 8316579595, 8278804935, 8240466273, 8201559641, 8162080978, 8122026172, 8081391043, 8040171344,
  7998362754, 7955953953, 7912947410, 7869338582, 7825122846, 7780295496, 7734851745, 7688874494, 7642432116, 7595343266,
  7547617552, 7499234688, 7450189168, 7400490773, 7350118409, 7299066276, 7247423484, 7195088834, 7142056138, 7088319113,
  7033871314, 6978706178, 6922817019, 6866214128, 6808873333, 6750787505, 6691949319, 6632369321, 6572021822, 6510899022,
  6449011619, 6386332666, 6322911346, 6258700788, 6193672727, 6127818145, 6061127753, 5993592043, 5925222112, 5855987035,
  5785876518, 5714880007, 5642986606, 5570207612, 5496508995, 5421878883, 5346305071, 5269809283, 5192362350, 5113898871,
  5034459374, 4954017366, 4872535710, 4790040243, 4706470780, 4621862721, 4536141644, 4449328723, 4361395138, 4272320034,
  4182087470, 4090673138, 3998051525, 3904203695, 3809105973, 3712733816, 3615063454, 3516062526, 3415726943, 3314001317,
  3210853758, 3106250642, 3000156163, 2892532049, 2783338435, 2672531673, 2560066235, 2445892669, 2329969403, 2212224434,
  2092595804, 1971016307, 1847412215, 1721702604, 1593798771, 1463601831, 1331005832, 1195879203, 1058080381, 917446496,
  773786940, 626877759, 476445145, 322153737, 163575907, 0]

private def c172_out : List Nat :=
[0, 107262085, 213919107, 319970075, 425413949, 530249636, 634475986, 738091787, 841095759, 943486548,
  1045262718, 1146422739, 1246964975, 1346887660, 1446192163, 1544879832, 1642952000, 1740409980, 1837255426, 1933490140,
  2029115367, 2124132331, 2218542216, 2312346212, 2405545492, 2498141211, 2590134505, 2681526469, 2772318204, 2862510794,
  2952105305, 3041102785, 3129504239, 3217310626, 3304522941, 3391142215, 3477169353, 3562605214, 3647450750, 3731706865,
  3815374475, 3898454615, 3980948107, 4062855727, 4144178259, 4224916528, 4305071281, 4384643248, 4463633141, 4542041652,
  4619869454, 4697117233, 4773785654, 4849875335, 4925386874, 5000320880, 5074677943, 5148458697, 5221663693, 5294293369,
  5366348207, 5437828669, 5508735741, 5579069391, 5648830053, 5718018142, 5786634051, 5854678155, 5922150807, 5989052340,
  6055383066, 6121143242, 6186333139, 6250953006, 6315003070, 6378483539, 6441394597, 6503736371, 6565509003, 6626712611,
  6687347292, 6747413119, 6806910106, 6865838281, 6924197649, 6981988192, 7039209866, 7095862605, 7151946319, 7207460891,
  7262406141, 7316781904, 7370587989, 7423824180, 7476490234, 7528585882, 7580111339, 7631067216, 7681453065, 7731268498,
  7780513011, 7829186070, 7877287202, 7924815814, 7971771282, 8018153504, 8063961791, 8109195421, 8153853640, 8197935661,
  8241440664, 8284367794, 8326716261, 8368485139, 8409673467, 8450280245, 8490304542, 8529745282, 8568601350, 8606871700,
  8644555136, 8681650753, 8718157381, 8754073691, 8789398310, 8824129818, 8858266750, 8891807711, 8924751137, 8957095412,
  8988838869, 9019979786, 9050516518, 9080447230, 9109770030, 9138482966, 9166584224, 9194071829, 9220943440, 9247196963,
  9272830163, 9297840602, 9322226007, 9345983767, 9369111493, 9391606378, 9413465752, 9434686795, 9455266581, 9475202109,
  9494490255, 9513127762, 9531111285, 9548437359, 9565102397, 9581102694, 9596434379, 9611093580, 9625076125, 9638377681,
  9650993745, 9662919631, 9674150459, 9684681145, 9694506381, 9703620624, 9712018078, 9719692737, 9726638212, 9732847791,
  9738314410, 9743030618, 9746988537, 9750179817, 9752595585, 9754226400, 9755062114, 9755091813, 9754303701, 9752684941,
  9750221469, 9746897711, 9742696234, 9737597220, 9731576829, 9725172073, 9718381248, 9711202622, 9703634455, 9695736586,
  9687536261, 9678939059, 9669943176, 9660542525, 9650739530, 9640532332, 9629919050, 9618897785, 9607462229, 9595614833,
  9583353636, 9570676657, 9557581893, 9544062800, 9530112748, 9515738779, 9500948020, 9485719860, 9470047440, 9453947307,
  9437412570, 9420445768, 9403068590, 9385245261, 9366968637, 9348241210, 9329070407, 9309444023, 9289359628, 9268814754,
  9247806923, 9226333615, 9204397385, 9181995683, 9159120756, 9135769948, 9111945847, 9087645764, 9062877620, 9037628032,
  9011878014, 8985635504, 8958897619, 8931755051, 8904033498, 8875813242, 8847091268, 8817864521, 8788129902, 8757884270,
  8727124440, 8695847183, 8664043320, 8631715436, 8598860159, 8565474068, 8531553692, 8497095509, 8462089752, 8426538991,
  8390439540, 8353787669, 8316579567, 8278804908, 8240466246, 8201559614, 8162080951, 8122026145, 8081391017, 8040171318,
  7998362728, 7955953928, 7912947386, 7869338559, 7825122823, 7780295473, 7734851722, 7688874471, 7642432093, 7595343243,
  7547617529, 7499234665, 7450189145, 7400490750, 7350118386, 7299066253, 7247423461, 7195088811, 7142056115, 7088319090,
  7033871291, 6978706155, 6922816997, 6866214106, 6808873312, 6750787484, 6691949298, 6632369300, 6572021801, 6510899001,
  6449011599, 6386332646, 6322911326, 6258700769, 6193672708, 6127818126, 6061127734, 5993592024, 5925222093, 5855987017,
  5785876501, 5714879990, 5642986590, 5570207596, 5496508980, 5421878869, 5346305057, 5269809269, 5192362336, 5113898857,
  5034459360, 4954017352, 4872535696, 4790040229, 4706470767, 4621862709, 4536141633, 4449328713, 4361395128, 4272320024,
  4182087460, 4090673128, 3998051515, 3904203685, 3809105963, 3712733807, 3615063445, 3516062517, 3415726934, 3314001309,
  3210853751, 3106250635, 3000156157, 2892532043, 2783338429, 2672531667, 2560066229, 2445892664, 2329969399, 2212224430,
  2092595801, 1971016304, 1847412213, 1721702602, 1593798770, 1463601830, 1331005831, 1195879202, 1058080380, 917446495,
  773786939, 626877759, 476445145, 322153737, 163575907, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 355 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 225 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 64780188 65282360 1000000 tailC_130_1024 225 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 129048280714 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    129048280714 * 502172 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 355, (runPrimalTours 355 130 1024 40 (gsInitList180 355)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 355) (b := 130) (epsP := 1024) (s_sub_b := 225) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 64780188) (bp := 65282360) (p := 502172) (q := 1000000)
    (D := 1000000000) (A := 129048280714) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 355 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 183) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 355 172 44000 1 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 183) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 355 172 44000 15 u130 = c172_out := by
  have ha0 : runPrimalTours 355 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 355 172 44000 15 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 355 172 44000 t u130) (show (15 : Nat) = 14 + 1 from rfl)).trans
      ((runPrimalTours_add 355 172 44000 14 1 u130).trans
        ((congrArg (runPrimalTours 355 172 44000 1) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 355 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 355 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 107262084 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 355 W14_D_FIN W14_EPS_172 (runCone 355 w14OuterCone c172_out) = 107262084 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 107262084 D24 (24450712 * 24450712) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 355 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 355 355 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 355 355 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 355, (gsSchedUQ24_180 355 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 355 w14OuterStages = (runPrimalTours 355 172 W14_EPS_172 15 (runPrimalTours 355 130 W14_EPS_PRE 40 (gsInitList180 355))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 355 w14OuterStages = (runPrimalTours 355 172 44000 15 (runPrimalTours 355 130 1024 40 (gsInitList180 355))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 15 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 355 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 355) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 355) (le_refl 355)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 355) (le_refl 355)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 107262084 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 355 W14_D_FIN W14_EPS_172
            (runCone 355 w14OuterCone (gsSchedUQ24_180 355 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 355 W14_D_FIN W14_EPS_172 (runCone 355 w14OuterCone c172_out) := hmono_n
      _ = 107262084 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((107262084 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((24450712 * 24450712 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
