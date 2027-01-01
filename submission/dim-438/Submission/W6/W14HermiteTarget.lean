import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 438` Hermite Multiplier (`gamma = 499368 / 10000 = 49.936800`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x21` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `131222885` (`gamma_exact = 49.936227 <= 49.936800`).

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
def W14_GAMMA_NUM : Nat := 499368
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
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
[0, 1103813056, 2202574336, 3296283840, 4384941568, 5468547520, 6547101696, 7620604096, 8689054720, 9752453568,
  10810800640, 11864095936, 12912339456, 13955531200, 14993671168, 16026759360, 17054795776, 18077780416, 19095713280, 20108594368,
  21116423680, 22119201216, 23116926976, 24109600960, 25097223168, 26079793600, 27057312256, 28029779136, 28997194240, 29959557568,
  30916869120, 31869128896, 32816336896, 33758493120, 34695597568, 35627650240, 36554651136, 37476600256, 38393497600, 39305343168,
  40212136960, 41113878976, 42010569216, 42902207680, 43788794368, 44670329280, 45546812416, 46418243776, 47284623360, 48145951168,
  49002227200, 49853451456, 50699623936, 51540744640, 52376813568, 53207830720, 54033796096, 54854709696, 55670571520, 56481381568,
  57287139840, 58087846336, 58883501056, 59674104000, 60459655168, 61240154560, 62015602176, 62785998016, 63551342080, 64311634368,
  65066874880, 65817063616, 66562200576, 67302285760, 68037319168, 68767300800, 69492230656, 70212108736, 70926935040, 71636709568,
  72341432320, 73041103296, 73735722496, 74425289920, 75109805568, 75789269440, 76463681536, 77133041856, 77797350400, 78456607168,
  79110812160, 79759965376, 80404066816, 81043116480, 81677114368, 82306060480, 82929954816, 83548797376, 84162588160, 84771327168,
  85375014400, 85973649856, 86567233536, 87155765440, 87739245568, 88317673920, 88891050496, 89459375296, 90022648320, 90580869568,
  91134039040, 91682156736, 92225222656, 92763236800, 93296199168, 93824109760, 94346968576, 94864775616, 95377530880, 95885234368,
  96387886080, 96885486016, 97378034176, 97865530560, 98347975168, 98825368000, 99297709056, 99764998336, 100227235840, 100684421568,
  101136555520, 101583637696, 102025668096, 102462646720, 102894573568, 103321448640, 103743271936, 104160043456, 104571763200, 104978431168,
  105380047360, 105776611776, 106168124416, 106554585280, 106935994368, 107312351680, 107683657216, 108049910976, 108411112960, 108767263168,
  109118361600, 109464408256, 109805403136, 110141346240, 110472237568, 110798077120, 111118864896, 111434600896, 111745285120, 112050917568,
  112351498240, 112647027136, 112937504256, 113222929600, 113503303168, 113778624960, 114048894976, 114314113216, 114574279680, 114829394368,
  115079457280, 115324468416, 115564427776, 115799335360, 116029191168, 116253995200, 116473747456, 116688447936, 116898096640, 117102693568,
  117302238720, 117496732096, 117686173696, 117870563520, 118049901568, 118224187840, 118393422336, 118557605056, 118716736000, 118870815168,
  119019842560, 119163818176, 119302742016, 119436614080, 119565434368, 119689202880, 119807919616, 119921584576, 120030197760, 120133759168,
  120232268800, 120325726656, 120414132736, 120497487040, 120575789568, 120649040320, 120717239296, 120780386496, 120838481920, 120891525568,
  120939517440, 120982457536, 121020345856, 121053182400, 121080967168, 121103700160, 121121381376, 121134010816, 121141588480, 121144114368,
  121141588480, 121134010816, 121121381376, 121103700160, 121080967168, 121053182400, 121020345856, 120982457536, 120939517440, 120891525568,
  120838481920, 120780386496, 120717239296, 120649040320, 120575789568, 120497487040, 120414132736, 120325726656, 120232268800, 120133759168,
  120030197760, 119921584576, 119807919616, 119689202880, 119565434368, 119436614080, 119302742016, 119163818176, 119019842560, 118870815168,
  118716736000, 118557605056, 118393422336, 118224187840, 118049901568, 117870563520, 117686173696, 117496732096, 117302238720, 117102693568,
  116898096640, 116688447936, 116473747456, 116253995200, 116029191168, 115799335360, 115564427776, 115324468416, 115079457280, 114829394368,
  114574279680, 114314113216, 114048894976, 113778624960, 113503303168, 113222929600, 112937504256, 112647027136, 112351498240, 112050917568,
  111745285120, 111434600896, 111118864896, 110798077120, 110472237568, 110141346240, 109805403136, 109464408256, 109118361600, 108767263168,
  108411112960, 108049910976, 107683657216, 107312351680, 106935994368, 106554585280, 106168124416, 105776611776, 105380047360, 104978431168,
  104571763200, 104160043456, 103743271936, 103321448640, 102894573568, 102462646720, 102025668096, 101583637696, 101136555520, 100684421568,
  100227235840, 99764998336, 99297709056, 98825368000, 98347975168, 97865530560, 97378034176, 96885486016, 96387886080, 95885234368,
  95377530880, 94864775616, 94346968576, 93824109760, 93296199168, 92763236800, 92225222656, 91682156736, 91134039040, 90580869568,
  90022648320, 89459375296, 88891050496, 88317673920, 87739245568, 87155765440, 86567233536, 85973649856, 85375014400, 84771327168,
  84162588160, 83548797376, 82929954816, 82306060480, 81677114368, 81043116480, 80404066816, 79759965376, 79110812160, 78456607168,
  77797350400, 77133041856, 76463681536, 75789269440, 75109805568, 74425289920, 73735722496, 73041103296, 72341432320, 71636709568,
  70926935040, 70212108736, 69492230656, 68767300800, 68037319168, 67302285760, 66562200576, 65817063616, 65066874880, 64311634368,
  63551342080, 62785998016, 62015602176, 61240154560, 60459655168, 59674104000, 58883501056, 58087846336, 57287139840, 56481381568,
  55670571520, 54854709696, 54033796096, 53207830720, 52376813568, 51540744640, 50699623936, 49853451456, 49002227200, 48145951168,
  47284623360, 46418243776, 45546812416, 44670329280, 43788794368, 42902207680, 42010569216, 41113878976, 40212136960, 39305343168,
  38393497600, 37476600256, 36554651136, 35627650240, 34695597568, 33758493120, 32816336896, 31869128896, 30916869120, 29959557568,
  28997194240, 28029779136, 27057312256, 26079793600, 25097223168, 24109600960, 23116926976, 22119201216, 21116423680, 20108594368,
  19095713280, 18077780416, 17054795776, 16026759360, 14993671168, 13955531200, 12912339456, 11864095936, 10810800640, 9752453568,
  8689054720, 7620604096, 6547101696, 5468547520, 4384941568, 3296283840, 2202574336, 1103813056, 0]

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
[0, 158507772, 316296660, 473366703, 629717939, 785350406, 940264141, 1094459180, 1247935559, 1400693312,
  1552732471, 1704053068, 1854655134, 2004538696, 2153703781, 2302150413, 2449878615, 2596888408, 2743179808, 2888752831,
  3033607489, 3177743791, 3321161744, 3463861349, 3605842606, 3747105510, 3887650052, 4027476218, 4166583991, 4304973348,
  4442644262, 4579596699, 4715830620, 4851345981, 4986142731, 5120220811, 5253580157, 5386220697, 5518142351, 5649345031,
  5779828639, 5909593070, 6038638207, 6166963924, 6294570084, 6421456538, 6547623124, 6673069668, 6797795981, 6921801860,
  7045087083, 7167651413, 7289494629, 7410616530, 7531016930, 7650695662, 7769652572, 7887887525, 8005400404, 8122191104,
  8238259534, 8353605618, 8468229293, 8582130512, 8695309239, 8807765451, 8919499139, 9030510305, 9140798963, 9250365137,
  9359208864, 9467330190, 9574729172, 9681405877, 9787360380, 9892592766, 9997103129, 10100891571, 10203958202, 10306303140,
  10407926509, 10508828441, 10609009074, 10708468553, 10807207028, 10905224656, 11002521597, 11099098017, 11194954086, 11290089978,
  11384505872, 11478201948, 11571178397, 11663435420, 11754973221, 11845792005, 11935891977, 12025273343, 12113936309, 12201881081,
  12289107865, 12375616870, 12461408304, 12546482372, 12630839279, 12714479225, 12797402408, 12879609022, 12961099259, 13041873307,
  13121931348, 13201273560, 13279900117, 13357811187, 13435006931, 13511487507, 13587253064, 13662303748, 13736639698, 13810261046,
  13883167913, 13955360414, 14026838652, 14097602722, 14167652710, 14236988690, 14305610725, 14373518866, 14440713153, 14507193614,
  14572960263, 14638013101, 14702352116, 14765977282, 14828888557, 14891085882, 14952569184, 15013338371, 15073393334, 15132733946,
  15191360061, 15249271514, 15306468118, 15362949666, 15418715929, 15473766655, 15528101569, 15581720371, 15634622736, 15686808311,
  15738276716, 15789027544, 15839060356, 15888374684, 15936970029, 15984845856, 16032001596, 16078436643, 16124150352, 16169142039,
  16213410977, 16256956394, 16299777473, 16341873350, 16383243107, 16423885773, 16463800320, 16502985658, 16541440634, 16579164025,
  16616154536, 16652410792, 16687931333, 16722714609, 16756758968, 16790062649, 16822623771, 16854440316, 16885510116, 16915830826,
  16945399891, 16974219435, 17002291625, 17029618509, 17056201973, 17082043950, 17107146337, 17131511712, 17155141293, 17178036907,
  17200200343, 17221633353, 17242337652, 17262314917, 17281566788, 17300094868, 17317900677, 17334985743, 17351351556, 17366999568,
  17381931194, 17396147811, 17409650710, 17422441191, 17434520518, 17445889914, 17456550565, 17466503568, 17475750031, 17484291023,
  17492127574, 17499260675, 17505691275, 17511420286, 17516448578, 17520776927, 17524406123, 17527336915, 17529570010, 17531106074,
  17531945730, 17532090236, 17531541365, 17530299481, 17528365021, 17525738260, 17522419431, 17518408839, 17513706625, 17508312884,
  17502228396, 17495453157, 17487987115, 17479830171, 17470982175, 17461442930, 17451212189, 17440289785, 17428675366, 17416368530,
  17403368820, 17389675864, 17375289097, 17360207896, 17344431726, 17327959850, 17310791914, 17292927206, 17274364803, 17255103720,
  17235142907, 17214481250, 17193117729, 17171051093, 17148280023, 17124803128, 17100618944, 17075726106, 17050122998, 17023807924,
  16996779109, 16969034957, 16940573661, 16911392926, 16881490785, 16850865082, 16819513394, 16787433515, 16754622792, 16721078866,
  16686798824, 16651779938, 16616019279, 16579513782, 16542260281, 16504255450, 16465495790, 16425977686, 16385697368, 16344650906,
  16302834218, 16260243006, 16216872973, 16172719429, 16127777476, 16082041995, 16035507632, 15988168780, 15940019570, 15891053842,
  15841265134, 15790646655, 15739191347, 15686891654, 15633739602, 15579726762, 15524844206, 15469082453, 15412431416, 15354880325,
  15296417683, 15237031072, 15176707086, 15115431174, 15053187439, 14989958395, 14925724601, 14860464213, 14794152320, 14726759226,
  14658890483, 14590554015, 14521736441, 14452418778, 14382608967, 14312304127, 14241594954, 14170307148, 14098520994, 14026233481,
  13953441555, 13880142122, 13806332043, 13732008137, 13657167177, 13581799988, 13505909158, 13429491319, 13352543053, 13275060893,
  13197041320, 13118474571, 13039363219, 12959703583, 12879491937, 12798724473, 12717390869, 12635493684, 12553028954, 12469992623,
  12386380583, 12302188659, 12217412607, 12132048112, 12046083859, 11959522321, 11872358960, 11784589157, 11696208213, 11607211345,
  11517681460, 11427686937, 11337046436, 11245769570, 11153836060, 11061240406, 10967992395, 10874070939, 10779470244, 10684279427,
  10588397296, 10491817670, 10394534273, 10296540668, 10197830299, 10098396488, 9998249533, 9897365272, 9795736583, 9693356149,
  9590234526, 9486346034, 9381682882, 9276255779, 9170037787, 9063078099, 8955329856, 8846764802, 8737373932, 8627147969,
  8516077416, 8404173383, 8291404958, 8177761861, 8063233550, 7947809146, 7831499959, 7714271976, 7596113341, 7477011865,
  7356989290, 7236016465, 7114028008, 6991064468, 6867099371, 6742095603, 6616079023, 6488989471, 6360862372, 6231623329,
  6101293544, 5969844225, 5837254549, 5703508607, 5568582125, 5432449625, 5295092211, 5156486248, 5016607236, 4875431451,
  4732926583, 4589088594, 4443862154, 4297215434, 4149114876, 3999524746, 3848406849, 3695721405, 3541424860, 3385471787,
  3227812849, 3068406598, 2907181172, 2744074771, 2579020367, 2411944439, 2242766297, 2071397515, 1897739532, 1721686788,
  1543108188, 1361862768, 1177788424, 990695572, 800361690, 606515118, 408824077, 206868101, 0]

private def eVec130 : List Nat :=
[0, 11245740, 22438850, 33578952, 44665671, 55698639, 66677491, 77601866, 88471408, 99285768,
  110044597, 120747554, 131394300, 141984503, 152517832, 162993963, 173412577, 183773356, 194075990, 204320170,
  214505595, 224631964, 234698984, 244706364, 254653819, 264541065, 274367826, 284133829, 293838803, 303482483,
  313064609, 322584923, 332043172, 341439108, 350772485, 360043062, 369250603, 378394874, 387475647, 396492697,
  405445801, 414334744, 423159311, 431919292, 440614483, 449244680, 457809686, 466309307, 474743350, 483111630,
  491413963, 499650169, 507820075, 515923515, 523960328, 531930361, 539833467, 547669505, 555438340, 563139842,
  570773889, 578340364, 585839155, 593270158, 600633271, 607928401, 615155459, 622314360, 629405028, 636427389,
  643381375, 650266923, 657083976, 663832481, 670512390, 677123660, 683666252, 690140133, 696545274, 702881649,
  709149239, 715348028, 721478004, 727539161, 733531494, 739455005, 745309700, 751095586, 756812678, 762460992,
  768040549, 773551373, 778993492, 784366939, 789671748, 794907958, 800075612, 805174756, 810205439, 815167712,
  820061632, 824887257, 829644650, 834333876, 838955002, 843508100, 847993243, 852410509, 856759977, 861041731,
  865255854, 869402436, 873481566, 877493338, 881437848, 885315194, 889125477, 892868800, 896545269, 900154990,
  903698076, 907174637, 910584790, 913928650, 917206336, 920417970, 923563675, 926643576, 929657800, 932606475,
  935489734, 938307708, 941060533, 943748345, 946371282, 948929483, 951423091, 953852249, 956217101, 958517795,
  960754477, 962927299, 965036409, 967081962, 969064110, 970983010, 972838818, 974631691, 976361790, 978029274,
  979634306, 981177048, 982657664, 984076321, 985433184, 986728421, 987962201, 989134694, 990246070, 991296500,
  992286159, 993215218, 994083854, 994892241, 995640556, 996328976, 996957680, 997526845, 998036651, 998487280,
  998878912, 999211729, 999485913, 999701648, 999859118, 999958507, 1000000000, 999983783, 999910042, 999778964,
  999590736, 999345799, 999044587, 998687535, 998275071, 997807622, 997285610, 996709456, 996079576, 995396384,
  994660288, 993871697, 993031014, 992138640, 991194973, 990200406, 989155332, 988060139, 986915212, 985720935,
  984477686, 983185843, 981845779, 980457866, 979022470, 977539958, 976010692, 974435032, 972813334, 971145953,
  969433240, 967675543, 965873210, 964026582, 962136001, 960201806, 958224330, 956203908, 954140870, 952035543,
  949888253, 947699323, 945469073, 943197820, 940885881, 938533568, 936141192, 933709060, 931237479, 928726753,
  926177181, 923589064, 920962698, 918298376, 915596391, 912857032, 910080588, 907267343, 904417580, 901531581,
  898609623, 895651984, 892658938, 889630758, 886567713, 883470073, 880338102, 877172065, 873972225, 870738841,
  867472170, 864172471, 860839995, 857474996, 854077724, 850648426, 847187350, 843694739, 840170837, 836615883,
  833030117, 829413777, 825767096, 822090308, 818383646, 814647339, 810881614, 807086698, 803262816, 799410191,
  795529043, 791619592, 787682056, 783716651, 779723590, 775703088, 771655355, 767580600, 763479031, 759350855,
  755196276, 751015497, 746808721, 742576146, 738317971, 734034394, 729725609, 725391811, 721033191, 716649942,
  712242252, 707810309, 703354300, 698874410, 694370822, 689843720, 685293284, 680719693, 676123125, 671503758,
  666861766, 662197324, 657510605, 652801779, 648071016, 643318487, 638544357, 633748793, 628931960, 624094022,
  619256084, 614418146, 609580208, 604742270, 599904332, 595066394, 590228456, 585390518, 580552580, 575714642,
  570876704, 566038766, 561200828, 556362890, 551524952, 546687014, 541849076, 537011138, 532173200, 527335262,
  522497324, 517659386, 512821448, 507983510, 503145572, 498307634, 493469696, 488631758, 483793820, 478955882,
  474117944, 469280006, 464442068, 459604130, 454766192, 449928254, 445090316, 440252378, 435414440, 430576502,
  425738564, 420900626, 416062688, 411224750, 406386812, 401548874, 396710936, 391872998, 387035060, 382197122,
  377359184, 372521246, 367683308, 362845370, 358007432, 353169494, 348331556, 343493618, 338655680, 333817742,
  328979804, 324141866, 319303928, 314465990, 309628052, 304790114, 299952176, 295114238, 290276300, 285438362,
  280600424, 275762486, 270924548, 266086610, 261248672, 256410734, 251572796, 246734858, 241896920, 237058982,
  232221044, 227383106, 222545168, 217707230, 212869292, 208031354, 203193416, 198355478, 193517540, 188679602,
  183841664, 179003726, 174165788, 169327850, 164489912, 159651974, 154814036, 149976098, 145138160, 140300222,
  135462284, 130624346, 125786408, 120948470, 116110532, 111272594, 106434656, 101596718, 96758780, 91920841,
  87082902, 82244963, 77407024, 72569085, 67731146, 62893207, 58055268, 53217329, 48379390, 43541451,
  38703512, 33865573, 29027634, 24189695, 19351756, 14513817, 9675878, 4837939, 0]

private def u130 : List Nat :=
[0, 158507773, 316296661, 473366704, 629717940, 785350407, 940264142, 1094459181, 1247935560, 1400693313,
  1552732472, 1704053069, 1854655135, 2004538697, 2153703782, 2302150414, 2449878616, 2596888409, 2743179809, 2888752832,
  3033607490, 3177743792, 3321161745, 3463861350, 3605842607, 3747105511, 3887650053, 4027476219, 4166583992, 4304973349,
  4442644263, 4579596700, 4715830621, 4851345982, 4986142732, 5120220812, 5253580158, 5386220698, 5518142352, 5649345032,
  5779828640, 5909593071, 6038638208, 6166963925, 6294570085, 6421456539, 6547623125, 6673069669, 6797795982, 6921801861,
  7045087084, 7167651414, 7289494630, 7410616531, 7531016931, 7650695663, 7769652573, 7887887526, 8005400405, 8122191105,
  8238259535, 8353605619, 8468229294, 8582130513, 8695309240, 8807765452, 8919499140, 9030510306, 9140798964, 9250365138,
  9359208865, 9467330191, 9574729173, 9681405878, 9787360381, 9892592767, 9997103130, 10100891572, 10203958203, 10306303141,
  10407926510, 10508828442, 10609009075, 10708468554, 10807207029, 10905224657, 11002521598, 11099098018, 11194954087, 11290089979,
  11384505873, 11478201949, 11571178398, 11663435421, 11754973222, 11845792006, 11935891978, 12025273344, 12113936310, 12201881082,
  12289107866, 12375616871, 12461408305, 12546482373, 12630839280, 12714479226, 12797402409, 12879609023, 12961099260, 13041873308,
  13121931349, 13201273561, 13279900118, 13357811188, 13435006932, 13511487508, 13587253065, 13662303749, 13736639699, 13810261047,
  13883167914, 13955360415, 14026838653, 14097602723, 14167652711, 14236988691, 14305610726, 14373518867, 14440713154, 14507193615,
  14572960264, 14638013102, 14702352117, 14765977283, 14828888558, 14891085883, 14952569185, 15013338372, 15073393335, 15132733947,
  15191360062, 15249271515, 15306468119, 15362949667, 15418715930, 15473766656, 15528101570, 15581720372, 15634622737, 15686808312,
  15738276717, 15789027545, 15839060357, 15888374685, 15936970030, 15984845857, 16032001597, 16078436644, 16124150353, 16169142040,
  16213410978, 16256956395, 16299777474, 16341873351, 16383243108, 16423885774, 16463800321, 16502985659, 16541440635, 16579164026,
  16616154537, 16652410793, 16687931334, 16722714610, 16756758969, 16790062650, 16822623772, 16854440317, 16885510117, 16915830827,
  16945399892, 16974219436, 17002291626, 17029618510, 17056201974, 17082043951, 17107146338, 17131511713, 17155141294, 17178036908,
  17200200344, 17221633354, 17242337653, 17262314918, 17281566789, 17300094869, 17317900678, 17334985744, 17351351557, 17366999569,
  17381931195, 17396147812, 17409650711, 17422441192, 17434520519, 17445889915, 17456550566, 17466503569, 17475750032, 17484291024,
  17492127575, 17499260676, 17505691276, 17511420287, 17516448579, 17520776928, 17524406124, 17527336916, 17529570011, 17531106075,
  17531945731, 17532090237, 17531541366, 17530299482, 17528365022, 17525738261, 17522419432, 17518408840, 17513706626, 17508312885,
  17502228397, 17495453158, 17487987116, 17479830172, 17470982176, 17461442931, 17451212190, 17440289786, 17428675367, 17416368531,
  17403368821, 17389675865, 17375289098, 17360207897, 17344431727, 17327959851, 17310791915, 17292927207, 17274364804, 17255103721,
  17235142908, 17214481251, 17193117730, 17171051094, 17148280024, 17124803129, 17100618945, 17075726107, 17050122999, 17023807925,
  16996779110, 16969034958, 16940573662, 16911392927, 16881490786, 16850865083, 16819513395, 16787433516, 16754622793, 16721078867,
  16686798825, 16651779939, 16616019280, 16579513783, 16542260282, 16504255451, 16465495791, 16425977687, 16385697369, 16344650907,
  16302834219, 16260243007, 16216872974, 16172719430, 16127777477, 16082041996, 16035507633, 15988168781, 15940019571, 15891053843,
  15841265135, 15790646656, 15739191348, 15686891655, 15633739603, 15579726763, 15524844207, 15469082454, 15412431417, 15354880326,
  15296417684, 15237031073, 15176707087, 15115431175, 15053187440, 14989958396, 14925724602, 14860464214, 14794152321, 14726759227,
  14658890484, 14590554016, 14521736442, 14452418779, 14382608968, 14312304128, 14241594955, 14170307149, 14098520995, 14026233482,
  13953441556, 13880142123, 13806332044, 13732008138, 13657167178, 13581799989, 13505909159, 13429491320, 13352543054, 13275060894,
  13197041321, 13118474572, 13039363220, 12959703584, 12879491938, 12798724474, 12717390870, 12635493685, 12553028955, 12469992624,
  12386380584, 12302188660, 12217412608, 12132048113, 12046083860, 11959522322, 11872358961, 11784589158, 11696208214, 11607211346,
  11517681461, 11427686938, 11337046437, 11245769571, 11153836061, 11061240407, 10967992396, 10874070940, 10779470245, 10684279428,
  10588397297, 10491817671, 10394534274, 10296540669, 10197830300, 10098396489, 9998249534, 9897365273, 9795736584, 9693356150,
  9590234527, 9486346035, 9381682883, 9276255780, 9170037788, 9063078100, 8955329857, 8846764803, 8737373933, 8627147970,
  8516077417, 8404173384, 8291404959, 8177761862, 8063233551, 7947809147, 7831499960, 7714271977, 7596113342, 7477011866,
  7356989291, 7236016466, 7114028009, 6991064469, 6867099372, 6742095604, 6616079024, 6488989472, 6360862373, 6231623330,
  6101293545, 5969844226, 5837254550, 5703508608, 5568582126, 5432449626, 5295092212, 5156486249, 5016607237, 4875431452,
  4732926584, 4589088595, 4443862155, 4297215435, 4149114877, 3999524747, 3848406850, 3695721406, 3541424861, 3385471788,
  3227812850, 3068406599, 2907181173, 2744074772, 2579020368, 2411944440, 2242766298, 2071397516, 1897739533, 1721686789,
  1543108189, 1361862769, 1177788425, 990695573, 800361691, 606515119, 408824078, 206868102, 0]

private def c172_m0 : List Nat :=
[0, 131223562, 261858061, 391903610, 521360322, 650228306, 778507671, 906198522, 1033300966, 1159815112,
  1285741066, 1411078932, 1535828810, 1659990795, 1783564981, 1906551456, 2028950305, 2150761611, 2271985454, 2392621908,
  2512671042, 2632132922, 2751007606, 2869295149, 2986995600, 3104109003, 3220635395, 3336574808, 3451927269, 3566692797,
  3680871405, 3794463100, 3907467882, 4019885745, 4131716678, 4242960661, 4353617666, 4463687658, 4573170593, 4682066418,
  4790375073, 4898096489, 5005230586, 5111777276, 5217736462, 5323108035, 5427891878, 5532087862, 5635695848, 5738715688,
  5841147219, 5942990268, 6044244650, 6144910167, 6244986608, 6344473750, 6443371355, 6541679171, 6639396933, 6736524360,
  6833061156, 6929007009, 7024361591, 7119124557, 7213295544, 7306874171, 7399860039, 7492252730, 7584051805, 7675256805,
  7765867250, 7855882638, 7945302443, 8034126115, 8122353079, 8209982733, 8297014449, 8383447569, 8469281406, 8554515242,
  8639148326, 8723179872, 8806609058, 8889435023, 8971656866, 9053273642, 9134284359, 9214687978, 9294483405, 9373669491,
  9452245023, 9530208722, 9607559233, 9684295121, 9760414855, 9835916799, 9910799189, 9985063392, 10058710757, 10131742616,
  10204160282, 10275965410, 10347159803, 10417744703, 10487721337, 10557090887, 10625854544, 10694013481, 10761568852, 10828521795,
  10894873403, 10960624778, 11025777004, 11090331147, 11154288256, 11217649334, 11280415341, 11342587273, 11404166159, 11465152905,
  11525548371, 11585353508, 11644569220, 11703196423, 11761236153, 11818689231, 11875556433, 11931838543, 11987536386, 12042650710,
  12097182245, 12151131701, 12204499771, 12257287130, 12309494462, 12361122433, 12412171660, 12462642741, 12512536286, 12561852885,
  12610593171, 12658757696, 12706346897, 12753361257, 12799801237, 12845667824, 12890960985, 12935681155, 12979828748, 13023404159,
  13066407761, 13108839908, 13150700933, 13191991148, 13232710810, 13272860189, 13312439535, 13351449076, 13389889018, 13427759546,
  13465060787, 13501792882, 13537955951, 13573550089, 13608575371, 13643031810, 13676919434, 13710238248, 13742988233, 13775169347,
  13806781523, 13837824671, 13868298675, 13898203354, 13927538543, 13956304051, 13984499662, 14012125133, 14039180196, 14065665065,
  14091580351, 14116925606, 14141700443, 14165904357, 14189536814, 14212597342, 14235085347, 14257000205, 14278341815, 14299109487,
  14319302499, 14338920098, 14357961497, 14376425875, 14394312377, 14411620214, 14428348460, 14444496153, 14460062294, 14475045951,
  14489446049, 14503261472, 14516491175, 14529133961, 14541188926, 14552654900, 14563530553, 14573814513, 14583505360, 14592601628,
  14601101923, 14609004681, 14616308286, 14623011070, 14629111312, 14634607366, 14639497399, 14643779518, 14647451770, 14650512342,
  14652959259, 14654790179, 14656003009, 14656595514, 14656565256, 14655909962, 14654627021, 14652714044, 14650168223, 14646986890,
  14643167224, 14638706299, 14633601114, 14627848544, 14621445334, 14614388138, 14606673491, 14598297805, 14589257377, 14579548335,
  14569166807, 14558108621, 14546369444, 14533944773, 14520829923, 14507020013, 14492509959, 14477294452, 14461367951, 14444724659,
  14427358570, 14409263296, 14390432124, 14370857990, 14350533443, 14329450605, 14307601127, 14284976134, 14261566188, 14237361138,
  14212350072, 14186521193, 14159861664, 14132357422, 14103992892, 14074750642, 14044610853, 14013549685, 13982104153, 13950272551,
  13918053148, 13885444204, 13852505558, 13819264456, 13785626477, 13751589817, 13717148389, 13682304617, 13647056642, 13611402583,
  13575340541, 13538864208, 13501976035, 13464674061, 13426956305, 13388820765, 13350260895, 13311270066, 13271855320, 13232023784,
  13191754847, 13151041650, 13109900740, 13068325226, 13026317647, 12983899692, 12941035586, 12897718185, 12853949981, 12809738401,
  12765071240, 12719946068, 12674360417, 12628311809, 12581797724, 12534820717, 12487378238, 12439462534, 12391070949, 12342206071,
  12292865211, 12243056290, 12192765925, 12141975130, 12090691843, 12038913181, 11986729837, 11933967507, 11880706474, 11826943723,
  11772676199, 11717900803, 11662614394, 11606813787, 11550495753, 11493651113, 11436282452, 11378386398, 11319959530, 11260998377,
  11201499417, 11141452883, 11080861345, 11019721117, 10958028470, 10895779591, 10832964155, 10769584717, 10705637308, 10641117868,
  10576022285, 10510346380, 10444085904, 10377236537, 10309786960, 10241739641, 10173090037, 10103833524, 10033965397, 9963480869,
  9892462841, 9820979686, 9748850060, 9676083569, 9602659928, 9528573631, 9453834460, 9378421319, 9302328409, 9225644840,
  9148269413, 9070195940, 8991418138, 8911929562, 8831723649, 8750793714, 8669150046, 8586768475, 8503641870, 8419762907,
  8335142132, 8249753856, 8163590279, 8076662100, 7988942370, 7900480273, 7811228939, 7721160101, 7630264742, 7538533573,
  7445957086, 7352546378, 7258270525, 7163119232, 7067081944, 6970147767, 6872327996, 6773588603, 6673917715, 6573303126,
  6471766561, 6369278851, 6265774595, 6161294321, 6055811536, 5949289103, 5841752859, 5733142620, 5623493785, 5512731932,
  5400878235, 5287903873, 5173787993, 5058514652, 4942059543, 4824397153, 4705508546, 4585370047, 4463957114, 4341245975,
  4217204270, 4091827910, 3965061508, 3836873173, 3707229281, 3576094026, 3443429136, 3309194745, 3173347206, 3035840991,
  2896626649, 2755662607, 2612876861, 2468207455, 2321587181, 2172942313, 2022191925, 1869247316, 1714009599, 1556372824,
  1396205418, 1233365819, 1067691157, 898990824, 727040867, 551567476, 372235291, 188616684, 0]

private def c172_out : List Nat :=
[0, 131222887, 261856715, 391901598, 521357647, 650224973, 778503684, 906193885, 1033295684, 1159809189,
  1285734507, 1411071741, 1535820991, 1659982353, 1783555920, 1906541780, 2028940019, 2150750719, 2271973960, 2392609817,
  2512658359, 2632119650, 2750993750, 2869280714, 2986980590, 3104093422, 3220619248, 3336558100, 3451910004, 3566674979,
  3680853039, 3794444190, 3907448433, 4019865762, 4131696165, 4242939622, 4353596106, 4463665581, 4573148003, 4682043321,
  4790351473, 4898072390, 5005205993, 5111752194, 5217710895, 5323081988, 5427865355, 5532060868, 5635668388, 5738687765,
  5841118838, 5942961434, 6044215367, 6144880440, 6244956442, 6344443148, 6443340322, 6541647712, 6639365053, 6736492063,
  6833028447, 6928973892, 7024328071, 7119090638, 7213261230, 7306839467, 7399824950, 7492217260, 7584015959, 7675220588,
  7765830667, 7855845693, 7945265140, 8034088459, 8122315074, 8209944384, 8296975760, 8383408545, 8469242052, 8554475562,
  8639108324, 8723139553, 8806568427, 8889394084, 8971615623, 9053232099, 9134242522, 9214645851, 9294440993, 9373626798,
  9452202053, 9530165479, 9607515723, 9684251347, 9760370822, 9835872512, 9910754652, 9985018609, 10058665733, 10131697355,
  10204114789, 10275919689, 10347113858, 10417698539, 10487674957, 10557044296, 10625807746, 10693966480, 10761521653, 10828474401,
  10894825819, 10960577008, 11025729052, 11090283017, 11154239951, 11217600859, 11280366700, 11342538469, 11404117197, 11465103789,
  11525499104, 11585304094, 11644519663, 11703146727, 11761186321, 11818639267, 11875506341, 11931788327, 11987486049, 12042600256,
  12097131677, 12151081024, 12204448988, 12257236244, 12309443477, 12361071352, 12412120487, 12462591479, 12512484939, 12561801456,
  12610541664, 12658706114, 12706295244, 12753309536, 12799749452, 12845615978, 12890909082, 12935629198, 12979776740, 13023352103,
  13066355661, 13108787767, 13150648754, 13191938934, 13232658564, 13272807914, 13312387234, 13351396752, 13389836675, 13427707187,
  13465008415, 13501740500, 13537903562, 13573497696, 13608522977, 13642979418, 13676867047, 13710185869, 13742935865, 13775116993,
  13806729186, 13837772353, 13868246379, 13898151083, 13927486300, 13956251839, 13984447484, 14012072992, 14039128094, 14065613004,
  14091528334, 14116873637, 14141648523, 14165852489, 14189485001, 14212545586, 14235033651, 14256948572, 14278290247, 14299057987,
  14319251070, 14338868743, 14357910218, 14376374674, 14394261257, 14411569177, 14428297509, 14444445290, 14460011522, 14474995272,
  14489395465, 14503210987, 14516440791, 14529083680, 14541138751, 14552604832, 14563480595, 14573764667, 14583455629, 14592552014,
  14601052429, 14608955309, 14616259038, 14622961948, 14629062318, 14634558503, 14639448668, 14643730922, 14647403311, 14650464022,
  14652911081, 14654742145, 14655955121, 14656547774, 14656517666, 14655862524, 14654579737, 14652666917, 14650121255, 14646940082,
  14643120578, 14638659817, 14633554799, 14627802398, 14621399358, 14614342334, 14606627861, 14598252352, 14589212102, 14579503240,
  14569121894, 14558063892, 14546324901, 14533900418, 14520785757, 14506976038, 14492466177, 14477250866, 14461324562, 14444681469,
  14427315581, 14409220509, 14390389541, 14370815613, 14350491274, 14329408646, 14307559379, 14284934600, 14261524868, 14237320035,
  14212309187, 14186480528, 14159821221, 14132317202, 14103952897, 14074710873, 14044571312, 14013510374, 13982065071, 13950233699,
  13918014526, 13885405812, 13852467396, 13819226524, 13785588774, 13751552344, 13717111146, 13682267604, 13647019859, 13611366030,
  13575304218, 13538828115, 13501940172, 13464638428, 13426920901, 13388785590, 13350225950, 13311235351, 13271820835, 13231989529,
  13191720822, 13151007855, 13109867175, 13068291891, 13026284542, 12983866817, 12941002941, 12897685770, 12853917796, 12809706446,
  12765039515, 12719914573, 12674329152, 12628280774, 12581766919, 12534790142, 12487347893, 12439432419, 12391041064, 12342176416,
  12292835786, 12243027095, 12192736960, 12141946395, 12090663338, 12038884906, 11986701791, 11933939690, 11880678887, 11826916366,
  11772649072, 11717873906, 11662587727, 11606787350, 11550469546, 11493625136, 11436256705, 11378360881, 11319934243, 11260973320,
  11201474590, 11141428286, 11080836977, 11019696979, 10958004561, 10895755912, 10832940706, 10769561497, 10705614318, 10641095108,
  10575999755, 10510324080, 10444063834, 10377214697, 10309765350, 10241718261, 10173068887, 10103812604, 10033944707, 9963460409,
  9892442611, 9820959686, 9748830289, 9676064028, 9602640617, 9528554550, 9453815608, 9378402697, 9302310017, 9225626678,
  9148251481, 9070178238, 8991400666, 8911912320, 8831706637, 8750776932, 8669133494, 8586752153, 8503625778, 8419747045,
  8335126500, 8249738454, 8163575107, 8076647158, 7988927658, 7900465791, 7811214687, 7721146079, 7630250950, 7538520011,
  7445943754, 7352533276, 7258257653, 7163106590, 7067069532, 6970135584, 6872316043, 6773576880, 6673906222, 6573291863,
  6471755528, 6369268048, 6265764022, 6161283978, 6055801423, 5949279220, 5841743206, 5733133197, 5623484591, 5512722968,
  5400869501, 5287895369, 5173779718, 5058506607, 4942051728, 4824389568, 4705501191, 4585362922, 4463950219, 4341239310,
  4217197835, 4091821705, 3965055532, 3836867427, 3707223764, 3576088739, 3443424078, 3309189917, 3173342608, 3035836623,
  2896622511, 2755658699, 2612873183, 2468204007, 2321583963, 2172939325, 2022189167, 1869244788, 1714007301, 1556370755,
  1396203579, 1233364210, 1067689778, 898989675, 727039947, 551566786, 372234831, 188616454, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 438 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 308 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 82549551 83189470 1000000 tailC_130_1024 308 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 185398153016 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    185398153016 * 639919 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 438, (runPrimalTours 438 130 1024 60 (gsInitList180 438)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 438) (b := 130) (epsP := 1024) (s_sub_b := 308) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 82549551) (bp := 83189470) (p := 639919) (q := 1000000)
    (D := 1000000000) (A := 185398153016) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 438 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 266) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 438 172 44000 7 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 266) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 438 172 44000 21 u130 = c172_out := by
  have ha0 : runPrimalTours 438 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 438 172 44000 21 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 438 172 44000 t u130) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 438 172 44000 14 7 u130).trans
        ((congrArg (runPrimalTours 438 172 44000 7) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 438 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 438 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 131222885 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 438 W14_D_FIN W14_EPS_172 (runCone 438 w14OuterCone c172_out) = 131222885 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 131222885 D24 (499368 * 499368) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 438 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 438 438 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 438 438 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 438, (gsSchedUQ24_180 438 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 438 w14OuterStages = (runPrimalTours 438 172 W14_EPS_172 21 (runPrimalTours 438 130 W14_EPS_PRE 60 (gsInitList180 438))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 438 w14OuterStages = (runPrimalTours 438 172 44000 21 (runPrimalTours 438 130 1024 60 (gsInitList180 438))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 438 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 438) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 438) (le_refl 438)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 438) (le_refl 438)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 131222885 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 438 W14_D_FIN W14_EPS_172
            (runCone 438 w14OuterCone (gsSchedUQ24_180 438 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 438 W14_D_FIN W14_EPS_172 (runCone 438 w14OuterCone c172_out) := hmono_n
      _ = 131222885 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((131222885 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((499368 * 499368 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
